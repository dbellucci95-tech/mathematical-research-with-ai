#!/bin/bash
set -euo pipefail
ulimit -s 262144
cd "$(dirname "$0")"/..
root=$PWD
out=$(realpath -m "$1")
mkdir -p "$out"
cmp Analysis/mathlib-manifest.json "$MATHLIB_ROOT/lake-manifest.json"
cmp Analysis/lean-toolchain "$MATHLIB_ROOT/lean-toolchain"
if [[ "$PWD" == *:* || "$PWD" == *[[:space:]]* ]]; then
  echo 'Use a source directory without spaces or colons.' >&2
  exit 1
fi
source scripts/mathenv.sh
if [[ ! -d "$MATHLIB_ROOT/.lake/build/lib/lean/Mathlib" ]]; then
  echo 'Build the pinned Mathlib checkout and dependencies first.' >&2
  exit 1
fi
unset LEAN_PATH
cd Proofs
lean --version | tee "$out/version.txt" | grep -F '6caaee842e94'
lake --version >> "$out/version.txt"
lake build > "$out/std.log" 2>&1
std=(IsingPaper Evidence)
lake env lean -s262144 --run ../scripts/Replay.lean +Init +Std "${std[@]}" > "$out/std-replay.log" 2>&1
lake env lean -s262144 --run ../scripts/Deps.lean "${std[@]}" > "$out/std-closure.log"
lake env lean -s262144 --run ../scripts/Inventory.lean "${std[@]}" > "$out/std.tsv"
cd ../Analysis
source ../scripts/mathenv.sh
export LEAN_PATH=$LEAN_PATH:$root/Proofs/.lake/build/lib/lean
python3 ../scripts/build.py > "$out/analysis.log" 2>&1
lean -s262144 ../scripts/Client.lean > "$out/types.log" 2>&1
mods=()
for f in *.lean; do mods+=("${f%.lean}"); done
bases=(+Init +Std +Lean +IsingPaper +Evidence)
while read -r m; do bases+=("+$m"); done < <(awk '$1=="import" && $2 ~ /^Mathlib[.]/ {print $2}' *.lean |sort -u)
lean -s262144 --run ../scripts/Replay.lean "${bases[@]}" "${mods[@]}" > "$out/analysis-replay.log" 2>&1
lean -s262144 --run ../scripts/Deps.lean "${mods[@]}" > "$out/analysis-closure.log"
lean -s262144 --run ../scripts/Trace.lean "${mods[@]}" > "$out/analysis.tsv"
echo "Base import, replay, inventory and client checks passed"
