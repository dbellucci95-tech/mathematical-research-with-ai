#!/bin/bash
set -euo pipefail
ulimit -s 262144
cd "$(dirname "$0")"
root=$PWD
out=$(realpath -m "${1:-run}/extension")
mkdir -p "$out"
sha256sum --quiet -c SHA256SUMS
cmp Analysis/mathlib-manifest.json "$MATHLIB_ROOT/lake-manifest.json"
cmp Analysis/lean-toolchain "$MATHLIB_ROOT/lean-toolchain"
bash regenerate.sh --rank >"$out/generate.log"
cd Extension
source ../scripts/mathenv.sh
export LEAN_PATH="$LEAN_PATH:$root/Analysis:$root/Proofs/.lake/build/lib/lean"
export LEAN_NUM_THREADS=1
python3 ../extend.py >"$out/build.log" 2>&1 || { tail -30 "$out/build.log";exit 1; }
lean -j1 -s262144 ../VIClient.lean >"$out/types.log" 2>&1
mapfile -t all < <(for f in *.lean;do echo "${f%.lean}";done)
sha256sum --quiet -c ../scripts/rank.sources
mapfile -t ranks < <(awk '{sub(/.lean$/,"",$2);print $2}' ../scripts/rank.sources)
subset=()
inputs=()
for f in "${all[@]}";do if [[ " ${ranks[*]} " != *" $f "* ]];then subset+=("$f");inputs+=("$f.lean");fi;done
test "$((${#ranks[@]} + ${#subset[@]}))" = "${#all[@]}"
mapfile -t bases < <(awk '$1=="import"{print $2}' "${inputs[@]}" |sort -u|while read -r m;do if [[ " ${subset[*]} " != *" $m "* ]];then echo "+$m";fi;done)
lean -j1 -s262144 --run ../scripts/Replay.lean +SampleRun +IsingWeights "${ranks[@]}" >"$out/main.replay" 2>&1
lean -j1 -s262144 --run ../scripts/Replay.lean "${bases[@]}" "${subset[@]}" >"$out/replay.log" 2>&1
lean -j1 -s262144 --run ../scripts/Deps.lean "${all[@]}" >"$out/closure.log"
lean -j1 -s262144 --run ../scripts/Trace.lean "${all[@]}" >"$out/theorems.tsv"
bash ../adverse.sh "$out"
tail -1 "$out/main.replay"
tail -1 "$out/replay.log"
cat "$out/closure.log"
