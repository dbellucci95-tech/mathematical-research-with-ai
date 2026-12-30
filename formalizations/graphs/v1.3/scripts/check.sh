#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"/..
out=$(mktemp -d)
echo "Run logs $out"
if test -f SHA256SUMS; then sha256sum --quiet -c SHA256SUMS; fi
cd Proofs
sha256sum -c GraphPaper/spec.sha256 > "$out/specs.log"
lean --version | tee "$out/version.txt" | grep -F '6caaee842e94'
lake --version >> "$out/version.txt"
lake build GraphPaper > "$out/build.log" 2>&1
lake env lean ../scripts/Check.lean > "$out/comparison.log" 2>&1
lake env lean ../scripts/Types.lean > "$out/full-types.log" 2>&1
lake env lean --run ../scripts/Inventory.lean GraphPaper > "$out/theorems.tsv"
lake env lean --run ../scripts/Deps.lean GraphPaper > "$out/closure.log"
lake env lean --run ../scripts/Replay.lean +Init +Std GraphPaper > "$out/replay.log" 2>&1
lake env bash ../scripts/negative.sh > "$out/negative.log" 2>&1
bash ../scripts/certificate.sh "$out"
python3 ../scripts/validate.py "$out/theorems.tsv" > "$out/validation.log"
if test -n "${LEAN4LEAN:-}"; then lake env "$LEAN4LEAN" -v GraphPaper > "$out/second.log" 2>&1; fi
cat "$out/closure.log" "$out/validation.log"
tail -1 "$out/replay.log"
echo "Graph validation succeeded"
