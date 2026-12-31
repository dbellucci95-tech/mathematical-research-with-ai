#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
export PYTHONDONTWRITEBYTECODE=1
python3 -c 'if not __debug__: raise RuntimeError("Enable Python assertions")'
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
mkdir -p "$t"/{pilot,Analysis,work,Proofs/Evidence,scripts,data}
cp scripts/certgen.py "$t/scripts/"
cp data/minors.json "$t/data/"
python3 "$t/scripts/certgen.py"
for p in Evidence.lean Evidence/Batch{0..3}.lean;do
  cmp "$t/Proofs/$p" "Proofs/$p"
  echo "PASS $p"
done
cp pilot/emit.py "$t/pilot"
cp Analysis/SampleWitnesses.lean "$t/Analysis"
cp Generators/*.py "$t/work"
(
 cd "$t/work"
 for script in generate laws shard sparse endgen symgen;do python3 "$script.py";done
 for file in VI{Storage,Laws,Stencil,Maps,Ground??,Compute??,Proof??,Vectors?,Final?,Moves?,Sharp?}.lean;do
   cmp "$file" "$root/Extension/$file"
   echo "PASS $file"
 done
)
(
 cd "$t"
 python3 "$root/pilot/emit.py" --all >rows.sha256
 cmp Pilot.lean "$root/Extension/Pilot.lean"
 cmp rows.sha256 "$root/pilot/rows.sha256"
 python3 "$root/Generators/streams.py" "$root/data/minors.json"
)
if [[ "$#" == 0 ]]; then
  bash Spectral/regenerate.sh
elif [[ "$*" != "--rank" ]]; then
  echo 'usage: bash regenerate.sh [--rank]' >&2
  exit 2
fi
