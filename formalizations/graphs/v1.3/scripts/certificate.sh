#!/bin/bash
set -euo pipefail
out=$1
s=$(cd "$(dirname "$0")" && pwd)
export LEAN_PATH="$PWD/.lake/build/lib/lean:$out"
cp "$s/Square.lean" "$out/"
cd "$out"
lean -o Square.olean Square.lean > square.log 2>&1
lean --run "$s/Inventory.lean" Square > square.tsv
lean --run "$s/Deps.lean" Square > square-closure.log
lean --run "$s/Replay.lean" +GraphPaper Square > square-replay.log 2>&1
if test -n "${LEAN4LEAN:-}"; then "$LEAN4LEAN" -v Square > square-second.log 2>&1; fi
python3 - "$s/../logs/V/final/square.tsv" square.tsv <<'PY'
from pathlib import Path
import sys
def entries(path):
    out=set()
    for line in Path(path).read_text().splitlines():
        m,n,a,h=line.split('\t')
        out.add((m,n,tuple(sorted(a.split(','))),h))
    return out
if entries(sys.argv[1]) != entries(sys.argv[2]):
    raise SystemExit('supplementary proof inventory changed')
PY
