#!/bin/bash
set -euo pipefail
python3 -c 'if not __debug__: raise RuntimeError("Enable Python assertions")'
d=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$d")
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
cd "$t"
cp "$d"/Generators/{emitrows.py,verify_rows.py,makegram.py,ground.txt,final.py,checkfactor.py} .
python3 -B emitrows.py "$root"
python3 -B verify_rows.py "$root"
python3 -B makegram.py
python3 -B final.py
python3 -B checkfactor.py "$root"
cp "$d"/Generators/{makeray,maketop,emit_sharper,verify_sharper,emit_ceiling,verify_ceiling}.py .
python3 -B makeray.py
python3 -B maketop.py
python3 -B emit_sharper.py certificate.json
python3 -B verify_sharper.py certificate.json
python3 -B emit_ceiling.py certificate.json
python3 -B verify_ceiling.py certificate.json
for f in *.lean rows.json certificate.json sharper.json ceiling.json;do cmp "$f" "$d/$f";echo "PASS $f";done
