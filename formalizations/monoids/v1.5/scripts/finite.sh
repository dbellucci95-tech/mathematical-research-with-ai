#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../examples
python3 -c 'if not __debug__: raise RuntimeError("Enable Python assertions")'
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B check_derivatives.py > "$tmp/derivatives.json"
cmp derivatives.json "$tmp/derivatives.json"
echo 'Derivative table reproduced'
for name in compression resolution words; do
  python3 -B "check_$name.py"
done
