#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
python3 -c 'if not __debug__: raise RuntimeError("Enable Python assertions")'
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp Adverse/review_endpoints.py Adverse/review_full.py "$tmp"
python3 -B "$tmp/review_endpoints.py"
python3 -B "$tmp/review_full.py" --vectors "$PWD/Extension"
python3 -B scripts/endpoint_enclosures.py
