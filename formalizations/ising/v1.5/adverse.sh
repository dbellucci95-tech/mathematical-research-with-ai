#!/bin/bash
set -eu
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp ../Adverse/Reject.txt "$d/Reject.lean"
sha256sum "$d/Reject.lean" >"$d/check"
sha256sum --quiet -c "$d/check"
if lean -j1 -s262144 "$d/Reject.lean" >"$1/rejected.log" 2>&1;then echo Unexpected acceptance;exit 1;fi
python3 - "$1/rejected.log" "$d/Reject.lean" <<'PY'
import re,sys,pathlib
log=pathlib.Path(sys.argv[1]).read_text()
cases=pathlib.Path(sys.argv[2]).read_text().splitlines()
errors=re.findall(r'Reject.lean:(\d+):\d+: error: (.*)',log)
assert [int(i) for i,_ in errors]==[i for i,l in enumerate(cases,1) if l.startswith('example ')]
for i,e in errors:
 assert 'proved that the proposition' in e or 'type mismatch' in e,(i,e)
 print('REJECT',cases[int(i)-2],e)
PY
