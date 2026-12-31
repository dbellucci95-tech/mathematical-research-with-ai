#!/bin/bash
# Called in the Spectral/ directory with base modules on LEAN_PATH.
set -eu
mkdir -p "$1"
lean -j1 -s262144 ../FloorClient.lean >"$1/client.log"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp ../Adverse/BadGram.txt "$tmp/BadGram.lean"
sha256sum "$tmp/BadGram.lean" >"$tmp/identity"
sha256sum --quiet -c "$tmp/identity"
if lean -j1 -s262144 "$tmp/BadGram.lean" >"$1/badgram.log" 2>&1;then
 echo "Unexpected acceptance";exit 1
fi
test "$(grep -c 'proved that the proposition' "$1/badgram.log")" = 2
test "$(grep -c 'error:' "$1/badgram.log")" = 2
echo 'Both false Gram inequalities rejected'
