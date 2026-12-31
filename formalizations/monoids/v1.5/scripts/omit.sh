#!/bin/bash
set -euo pipefail
ulimit -s 262144
cd "$(dirname "$0")"/..
root=$PWD
source scripts/mathenv.sh
export LEAN_PATH="$LEAN_PATH:$root/Proofs/.lake/build/lib/lean:$root/Analysis"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cd "$d"
if [[ -f "$root/Analysis/MonoidRelease.lean" ]]; then
 cat > Bad.lean <<'EOT'
import MonoidRelease
open Integral
universe u
example (s : SidesObligation.{u}) (p : SpecialBord.{u}) (c : IncBord.{u}) :
    Mono.Goal.{u} ∧ Main.{u} := combined s p c
EOT
else
 cat > Bad.lean <<'EOT'
import IsingRelease
open Kinetic.Uniform.Grid
example (z : Bool) (b k : ℝ) (nk : k ≠ 0) (p : params z b k) :
    endpointRank b k nk false = 40 ∧ endpointRank b k nk true = 64 :=
  Fast.rank_checked z b k nk p
EOT
fi
if lean -j2 Bad.lean >bad.log 2>&1; then echo 'UNEXPECTED ACCEPTANCE';exit 1;fi
cat bad.log
grep -i 'type mismatch' bad.log
if grep -iq 'unknown\|cannot find\|failed to open' bad.log; then exit 1;fi
echo 'PASS omitted mathematical premise rejected'
