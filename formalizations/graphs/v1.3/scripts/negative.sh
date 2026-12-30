#!/bin/bash
set -euo pipefail
s=$(cd "$(dirname "$0")" && pwd)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
export LEAN_PATH="$PWD/.lake/build/lib/lean"
cd "$d"
export LEAN_PATH=".:${LEAN_PATH:-}"
reject() {
  local name=$1
  shift
  if "$@" > "$name.log" 2>&1; then echo "incorrect acceptance $name"; exit 1; fi
  echo "rejected $name"
  head -8 "$name.log"
}
printf 'import GraphPaper\nexample : (0:Nat) = 1 := rfl\n' > Bad.lean
reject incorrect lean Bad.lean
printf 'import GraphPaper\n#check SC.main_missing\n' > Missing.lean
reject missing lean Missing.lean
printf 'import GraphPaper\ntheorem weak : 6 ≤ 7 := by decide\nexample : (∀ k, k < 3 → ∀ lin, SC.EP (SC.Width.CW k lin)) ∧ SC.EP (SC.Width.TW 0) := weak\n' > Weak.lean
reject weakened lean Weak.lean
grep -iq 'type mismatch' weakened.log
printf 'import Std\naxiom illicit : False\ntheorem bad : False := illicit\n' > Fault.lean
lean -o Fault.olean Fault.lean
reject axiom lean --run "$s/Inventory.lean" Fault
grep -q 'illicit' axiom.log
printf 'import Fault\ntheorem loophole : False := bad\n' > Leak.lean
lean -o Leak.olean Leak.lean
reject transitive lean --run "$s/Inventory.lean" Leak
grep -q 'illicit' transitive.log
printf 'import GraphPaper\nopen SC SC.Width\nexample {G : Graph} (h : ¬ ∃ i, G.V i) : ¬ Contractions G 0 Eq := (width_zero_empty h).2\n' > BadEmpty.lean
reject changed_empty lean BadEmpty.lean
grep -iq 'type mismatch' changed_empty.log
printf 'import GraphPaper\nopen SC SC.Width\nexample {G : Graph} : TW 1 G ↔ Contractions G 0 Eq := tw_partition_iff\n' > BadWidth.lean
reject changed_bound lean BadWidth.lean
grep -iq 'type mismatch' changed_bound.log
printf 'import GraphPaper\nopen SC SC.Width\nexample : HasOrder (host 3) 11 := host_order 3\n' > BadOrder.lean
reject changed_host_data lean BadOrder.lean
grep -iq 'type mismatch' changed_host_data.log
printf 'import GraphPaper\nopen SC SC.Width\nexample : ExpressionWidth 2 true (host 3) := (paper_main.2.2.2 3 (by decide)).2.2.1 true |>.1\n' > BadExpr.lean
reject changed_expression lean BadExpr.lean
grep -iq 'type mismatch' changed_expression.log
