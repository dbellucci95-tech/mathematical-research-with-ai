import VILaws
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- A proof for one new letter consumes only its verified suffix. -/
theorem extend {z : Bool} (a : Letter) {s : Idx → Row}
    (es : tableKernel z a = fun i => rd (s i))
    {t : Fin 7} {w : List Letter} {v : Row}
    (h : vectorT (get z) t w = rd v) (u : Row)
    (test : ok (step s v) u = true) :
    vectorT (get z) t (a::w) = rd u := by
  have E : get z a = tableKernel z a := by cases a <;> rfl
  have eq := row_ok _ _ test
  funext i
  rw [←eq, vectorT,memo_eq,step,rd_tab,dot_correct,h,E,es]
  refine congrArg (fun n : ℕ => n / D) ?_
  apply Finset.sum_congr rfl
  intro j _
  exact Nat.mul_comm _ _

def terminalRow (t : Fin 7) := tab fun x => if tally (decode x) = t.val then D else 0
theorem empty (z : Bool) (t : Fin 7) : vectorT (get z) t [] = rd (terminalRow t) := by
  funext i
  rw [vectorT,memo_eq,terminalRow,rd_tab]

def linked (z : Bool) (r : Test) (v : Row) : Prop :=
  vectorT (get z) r.2 r.1 = rd v

theorem readAt {z : Bool} {rows : List Test} {vs : List Row}
    (h : List.Forall₂ (linked z) rows vs) (i : Fin rows.length) :
    linked z (rows.get i) (vs.get ⟨i.val, h.length_eq ▸ i.isLt⟩) := by
  induction h with
  | nil => exact Fin.elim0 i
  | cons h t ih =>
    cases i using Fin.cases with
    | zero => exact h
    | succ i => exact ih i

theorem assemble (z e : Bool) (m : Fin 7) (rows : List Test) (cols : Sample.Rows)
    (vs : List Row) (h : List.Forall₂ (linked z) rows vs)
    (pass : ∀ i : Fin vs.length, ∀ j : Slot e m,
       |(rd (vs.get i) ((block e m).get j) : ℤ) - stored cols i.val j.val| ≤ 628) :
    compact (get z) e m rows cols = true := by
  simp only [compact,Array.getElem_ofFn,Fin.eta,decide_eq_true_eq]
  intro i j
  have a := readAt h i
  unfold linked at a
  rw [a]
  exact pass _ j
end Kinetic.Uniform.Grid.Fast.VI
