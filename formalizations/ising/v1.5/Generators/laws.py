from generate import *
f=open('VILaws.lean','w')
def put(s):
 print(s,file=f)
put('''import VIStorage
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
theorem cases64 : ∀ i : Idx, '''+' ∨ '.join(f'i = {i}' for i in I)+' := by decide +kernel')
put('theorem exhaust (P : Idx → Prop) (h : '+' ∧ '.join(f'P {i}' for i in I)+') : ∀ i, P i := by')
put('  obtain ⟨'+','.join(f'h{i}' for i in I)+'⟩ := h')
put('  intro i\n  rcases cases64 i with '+'|'.join(['rfl']*64)+' <;> assumption')
put('''theorem rd_tab (f : Idx → Nat) (i : Idx) : rd (tab f) i = f i := by
  rcases cases64 i with '''+'|'.join(['rfl']*64)+' <;> rfl')
put('''theorem tab_rd (v : Row) : tab (rd v) = v := by rfl
theorem row_ok (x y : Row) (h : ok x y = true) : x = y := by
  cases x
  cases y
  simp only [ok,Bool.and_eq_true,Nat.beq_eq] at h
  obtain '''+'⟨'*63+'h0'+''.join(f',h{i}⟩' for i in range(1,64))+''' := h
  congr 1 <;> assumption

theorem rd_add (c : Nat) (x v : Row) (i : Idx) :
    rd (aadd c x v) i = rd v i + c * rd x i := by
  change rd (tab (fun j => rd v j + c * rd x j)) i = _
  rw [rd_tab]

theorem rd_div (v : Row) (i : Idx) : rd (finish v) i = rd v i / D := by
  change rd (tab (fun j => rd v j / D)) i = _
  rw [rd_tab]

theorem rd_zero (i : Idx) : rd zero i = 0 := by
  change rd (tab (fun _ => 0)) i = _
  rw [rd_tab]

def addUp (f : ℕ → ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => addUp f n + f n
theorem addUp_sum (f : ℕ → ℕ) (n : ℕ) : (∑ i ∈ Finset.range n, f i) = addUp f n := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => rw [Finset.sum_range_succ, ih, addUp]

theorem listsum (f : Idx → ℕ) : (∑ i, f i) = addUp (fun i => f ⟨i%64, Nat.mod_lt _ (by decide)⟩) 64 := by
  rw [←addUp_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg f (Fin.ext (Nat.mod_eq_of_lt i.isLt).symm)

theorem dot_correct (x y : Row) :
    dot x y = (∑ j, rd x j * rd y j) / D := by
  rw [listsum]
  rfl
end Kinetic.Uniform.Grid.Fast.VI''')
