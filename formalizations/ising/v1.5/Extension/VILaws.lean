import VIStorage
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
theorem cases64 : ∀ i : Idx, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by decide +kernel
theorem exhaust (P : Idx → Prop) (h : P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 ∧ P 8 ∧ P 9 ∧ P 10 ∧ P 11 ∧ P 12 ∧ P 13 ∧ P 14 ∧ P 15 ∧ P 16 ∧ P 17 ∧ P 18 ∧ P 19 ∧ P 20 ∧ P 21 ∧ P 22 ∧ P 23 ∧ P 24 ∧ P 25 ∧ P 26 ∧ P 27 ∧ P 28 ∧ P 29 ∧ P 30 ∧ P 31 ∧ P 32 ∧ P 33 ∧ P 34 ∧ P 35 ∧ P 36 ∧ P 37 ∧ P 38 ∧ P 39 ∧ P 40 ∧ P 41 ∧ P 42 ∧ P 43 ∧ P 44 ∧ P 45 ∧ P 46 ∧ P 47 ∧ P 48 ∧ P 49 ∧ P 50 ∧ P 51 ∧ P 52 ∧ P 53 ∧ P 54 ∧ P 55 ∧ P 56 ∧ P 57 ∧ P 58 ∧ P 59 ∧ P 60 ∧ P 61 ∧ P 62 ∧ P 63) : ∀ i, P i := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63⟩ := h
  intro i
  rcases cases64 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
theorem rd_tab (f : Idx → Nat) (i : Idx) : rd (tab f) i = f i := by
  rcases cases64 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
theorem tab_rd (v : Row) : tab (rd v) = v := by rfl
theorem row_ok (x y : Row) (h : ok x y = true) : x = y := by
  cases x
  cases y
  simp only [ok,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,h17⟩,h18⟩,h19⟩,h20⟩,h21⟩,h22⟩,h23⟩,h24⟩,h25⟩,h26⟩,h27⟩,h28⟩,h29⟩,h30⟩,h31⟩,h32⟩,h33⟩,h34⟩,h35⟩,h36⟩,h37⟩,h38⟩,h39⟩,h40⟩,h41⟩,h42⟩,h43⟩,h44⟩,h45⟩,h46⟩,h47⟩,h48⟩,h49⟩,h50⟩,h51⟩,h52⟩,h53⟩,h54⟩,h55⟩,h56⟩,h57⟩,h58⟩,h59⟩,h60⟩,h61⟩,h62⟩,h63⟩ := h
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
end Kinetic.Uniform.Grid.Fast.VI
