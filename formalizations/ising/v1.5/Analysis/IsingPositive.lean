import SpectralTail
import LayerLevels
noncomputable section
namespace Kinetic
open Ising
open scoped Classical
variable {n : ℕ}

theorem reachable (B : Matrix (X n) (X n) ℝ) (nn : ∀ x y, 0 ≤ B x y)
    (edge : ∀ x y, Adj x y → 0 < B x y) (x y : X n) :
    ∃ k : ℕ, 0 < (B^k) x y := by
  suffices ∀ S : Finset (Fin n), ∀ z : X n, (∀ i, i ∉ S → z i = y i) →
      ∃ k : ℕ, 0 < (B^k) z y from this Finset.univ x (by simp)
  have nnk (k : ℕ) (u v) : 0 ≤ (B^k) u v := by
    induction k generalizing u with
    | zero => simp [Matrix.one_apply]; split <;> simp
    | succ k ih =>
      rw [pow_succ',Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (nn _ _) (ih z)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z h
    have e : z = y := funext (fun i => h i (by simp))
    exact ⟨0,by simp [e]⟩
  | @insert i T hi ih =>
    intro z h
    by_cases c : z i = y i
    · exact ih z (fun j hj => by by_cases u : j = i; rw [u,c]; exact h j (by simp [u,hj]))
    let z' : X n := fun j => if j = i then y i else z j
    have e : Adj z z' := ⟨i,by simp [z',c],fun j ne => by simp [z',ne]⟩
    obtain ⟨k,p⟩ := ih z' (fun j hj => by
      by_cases u : j = i
      · simp [z',u]
      · simp [z',u,h j (by simp [u,hj])])
    refine ⟨k+1,?_⟩
    rw [pow_succ',Matrix.mul_apply]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (nn _ _) (nnk k _ _))
      ⟨z',Finset.mem_univ _,mul_pos (edge _ _ e) p⟩

variable [NeZero n]
theorem sample_positive (r : Rates) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (τ : ℝ)
    (ht : 0 < τ) (x y : X n) : 0 < sample r w τ x y := by
  let A : Matrix (X n) (X n) ℝ := τ • Matrix.of (Q r w)
  let d := ∑ x, |A x x|
  let B := A + Matrix.diagonal (fun _ => d)
  have off (i j) (ne : i ≠ j) : 0 ≤ A i j := by
    change 0 ≤ τ * Q r w i j
    rw [Q,if_neg ne]
    apply mul_nonneg ht.le
    apply Finset.sum_nonneg
    intro k _
    split
    · exact (mul_pos (hw _) (local_pos r i k)).le
    · exact le_rfl
  have pos (i j) : 0 ≤ B i j := by
    by_cases h : i = j
    · subst j
      have g : |A i i| ≤ d := Finset.single_le_sum (f:=fun y => |A y y|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
      simp only [B,Matrix.add_apply,Matrix.diagonal_apply_eq]
      exact neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans g)
    simp [B,Matrix.diagonal,h,off i j h]
  have edge (i j : X n) (e : Adj i j) : 0 < B i j := by
    have ne : A i j ≠ 0 := mul_ne_zero ht.ne' ((q_edges r w hw i j e.ne).mpr e)
    simpa [B,Matrix.diagonal,e.ne] using lt_of_le_of_ne (off i j e.ne) ne.symm
  obtain ⟨k,hk⟩ := reachable B pos edge x y
  have nnk (m : ℕ) (i j) : 0 ≤ (B^m) i j := by
    induction m generalizing i with
    | zero => simp [Matrix.one_apply]; split <;> simp
    | succ m ih =>
      rw [pow_succ',Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (pos _ _) (ih z)
  have expPos : 0 < NormedSpace.exp ℝ B x y := by
    have g := (exp_entry B x y).summable
    rw [← (exp_entry B x y).tsum_eq]
    exact g.tsum_pos (fun m => mul_nonneg (by positivity) (nnk _ _ _)) k (mul_pos (by positivity) hk)
  have co : Commute A (Matrix.diagonal (fun _ => d)) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]
  unfold B at expPos
  rw [Matrix.exp_add_of_commute ℝ _ _ co,Matrix.exp_diagonal,Matrix.mul_diagonal,
      Pi.coe_exp,← Real.exp_eq_exp_ℝ] at expPos
  exact pos_of_mul_pos_left expPos (Real.exp_pos _).le
end Kinetic
