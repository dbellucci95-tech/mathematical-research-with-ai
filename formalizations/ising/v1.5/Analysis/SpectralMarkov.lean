import Spectral
import LayerOps
noncomputable section
namespace Kinetic
open Ising
open scoped Classical
section
variable {α : Type} [Fintype α] [DecidableEq α]

theorem exp_entry (A : Matrix α α ℝ) (i j : α) :
    HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (A ^ k) i j) (NormedSpace.exp ℝ A i j) := by
  letI : SeminormedRing (Matrix α α ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix α α ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix α α ℝ) := Matrix.linftyOpNormedAlgebra
  let e : Matrix α α ℝ →+ ℝ := ⟨⟨fun M => M i j, rfl⟩,fun _ _ => rfl⟩
  exact (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) A).map e (continuous_apply_apply i j)

theorem exp_nonneg (A : Matrix α α ℝ) (off : ∀ i j, i ≠ j → 0 ≤ A i j) (i j : α) :
    0 ≤ NormedSpace.exp ℝ A i j := by
  let d := ∑ x, |A x x|
  let B := A + Matrix.diagonal (fun _ => d)
  have nonneg (x y : α) : 0 ≤ B x y := by
    by_cases h : x = y
    · subst y
      have g : |A x x| ≤ d := Finset.single_le_sum (f:=fun y => |A y y|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
      simp only [B,Matrix.add_apply,Matrix.diagonal_apply_eq]
      exact neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans g)
    simp [B,Matrix.diagonal,h,off x y h]
  have pos (k : ℕ) (x y : α) : 0 ≤ (B ^ k) x y := by
    induction k generalizing y with
    | zero => simp [Matrix.one_apply]; split <;> simp
    | succ k ih =>
      rw [pow_succ,Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (ih z) (nonneg z y)
  have h : 0 ≤ NormedSpace.exp ℝ B i j := HasSum.nonneg
      (fun k => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pos k i j)) (exp_entry B i j)
  have co : Commute A (Matrix.diagonal (fun _ => d)) := by
    apply Matrix.ext
    intro x y
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]
  unfold B at h
  rw [Matrix.exp_add_of_commute ℝ _ _ co,Matrix.exp_diagonal,Matrix.mul_diagonal,
      Pi.coe_exp,← Real.exp_eq_exp_ℝ] at h
  exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)

theorem exp_rows (A : Matrix α α ℝ) (z : ∀ i, ∑ j, A i j = 0) (i : α) :
    ∑ j, NormedSpace.exp ℝ A i j = 1 := by
  let t (j : α) (k : ℕ) := (k.factorial : ℝ)⁻¹ * (A ^ k) i j
  have E : HasSum (fun k => ∑ j, t j k) (∑ j, NormedSpace.exp ℝ A i j) :=
    hasSum_sum (f:=t) (fun j _ => exp_entry A i j)
  have mono : HasSum (fun k => ∑ j, t j k) (∑ j, t j 0) := by
    apply hasSum_single 0
    intro k hk
    cases k with
    | zero => exact (hk rfl).elim
    | succ k =>
      simp only [t,← Finset.mul_sum,pow_succ,Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,z,mul_zero,Finset.sum_const_zero]
  have eq := E.unique mono
  simpa [t,Matrix.one_apply] using eq
end
variable {n : ℕ} [NeZero n]

def Stochastic (K : Mat n ℝ) := (∀ i j, 0 ≤ K i j) ∧ (∀ i, ∑ j, K i j = 1)

theorem q_row_zero (r : Rates) (w : Fin n → ℝ) (x : X n) :
    ∑ y, Q r w x y = 0 := by
  have form (y : X n) : Q r w x y = (∑ i, if y = toggle i x then w i * localRate r x i else 0)
      - (if x = y then ∑ i, w i * localRate r x i else 0) := by
    by_cases h : x = y
    · subst y
      simp [Q,fun i => (Layer.togSelfNe i x).symm]
    simp [Q,h,Layer.changes_iff]
  simp only [form, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp

theorem sample_stochastic (r : Rates) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (τ : ℝ) (ht : 0 ≤ τ) :
    Stochastic (sample r w τ) := by
  constructor
  · apply exp_nonneg (τ • Matrix.of (Q r w))
    intro x y ne
    change 0 ≤ τ * Q r w x y
    rw [Q,if_neg ne]
    refine mul_nonneg ht (Finset.sum_nonneg fun i _ => ?_)
    split
    · exact mul_nonneg (hw i) (local_pos r x i).le
    · exact le_rfl
  · apply exp_rows (τ • Matrix.of (Q r w))
    intro i
    change ∑ j, τ * Q r w i j = 0
    rw [← Finset.mul_sum,q_row_zero,mul_zero]

theorem sample_stationary (hn : 6 ≤ n) (r : Rates) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (τ : ℝ) (ht : 0 ≤ τ) (x : X n) : ∑ y, gibbs r y * sample r w τ y x = gibbs r x := by
  have h (y : X n) : gibbs r y * sample r w τ y x = sample r w τ x y * gibbs r x := by
    have e := congrFun (congrFun (sample_selfadjoint hn r w τ) x) y
    rw [adjoint,div_eq_iff (gibbs_pos r x).ne'] at e
    exact e
  simp only [h,← Finset.sum_mul,(sample_stochastic r w hw τ ht).2,one_mul]
end Kinetic
