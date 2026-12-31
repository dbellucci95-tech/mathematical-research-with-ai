import SpectralAlgebra
import SpectralGibbs
noncomputable section
namespace Kinetic
open Ising
variable {n : Nat} [NeZero n]

def W (r : Rates) : (Matrix (X n) (X n) ℝ)ˣ where
  val := Matrix.diagonal fun x => Real.sqrt (gibbs r x)
  inv := Matrix.diagonal fun x => (Real.sqrt (gibbs r x))⁻¹
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    apply Eq.trans _ Matrix.diagonal_one
    apply congrArg Matrix.diagonal
    funext x
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (gibbs_pos r x)).ne'
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    apply Eq.trans _ Matrix.diagonal_one
    apply congrArg Matrix.diagonal
    funext x
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (gibbs_pos r x)).ne'

theorem W_reflect (r : Rates) : Equivariance (W (n:=n) r).val := by
  intro i j
  change Matrix.diagonal (fun x => Real.sqrt (gibbs r x)) (reflect i) (reflect j) =
    Matrix.diagonal (fun x => Real.sqrt (gibbs r x)) i j
  have re : reflect i = reflect j ↔ i = j := ⟨reflectInj,congrArg _⟩
  simp [Matrix.diagonal,re,gibbs_reflect]

theorem rotate_apply (r : Rates) (M : Mat n ℝ) (i j : X n) :
    rotate (W r) (Matrix.of M) i j = Real.sqrt (gibbs r i) * M i j / Real.sqrt (gibbs r j) := by
  change (Matrix.diagonal (fun x : X n => Real.sqrt (gibbs r x)) * Matrix.of M *
    Matrix.diagonal (fun x : X n => (Real.sqrt (gibbs r x))⁻¹) : Matrix (X n) (X n) ℝ) i j = _
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,div_eq_mul_inv]
  rfl

theorem rotate_hermitian (r : Rates) (M : Mat n ℝ) :
    (rotate (W r) (Matrix.of M)).IsHermitian ↔ adjoint r M = M := by
  have iff (i j : X n) : rotate (W r) (Matrix.of M) j i = rotate (W r) (Matrix.of M) i j ↔
      adjoint r M i j = M i j := by
    rw [rotate_apply, rotate_apply, adjoint, div_eq_iff (gibbs_pos r i).ne',
      div_eq_div_iff (Real.sqrt_pos.mpr (gibbs_pos r i)).ne' (Real.sqrt_pos.mpr (gibbs_pos r j)).ne',
      mul_right_comm (Real.sqrt (gibbs r j)), mul_right_comm (Real.sqrt (gibbs r i)), ← sq, ← sq,
      Real.sq_sqrt (gibbs_pos r j).le, Real.sq_sqrt (gibbs_pos r i).le, mul_comm (M i j) (gibbs r i)]
  constructor
  · intro h
    funext i j
    apply (iff i j).mp
    have e := congrArg (fun N : Matrix (X n) (X n) ℝ => N i j) h
    simpa using e
  · intro h
    apply Matrix.ext
    intro i j
    rw [Matrix.conjTranspose_apply,star_trivial]
    exact (iff i j).mpr (congrFun (congrFun h i) j)

theorem q_hermitian (hn : 6 ≤ n) (r : Rates) (w : Fin n → ℝ) :
    (rotate (W r) (Matrix.of (Q r w))).IsHermitian :=
  (rotate_hermitian _ _).mpr (q_selfadjoint hn r w)

theorem sample_selfadjoint (hn : 6 ≤ n) (r : Rates) (w : Fin n → ℝ) (τ : ℝ) :
    adjoint r (sample r w τ) = sample r w τ := by
  apply (rotate_hermitian _ _).mp
  change (rotate (W r) (NormedSpace.exp ℝ (τ • Matrix.of (Q r w)))).IsHermitian
  rw [← rotate_exp]
  apply Matrix.IsHermitian.exp
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, star_trivial, q_hermitian hn r w]

theorem sample_equivalence (hn : 6 ≤ n) (r : Rates) (w : Fin n → ℝ) (τ : ℝ) (ht : 0 < τ)
    (L : List (X n)) (hl : StateList L) (A : Mat n ℝ → Prop)
    (c : Closed realOps L A) (o : A (diagonal realOps (fun _ => realOps.u))) :
    A (sample r w τ) ↔ A (Q r w) :=
  similar_recovery (asAlgebra L hl A c o) (Matrix.of (Q r w)) (W r) (q_hermitian hn r w) τ ht

theorem sample_recovery (hn : 6 ≤ n) (r : Rates) (w : Fin n → ℝ) (τ : ℝ) (ht : 0 < τ)
    (L : List (X n)) (hl : StateList L) : InSingle realOps L (sample r w τ) (Q r w) :=
  fun A c o => (sample_equivalence hn r w τ ht L hl A c o).mp

theorem single_target : SingleTarget := by
  intro n inst hn
  exact sample_recovery hn

theorem adjoint_diag (r : Rates) (f : X n → ℝ) :
    adjoint r (diagonal realOps f) = diagonal realOps f := by
  funext i j
  by_cases e : i = j
  · subst j
    rw [adjoint,mul_comm,mul_div_cancel_right₀ _ (gibbs_pos r i).ne']
  · simp [adjoint,diagonal,realOps,e,Ne.symm e]

theorem adjoint_mul (r : Rates) (L : List (X n)) (hl : StateList L) (M N : Mat n ℝ) :
    adjoint r (product realOps L M N) = product realOps L (adjoint r N) (adjoint r M) := by
  funext i j
  simp only [adjoint, product, sum_eq_Finset L hl,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [realOps]
  have g : gibbs r k ≠ 0 := (gibbs_pos r k).ne'
  have e : gibbs r i ≠ 0 := (gibbs_pos r i).ne'
  field_simp
  ring

theorem star_target : StarTarget := by
  intro n inst hn r v w σ τ L l M h A c o b t p
  apply h (fun N => A (adjoint r N))
  · refine ⟨?_,?_,?_,?_⟩
    · unfold adjoint; simpa [realOps] using c.1
    · intro B C hB hC
      have v := c.2.1 _ _ hB hC
      unfold adjoint at v ⊢
      simpa only [realOps,mul_add,add_div] using v
    · intro a B hB
      have e : adjoint r (fun i j => realOps.mul a (B i j)) =
          fun i j => realOps.mul a (adjoint r B i j) := by
        funext i j
        simp only [adjoint,realOps]
        ring
      rw [e]
      exact c.2.2.1 a _ hB
    · intro B C hB hC
      rw [adjoint_mul r L l]
      exact c.2.2.2 _ _ hC hB
  · rwa [adjoint_diag]
  · rwa [sample_selfadjoint hn]
  · rwa [sample_selfadjoint hn]
  · intro a
    unfold level
    rw [adjoint_diag]
    exact p a
end Kinetic
