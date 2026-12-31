import SpectralProtocol
noncomputable section
namespace Kinetic
open Ising Protocol
variable {n : ℕ} [NeZero n]

theorem equilibrium_pos (r : Rates) (x : X n) : 0 < equilibrium r x :=
  div_pos (gibbs_pos r x) (partition_pos r)

def normalizedW (r : Rates) : (Matrix (X n) (X n) ℝ)ˣ where
  val := Matrix.diagonal fun x => Real.sqrt (equilibrium r x)
  inv := Matrix.diagonal fun x => (Real.sqrt (equilibrium r x))⁻¹
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    apply Eq.trans _ Matrix.diagonal_one
    apply congrArg Matrix.diagonal
    funext x
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (equilibrium_pos r x)).ne'
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    apply Eq.trans _ Matrix.diagonal_one
    apply congrArg Matrix.diagonal
    funext x
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (equilibrium_pos r x)).ne'

theorem normalized_reflect (r : Rates) : Equivariance (normalizedW (n:=n) r).val := by
  intro i j
  change Matrix.diagonal (fun x => Real.sqrt (equilibrium r x)) (reflect i) (reflect j) =
    Matrix.diagonal (fun x => Real.sqrt (equilibrium r x)) i j
  have re : reflect i = reflect j ↔ i = j := ⟨reflectInj,congrArg _⟩
  simp [Matrix.diagonal,re,equilibrium,gibbs_reflect]

theorem normalized_rotate (r : Rates) (M : Matrix (X n) (X n) ℝ) :
    rotate (normalizedW r) M = rotate (W r) M := by
  apply Matrix.ext
  intro i j
  change (Matrix.diagonal (fun x : X n => Real.sqrt (equilibrium r x)) * M *
    Matrix.diagonal (fun x : X n => (Real.sqrt (equilibrium r x))⁻¹) : Matrix (X n) (X n) ℝ) i j =
      rotate (W r) (Matrix.of M) i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,rotate_apply]
  simp only [equilibrium,Real.sqrt_div (gibbs_pos r _).le,Matrix.of_apply]
  have z := (Real.sqrt_pos.mpr (partition_pos (n:=n) r)).ne'
  have d := (Real.sqrt_pos.mpr (gibbs_pos r j)).ne'
  field_simp

theorem normalized_hermitian (hn : 6 ≤ n) (r : Rates) (w : Fin n → ℝ) :
    (rotate (normalizedW r) (Matrix.of (Q r w))).IsHermitian := by
  rw [normalized_rotate]
  exact q_hermitian hn r w

theorem normalized_adjoint (r : Rates) (M : Mat n ℝ) (i j : X n) :
    adjoint r M i j = equilibrium r j * M j i / equilibrium r i := by
  simp only [equilibrium,adjoint]
  have z := (partition_pos (n:=n) r).ne'
  have g := (gibbs_pos r i).ne'
  field_simp

theorem equilibrium_stationary (hn : 6 ≤ n) (r : Rates) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (τ : ℝ) (ht : 0 ≤ τ) (x : X n) :
    ∑ y, equilibrium r y * sample r w τ y x = equilibrium r x := by
  simp only [equilibrium,div_mul_eq_mul_div,← Finset.sum_div,sample_stationary hn r w hw τ ht x]
end Kinetic
