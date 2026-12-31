import SpectralEquilibrium

noncomputable section
namespace Kinetic
open Ising
variable {n : ℕ} [NeZero n] {L : List (X n)}

omit [NeZero n] in
theorem mat_assoc (l : StateList L) (A B C : Mat n ℝ) :
    product realOps L (product realOps L A B) C = product realOps L A (product realOps L B C) := by
  simp only [product_eq_matrix L l]
  exact mul_assoc (Matrix.of A) (Matrix.of B) (Matrix.of C)

omit [NeZero n] in
theorem mat_sub (l : StateList L) (A B C : Mat n ℝ) :
    product realOps L A (B-C) = product realOps L A B - product realOps L A C := by
  simp only [product_eq_matrix L l]
  exact mul_sub (Matrix.of A) (Matrix.of B) (Matrix.of C)

omit [NeZero n] in
theorem sub_mat (l : StateList L) (A B C : Mat n ℝ) :
    product realOps L (A-B) C = product realOps L A C - product realOps L B C := by
  simp only [product_eq_matrix L l]
  exact sub_mul (Matrix.of A) (Matrix.of B) (Matrix.of C)

theorem adj_sub (r : Rates) (A B : Mat n ℝ) :
    adjoint r (A - B) = adjoint r A - adjoint r B := by
  funext i j
  simp [adjoint,mul_sub,sub_div]

omit [NeZero n] in
theorem avg_idem (l : StateList L) :
    product realOps L (average realOps) (average realOps) = average realOps := by
  funext i j
  have e : Ising.Symmetric (fun k : X n => average realOps k j) := by
    intro k
    simp only [average,refl_refl,realOps.comm]
    split_ifs <;> rfl
  exact congrFun ((avgFixed laws l _).mpr e) i

def positiveSquare (r : Rates) (L : List (X n)) (K : Mat n ℝ) :=
  product realOps L (adjoint r K) K

def residual (L : List (X n)) (K : Mat n ℝ) :=
  product realOps L K (average realOps) - pkp L K

theorem defect_identity (r : Rates) (l : StateList L) (K : Mat n ℝ) :
    pkp L (positiveSquare r L K) - positiveSquare r L (pkp L K) =
    positiveSquare r L (residual L K) := by
  let A := product realOps L K (average realOps)
  have e : pkp L (positiveSquare r L K) = positiveSquare r L A := by
    unfold A positiveSquare pkp
    rw [adjoint_mul r L l,adjoint_avg]
    simp only [mat_assoc l]
  have proj : product realOps L (average realOps) (pkp L K) = pkp L K := by
    unfold pkp
    rw [← mat_assoc l,avg_idem l]
  have ortho : product realOps L (adjoint r (pkp L K)) (residual L K) = 0 := by
    have z : product realOps L (average realOps) (residual L K) = 0 := by
      unfold residual
      rw [mat_sub l,proj]
      exact sub_self _
    change product realOps L (adjoint r (product realOps L (average realOps) A)) _ = _
    rw [adjoint_mul r L l,adjoint_avg,mat_assoc l,z,product_eq_matrix L l]
    exact mul_zero (Matrix.of (adjoint r A))
  have b : product realOps L (adjoint r (pkp L K)) (pkp L K) =
      product realOps L (adjoint r A) (pkp L K) := by
    rw [show adjoint r (pkp L K) = product realOps L (adjoint r A) (average realOps)
      from (adjoint_mul r L l (average realOps) A).trans (by rw [adjoint_avg]),mat_assoc l,proj]
  rw [e]
  unfold positiveSquare
  rw [b,← mat_sub l]
  change product realOps L (adjoint r A) (residual L K) =
      product realOps L (adjoint r (A - pkp L K)) (residual L K)
  rw [adj_sub,sub_mat l,ortho,sub_zero]

theorem square_zero (r : Rates) (l : StateList L) (K : Mat n ℝ) :
    positiveSquare r L K = 0 ↔ K = 0 := by
  constructor
  · intro h
    funext j i
    have z := congrFun (congrFun h i) i
    simp only [positiveSquare, product, adjoint, sum_eq_Finset L l] at z
    change ∑ k, gibbs r k * K k i / gibbs r i * K k i = 0 at z
    have form (k : X n) : gibbs r k * K k i / gibbs r i * K k i = gibbs r k / gibbs r i * (K k i)^2 := by ring
    simp only [form] at z
    have nonneg (k : X n) (_ : k ∈ Finset.univ) : 0 ≤ gibbs r k / gibbs r i * (K k i)^2 :=
      mul_nonneg (div_pos (gibbs_pos r k) (gibbs_pos r i)).le (sq_nonneg _)
    have e := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp z j (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left (div_pos (gibbs_pos r j) (gibbs_pos r i)).ne')
  · rintro rfl
    unfold positiveSquare
    rw [product_eq_matrix L l]
    exact mul_zero (Matrix.of (adjoint r 0))

theorem equilibrium_descent (r : Rates) (l : StateList L) (K : Mat n ℝ) :
    Descends realOps L K ↔ pkp L (positiveSquare r L K) = positiveSquare r L (pkp L K) := by
  rw [← sub_eq_zero,defect_identity r l,square_zero r l]
  unfold residual
  rw [sub_eq_zero,eq_comm]
  rfl

theorem reversible_repetition (r : Rates) (l : StateList L) (K : Mat n ℝ) (rev : adjoint r K = K) :
    Descends realOps L K ↔ pkp L (product realOps L K K) = positiveSquare r L (pkp L K) := by
  rw [equilibrium_descent r l]
  unfold positiveSquare
  rw [rev]
end Kinetic
