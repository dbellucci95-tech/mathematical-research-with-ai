import LayerTVSeries
noncomputable section
namespace Kinetic.Layer.TV
open Ising
open scoped Classical
variable {n : ℕ}

def Good (f : F n) (a b : ℝ) :=
  (∀ x, 0 ≤ f x ∧ f x ≤ a) ∧ ∀ x y, (sensor x = sensor y ∧
  ∀ i : Fin n, i.val = 0 → x i = y i) → f x - f y ≤ b

abbrev MatR (n : ℕ) := Matrix (X n) (X n) ℝ

theorem series (A : MatR n) (f : F n) (x : X n) :
    HasSum (fun m : ℕ => (m.factorial : ℝ)⁻¹ * (A^m).mulVec f x)
      ((NormedSpace.exp ℝ A).mulVec f x) := by
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,← mul_assoc]
  exact hasSum_sum (fun y _ => (exp_entry A x y).mul_right (f y))

theorem flow (A : MatR n) (d k : ℝ)
    (move : ∀ (f : F n) a b, Good f a b →
      Good ((A + Matrix.diagonal (fun _ => d)).mulVec f) (d*a) (d*(b+k*a)))
    {f : F n} {b : ℝ} (g : Good f 1 b)
    (st : Stochastic (n:=n) (NormedSpace.exp ℝ A : MatR n)) :
    Good ((NormedSpace.exp ℝ A).mulVec f) 1 (b+d*k) := by
  let B := A + Matrix.diagonal (fun _ => d)
  have iter (m : ℕ) : Good ((B^m).mulVec f) (d^m) (d^m*(b+m*k)) := by
    induction m with
    | zero => simpa only [pow_zero,Matrix.one_mulVec,Nat.cast_zero,zero_mul,add_zero,one_mul] using g
    | succ m ih =>
      have q := move _ _ _ ih
      change Good (B.mulVec ((B^m).mulVec f)) _ _ at q
      rw [Matrix.mulVec_mulVec,← pow_succ',← pow_succ'] at q
      convert q using 1
      push_cast; ring
  constructor
  · intro x
    simp only [Matrix.mulVec,dotProduct]
    refine ⟨Finset.sum_nonneg fun y _ => mul_nonneg (st.1 x y) (g.1 y).1,?_⟩
    exact le_trans (Finset.sum_le_sum (fun y _ =>
      mul_le_of_le_one_right (st.1 x y) (g.1 y).2)) (st.2 x).le
  intro x y e
  have a := (series B f x).sub (series B f y)
  have c := ((exp_sum d).mul_right b).add ((moment d).mul_right k)
  have q := hasSum_le (fun m => show (m.factorial : ℝ)⁻¹ * (B^m).mulVec f x -
    (m.factorial : ℝ)⁻¹ * (B^m).mulVec f y ≤ _ from by
      rw [← mul_sub]
      refine le_trans (mul_le_mul_of_nonneg_left ((iter m).2 x y e) (by positivity)) ?_
      dsimp only
      exact (by ring_nf;exact le_rfl)) a c
  have co : Commute A (Matrix.diagonal (fun _ => d)) := by
    apply Matrix.ext
    intro x y
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]
  have z (x : X n) : (NormedSpace.exp ℝ B).mulVec f x =
      Real.exp d * (NormedSpace.exp ℝ A).mulVec f x := by
    unfold B
    rw [Matrix.exp_add_of_commute ℝ _ _ co,Matrix.exp_diagonal]
    simp only [Matrix.mulVec,dotProduct,Matrix.mul_diagonal,Pi.coe_exp,
      ← Real.exp_eq_exp_ℝ,Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [z,z,← mul_sub, mul_assoc (Real.exp d) d, ← mul_add] at q
  exact le_of_mul_le_mul_left q (Real.exp_pos _)
end Kinetic.Layer.TV
