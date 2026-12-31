import IsingKL
import LayerTVSeries
import SpectralTail
noncomputable section
namespace SCV.Stat
open Finset
open scoped Classical

theorem tilted_bound (p t : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (ht : 0 ≤ t) :
    p * Real.exp t ≤ (p + t/4) * (1-p + p * Real.exp t) := by
  let a := Real.exp (t/2)
  have a1 : 1 ≤ a := Real.one_le_exp_iff.mpr (by linarith)
  have e : Real.exp t = a^2 := by
    unfold a
    rw [sq,← Real.exp_add,add_halves]
  have h : 0 ≤ (1-p+p*a^2) := add_nonneg (by linarith) (mul_nonneg hp (sq_nonneg _))
  have s := Kinetic.Layer.TV.exp_linear (show 0 ≤ t/2 by linarith)
  change 2*(a-1) ≤ t/2*(a+1) at s
  rw [e]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < a + 1 by linarith)
  have u := mul_nonneg (sub_nonneg.mpr a1) (sq_nonneg (1-p-p*a))
  have v := mul_le_mul_of_nonneg_right s h
  linarith only [u,v]

theorem numerical : (0.95 : ℝ) < 1 - 8*Real.exp (-2*260*(0.1)^2) := by
  have B := Kinetic.Uniform.first_le (Kinetic.Uniform.coeff_sum (26/5))
    (Kinetic.Uniform.coeff_nonneg (by norm_num)) 10
  have u : (160:ℝ) < Real.exp (26/5) := by
    apply lt_of_lt_of_le _ B
    norm_num [Finset.sum_range_succ,Kinetic.Uniform.coeff,Nat.factorial]
  rw [show (-2*260*(0.1:ℝ)^2) = -(26/5) by norm_num,Real.exp_neg]
  have e := (inv_lt_inv₀ (by linarith : 0 < Real.exp (26/5)) (by norm_num : (0:ℝ)<160)).mpr u
  linarith
end SCV.Stat
