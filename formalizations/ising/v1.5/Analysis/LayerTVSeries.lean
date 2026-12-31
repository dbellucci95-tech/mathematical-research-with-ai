import SpectralMarkov
noncomputable section
namespace Kinetic.Layer.TV

theorem exp_sum (u : ℝ) :
    HasSum (fun m : ℕ => (m.factorial : ℝ)⁻¹ * u^m) (Real.exp u) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) u

theorem moment (u : ℝ) :
    HasSum (fun m : ℕ => (m.factorial : ℝ)⁻¹ * u^m*m) (Real.exp u*u) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,Nat.cast_zero,mul_zero,sub_zero]
  convert (exp_sum u).mul_right u using 1
  funext m
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  have g : (m:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

theorem exp_linear {u : ℝ} (p : 0 ≤ u) : 2*(Real.exp u-1) ≤ u*(Real.exp u+1) := by
  have a := (hasSum_nat_add_iff' 2).mpr ((exp_sum u).mul_left 2)
  have b := (hasSum_nat_add_iff' 2).mpr (moment u)
  have g := hasSum_le (fun m => show 2*((((m+2).factorial : ℝ)⁻¹) * u^(m+2)) ≤
      (((m+2).factorial : ℝ)⁻¹) * u^(m+2)*((m+2:ℕ):ℝ) from by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by push_cast; simp) (by positivity)) a b
  simp [Finset.sum_range_succ] at g
  linarith

def logistic (a : ℝ) := (1+Real.exp (2*a))⁻¹

theorem log_lip {a b : ℝ} (h : a ≤ b) :
    logistic a - logistic b ≤ (b-a)/2 := by
  let r := Real.exp (b-a)
  let t := Real.exp (2*a)
  have pr : 0 < r := Real.exp_pos _
  have pt : 0 < t := Real.exp_pos _
  have e : Real.exp (2*b) = t*r^2 := by
    unfold r t; rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; push_cast; ring
  have d : 1 ≤ r := Real.one_le_exp_iff.mpr (sub_nonneg.mpr h)
  calc
    logistic a - logistic b ≤ (r-1)/(r+1) := by
      unfold logistic
      rw [e]
      change (1+t)⁻¹ - (1+t*r^2)⁻¹ ≤ _
      have p := mul_nonneg (sub_nonneg.mpr d) (sq_nonneg (t*r-1))
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [p]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by linarith : 0 < r+1) (by norm_num : (0:ℝ)<2),mul_comm]
      exact exp_linear (sub_nonneg.mpr h)
end Kinetic.Layer.TV
