import SpectralLaws
noncomputable section
namespace Kinetic

theorem has_prefactor (r : Rates) : ∃ a : ℝ → ℝ, (∀ x : Pair, 0 < a (t x)) ∧ ∀ x,
    r.c (t x) = a (t x) * Real.exp (-(r.b+r.k*t x)) ∧
    r.d (t x) = a (t x) * Real.exp (r.b+r.k*t x) := by
  refine ⟨fun z => r.c z * Real.exp (r.b+r.k*z),fun x => mul_pos (r.cp x) (Real.exp_pos _),?_⟩
  intro x
  constructor
  · rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  rw [r.db,mul_assoc,← Real.exp_add,two_mul]

theorem equal_heat_prod (a b : ℝ)
    (e : (1 + Real.exp (2*a))⁻¹ * (1 + Real.exp (-2*a))⁻¹ =
        (1 + Real.exp (2*b))⁻¹ * (1 + Real.exp (-2*b))⁻¹) : a = b ∨ a = -b := by
  rw [← mul_inv,← mul_inv,inv_inj,neg_mul,neg_mul,Real.exp_neg,Real.exp_neg] at e
  have x := Real.exp_pos (2*a)
  have y := Real.exp_pos (2*b)
  field_simp at e
  have g : (Real.exp (2*a) - Real.exp (2*b)) * (Real.exp (2*a) * Real.exp (2*b) - 1) = 0 := by
    linear_combination e
  rcases mul_eq_zero.mp g with p|p
  · have := Real.exp_injective (sub_eq_zero.mp p)
    exact Or.inl (by linarith)
  rw [← Real.exp_add,sub_eq_zero,Real.exp_eq_one_iff] at p
  exact Or.inr (by linarith)

theorem heat_nonconstant (b k : ℝ) (nk : k ≠ 0) : ¬ Constant (Kinetics.heat b k nk) := by
  rintro ⟨a,c⟩
  have u := equal_heat_prod (b+k*(-2)) (b+k*0) a
  have v := equal_heat_prod (b+k*0) (b+k*2) c
  apply nk
  rcases u with h|h <;> rcases v with l|l <;> linarith

theorem metropolis_prod (b k : ℝ) (nk : k ≠ 0) (t : ℝ) :
    prod (Kinetics.metropolis b k nk) t = Real.exp (-2 * |b+k*t|) := by
  change min 1 (Real.exp (-2*(b+k*t))) * min 1 (Real.exp (2*(b+k*t))) = _
  rcases le_total 0 (b+k*t) with z|z
  · rw [abs_of_nonneg z,min_eq_right (Real.exp_le_one_iff.mpr (by linarith)),
      min_eq_left (Real.one_le_exp_iff.mpr (by linarith)),mul_one]
  rw [abs_of_nonpos z,min_eq_left (Real.one_le_exp_iff.mpr (by linarith)),
    min_eq_right (Real.exp_le_one_iff.mpr (by linarith)),one_mul]
  congr 1;ring

theorem metropolis_nonconstant (b k : ℝ) (nk : k ≠ 0) : ¬ Constant (Kinetics.metropolis b k nk) := by
  rintro ⟨a,c⟩
  rw [metropolis_prod,metropolis_prod,Real.exp_eq_exp] at a c
  apply nk
  rw [abs_eq_max_neg,abs_eq_max_neg] at a c
  simp only [max_def] at a c
  split_ifs at a c <;> linarith
end Kinetic
