import SpectralOperational
noncomputable section
namespace Kinetic.Kinetics

theorem heat_ratio (z : ℝ) :
    (1 + Real.exp (-2*z))⁻¹ = (1 + Real.exp (2*z))⁻¹ * Real.exp (2*z) := by
  rw [neg_mul,Real.exp_neg]
  have e := (Real.exp_pos (2*z)).ne'
  have p := (add_pos one_pos (Real.exp_pos (2*z))).ne'
  field_simp
  ring

def heat (b k : ℝ) (nk : k ≠ 0) : Rates where
  b := b
  k := k
  nk := nk
  c := fun x => (1 + Real.exp (2*(b+k*x)))⁻¹
  d := fun x => (1 + Real.exp (-2*(b+k*x)))⁻¹
  cp := fun _ => inv_pos.mpr (add_pos one_pos (Real.exp_pos _))
  dp := fun _ => inv_pos.mpr (add_pos one_pos (Real.exp_pos _))
  db := fun _ => heat_ratio _

theorem metropolis_ratio (z : ℝ) :
    min 1 (Real.exp (2*z)) = min 1 (Real.exp (-2*z)) * Real.exp (2*z) := by
  rw [neg_mul,Real.exp_neg]
  have p := Real.exp_pos (2*z)
  rcases le_total (Real.exp (2*z)) 1 with h|h
  · rw [min_eq_right h,min_eq_left (one_le_inv₀ p |>.mpr h),one_mul]
  · rw [min_eq_left h,min_eq_right (inv_le_one_of_one_le₀ h),inv_mul_cancel₀ p.ne']

def metropolis (b k : ℝ) (nk : k ≠ 0) : Rates where
  b := b
  k := k
  nk := nk
  c := fun x => min 1 (Real.exp (-2*(b+k*x)))
  d := fun x => min 1 (Real.exp (2*(b+k*x)))
  cp := fun _ => lt_min one_pos (Real.exp_pos _)
  dp := fun _ => lt_min one_pos (Real.exp_pos _)
  db := fun _ => metropolis_ratio _

def symmetric (b k : ℝ) (nk : k ≠ 0) (ν : ℝ → ℝ) (hν : ∀ x, 0 < ν (t x)) : Rates where
  b := b
  k := k
  nk := nk
  c := fun x => ν x * Real.exp (-(b+k*x))
  d := fun x => ν x * Real.exp (b+k*x)
  cp := fun x => mul_pos (hν x) (Real.exp_pos _)
  dp := fun x => mul_pos (hν x) (Real.exp_pos _)
  db := by
    intro x
    rw [mul_assoc,← Real.exp_add,show -(b+k*t x)+2*(b+k*t x)=b+k*t x by ring]

def arrhenius (b k : ℝ) (nk : k ≠ 0) (a : ℝ) (ha : 0 < a) : Rates :=
  symmetric b k nk (fun _ => a) (fun _ => ha)

theorem arrhenius_constant (b k : ℝ) (nk : k ≠ 0) (a : ℝ) (ha : 0 < a) :
    Constant (arrhenius b k nk a ha) := by
  have eq (z : ℝ) : prod (arrhenius b k nk a ha) z = a^2 := by
    change a * Real.exp (-(b+k*z)) * (a * Real.exp (b+k*z)) = a^2
    rw [mul_mul_mul_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one,sq]
  simp only [Constant,eq,and_self]

def barrier (b k : ℝ) (nk : k ≠ 0) (a γ : ℝ) (ha : 0 < a) (hγ : 0 < γ) : Rates where
  b := b
  k := k
  nk := nk
  c := fun x => a * Real.exp (-γ * (1+(b+k*x)/(2*γ))^2)
  d := fun x => a * Real.exp (-γ * (1-(b+k*x)/(2*γ))^2)
  cp := fun _ => mul_pos ha (Real.exp_pos _)
  dp := fun _ => mul_pos ha (Real.exp_pos _)
  db := by
    intro x
    have e : -γ*(1-(b+k*t x)/(2*γ))^2 = -γ*(1+(b+k*t x)/(2*γ))^2 + 2*(b+k*t x) := by
      field_simp
      ring
    rw [mul_assoc,← Real.exp_add,e]

theorem heat_fields (b k : ℝ) (nk : k ≠ 0) {B C : ℝ}
    (hb : Real.exp (2*b) = B) (hk : Real.exp (4*k) = C) :
    let r := heat b k nk
    r.c (-2) = (1+B/C)⁻¹ ∧ r.c 0 = (1+B)⁻¹ ∧ r.c 2 = (1+B*C)⁻¹ ∧
    ∀ x, r.d x = 1 - r.c x := by
  dsimp only [heat]
  refine ⟨?_,?_,?_,?_⟩
  · rw [show 2*(b+k*(-2)) = 2*b-4*k by ring,Real.exp_sub,hb,hk]
  · simp [hb]
  · rw [show 2*(b+k*2) = 2*b+4*k by ring,Real.exp_add,hb,hk]
  · intro x
    rw [heat_ratio]
    have p := (add_pos one_pos (Real.exp_pos (2*(b+k*x)))).ne'
    field_simp

theorem design_fields (b k : ℝ) (nk : k ≠ 0)
    (h : (Real.exp (2*b) = 3/2 ∧ Real.exp (4*k) = 400) ∨
      (Real.exp (2*b) = 1 ∧ Real.exp (4*k) = 1340)) :
    let r := heat b k nk
    ((r.c (-2) = 800/803 ∧ r.c 0 = 2/5 ∧ r.c 2 = 1/601) ∨
      (r.c (-2) = 1340/1341 ∧ r.c 0 = 1/2 ∧ r.c 2 = 1/1341)) ∧ ∀ x, r.d x = 1 - r.c x := by
  rcases h with ⟨hb,hk⟩|⟨hb,hk⟩
  · obtain ⟨a,c,d,e⟩ := heat_fields b k nk hb hk
    refine ⟨Or.inl ?_,e⟩
    norm_num [a,c,d]
  · obtain ⟨a,c,d,e⟩ := heat_fields b k nk hb hk
    refine ⟨Or.inr ?_,e⟩
    norm_num [a,c,d]
end Kinetic.Kinetics
