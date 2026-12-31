import SampleSpec
noncomputable section
namespace Sample
open Matrix
variable {r : ℕ}
theorem small_error (C A M : MatR r) (err : ∀ i j, |(D:ℝ)*M i j - A i j| ≤ 20000)
    (bound : ∀ i, (∑ j, |(if i=j then (D:ℝ)*F else 0) - (C*A) i j|) +
    20000*r*(∑ k, |C i k|) < (D:ℝ)*F) (i : Fin r) :
    (∑ j, |(if i=j then (D:ℝ)*F else 0) - (C*((D:ℝ) • M)) i j|) < (D:ℝ)*F := by
  apply lt_of_le_of_lt _ (bound i)
  have e (j : Fin r) : |(C*A) i j - (C*((D:ℝ) • M)) i j| ≤ 20000 * ∑ k, |C i k| := by
    rw [mul_apply,mul_apply,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro k _
    rw [← mul_sub,abs_mul,smul_apply,smul_eq_mul,abs_sub_comm,mul_comm (20000:ℝ)]
    exact mul_le_mul_of_nonneg_left (err _ _) (abs_nonneg _)
  have t := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    (abs_sub_le (if i=j then (D:ℝ)*F else 0) ((C*A) i j) ((C*((D:ℝ) • M)) i j)).trans
      (add_le_add le_rfl (e j)))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  convert t using 1
  ring
theorem residual_unit (C A M : MatR r) (err : ∀ i j, |(D:ℝ)*M i j - A i j| ≤ 20000)
    (bound : ∀ i, (∑ j, |(if i=j then (D:ℝ)*F else 0) - (C*A) i j|) +
    20000*r*(∑ k, |C i k|) < (D:ℝ)*F) : IsUnit M := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  let z := u-v
  have zero : M *ᵥ z = 0 := by rw [show z = u-v from rfl, mulVec_sub,huv,sub_self]
  by_contra ne
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => |z j|) ⟨k,Finset.mem_univ _⟩
  have pos : 0 < |z i| := lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hk)) (hi k (Finset.mem_univ _))
  let d := (D:ℝ)*F
  let B := C * ((D:ℝ) • M)
  have bz : B *ᵥ z = 0 := by
    have e : ((D:ℝ) • M) *ᵥ z = 0 := by
      funext a
      have t := congrFun zero a
      simp only [mulVec,dotProduct,Pi.zero_apply] at t
      simp only [mulVec,dotProduct,smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,t,mul_zero,Pi.zero_apply]
    rw [show B = C * ((D:ℝ) • M) from rfl,← mulVec_mulVec,e,mulVec_zero]
  have eq : ∑ j, ((if i=j then d else 0) - B i j)*z j = d*z i := by
    simp only [sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
    change d*z i - (B *ᵥ z) i = _
    rw [bz]; simp
  have bd := small_error C A M err bound i
  have hd : 0 ≤ d := by unfold d; exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have bad : |d*z i| < d * |z i| := by
    rw [←eq]
    apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right bd pos)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hi j hj) (abs_nonneg _)
  rw [abs_mul,abs_of_nonneg hd] at bad
  exact lt_irrefl _ bad
