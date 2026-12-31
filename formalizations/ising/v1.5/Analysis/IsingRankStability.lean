import IsingRobust
noncomputable section
namespace SCV.Stat.Calibration
variable {W D Y : Type} [Fintype W] [Fintype D] [Fintype Y]

theorem rank_stability (A B : W → D → Y → ℝ) (r : ℝ)
    (margin : ∀ v : D → ℝ, (∑ d, v d^2) = 1 → r ≤ output A v)
    (diff : op (A-B) < r)
    (v : D → ℝ) (kernel : ∀ w y, ∑ d, B w d y * v d = 0) : v = 0 := by
  by_contra ne
  obtain ⟨d,h⟩ := Function.ne_iff.mp ne
  change v d ≠ 0 at h
  have pos : 0 < ∑ d, v d^2 := Finset.sum_pos' (fun d _ => sq_nonneg _)
      ⟨d,Finset.mem_univ _,sq_pos_of_ne_zero h⟩
  let c := Real.sqrt (∑ d, v d^2)
  let u := fun d => v d / c
  have unit : (∑ d, u d^2) = 1 := by
    simp only [u,div_pow,← Finset.sum_div,c,Real.sq_sqrt pos.le,div_self pos.ne']
  have eq (w : W) (y : Y) : ∑ d, (A-B) w d y * u d = ∑ d, A w d y * u d := by
    simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,u,← mul_div_assoc,← Finset.sum_div,kernel,zero_div,sub_zero]
  have ok : output (A-B) u = output A u := by simp only [output,eq]
  exact (not_le_of_lt diff) ((margin u unit).trans (ok ▸ output_le_operator (A-B) u unit.le :
    output A u ≤ op (A-B)))
end SCV.Stat.Calibration
