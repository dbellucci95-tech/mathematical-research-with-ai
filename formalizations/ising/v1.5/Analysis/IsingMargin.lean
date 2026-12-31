import IsingVariance
noncomputable section
namespace SCV.Stat.Calibration
open Finset
variable {W D Y : Type} [Fintype W] [Fintype D] [Fintype Y]

theorem deterministic_bound [Nonempty W] (A : W → D → Y → ℝ) (r : ℝ)
    (b : ∀ w d, ∑ y, |A w d y| ≤ r) :
    frobSq A ≤ (Fintype.card D : ℝ) * r^2 := by
  have H (w : W) (d : D) : ∑ y, A w d y ^ 2 ≤ r^2 := by
    have e : 0 ≤ r := le_trans (sum_nonneg fun _ _ => abs_nonneg _) (b w d)
    calc
      _ ≤ ∑ y, |A w d y| * r := by
        apply sum_le_sum
        intro y hy
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_left ((single_le_sum (f:=fun i => |A w d i|)
          (fun i _ => abs_nonneg _) hy).trans (b w d)) (abs_nonneg _)
      _ ≤ _ := by rw [← sum_mul,sq]; exact mul_le_mul_of_nonneg_right (b w d) e
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card W : ℝ))).mpr
  refine (sum_le_sum (fun w _ => sum_le_sum (fun d _ => H w d))).trans ?_
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (mul_comm _ _)

theorem normalized_bound [Nonempty W] (A : W → D → Y → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (b : ∀ w d, ∑ y, |A w d y| ≤ r) :
    op A ≤ Real.sqrt (Fintype.card D) * r := by
  refine (operator_le_frobenius _).trans ((Real.sqrt_le_sqrt (deterministic_bound A r b)).trans ?_)
  rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hr]

theorem revised_margin [Nonempty W] (h : Fintype.card D = 64) (A : W → D → Y → ℝ)
    (δ : ℝ) (p : 0 ≤ δ) (k : δ ≤ 424/1000000)
    (b : ∀ w d, ∑ y, |A w d y| ≤ 4*(3/20)*δ) : op A < 20395/10000000 := by
  have r := normalized_bound A _ (by positivity : 0 ≤ 4*(3/20)*δ) b
  rw [h,show Real.sqrt ((64:ℕ) : ℝ) = 8 by rw [show ((64:ℕ):ℝ) = (8:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]] at r
  linarith

theorem concave_min {T : Type} (L : W → T → ℝ) (p q : W → ℝ) (a b t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (hp : ∀ d, a ≤ ∑ w, p w * L w d) (hq : ∀ d, b ≤ ∑ w, q w * L w d) (d : T) :
    t*a+(1-t)*b ≤ ∑ w, (t*p w+(1-t)*q w)*L w d := by
  have k := add_le_add (mul_le_mul_of_nonneg_left (hp d) t0)
    (mul_le_mul_of_nonneg_left (hq d) (sub_nonneg.mpr t1))
  simpa only [add_mul,sum_add_distrib,mul_sum,mul_assoc] using k
end SCV.Stat.Calibration
