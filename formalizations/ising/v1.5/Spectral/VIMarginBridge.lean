import VIGram
import VIPerturb

noncomputable section
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample SCV.Stat.Calibration AuxBound
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem via_factor
    (links : ∀ (w : Fin 79) (t : Fin 7), vectorT (get true) t
      ((menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩) = rd (rows553 w t))
    (certificate : ∀ i j : Idx, safeEntry i j = true)
    (b k : ℝ) (nk : k ≠ 0) (p : params true b k) :
    ∀ v : Fin 64 → ℝ, (∑ i, v i^2) = 1 → 203950001/100000000000 ≤ output (fullA b k nk) v := by
  refine AuxBound.lower (fullA b k nk) (fun i j => (fac i j : ℝ)/10^26)
    (79*(20395/10000000:ℝ)^2 + 1/10^11) (2/10^14) _ ?_ (by norm_num)
  intro i j
  have g : |(∑ w, ∑ y, fullA b k nk w i y * fullA b k nk w j y) -
      (gramInt i j : ℝ)/10^52| ≤ 1/10^14 := by
    have e := fullA_close b k nk p i j
    by_cases h : tally (decode i) = tally (decode j)
    · simpa only [gramInt,if_pos h,esum_eq,links] using e
    · simpa only [gramInt,if_neg h,Nat.cast_zero,zero_div] using e
  have test := certificate i j
  simp only [safeEntry,decide_eq_true_eq,squareSum_eq,shiftInt] at test
  have h := AuxBound.convertInt (gramInt i j) (fac i) (fac j) i j test
  exact (abs_sub_le _ ((gramInt i j : ℝ)/10^52) _).trans
    ((add_le_add g h).trans (by norm_num))

end Kinetic.Uniform.Grid.Fast.VI
