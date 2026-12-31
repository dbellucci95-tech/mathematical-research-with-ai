import VIFloor
import VIUpper
import VIRay
import VIPerturb

noncomputable section
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample SCV.Stat.Calibration AuxBound Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem close_first     (b k : ℝ) (nk : k ≠ 0) (p : params true b k) :
    ∀ i j, |(∑ w, ∑ y, fullA b k nk w i y * fullA b k nk w j y) -
      ((∑ k, ((fac i k : ℝ)/10^26)*((fac j k : ℝ)/10^26)) +
      if i=j then 79*(20395/10000000:ℝ)^2 + 1/10^11 else 0)| ≤ 2/10^14 := by
  intro i j
  have g : |(∑ w, ∑ y, fullA b k nk w i y * fullA b k nk w j y) -
      (gramInt i j : ℝ)/10^52| ≤ 1/10^14 := by
    have e := fullA_close b k nk p i j
    by_cases h : tally (decode i) = tally (decode j)
    · simpa only [gramInt,if_pos h,esum_eq,rows553_eq] using e
    · simpa only [gramInt,if_neg h,Nat.cast_zero,zero_div] using e
  have test := integer_gram i j
  simp only [safeEntry,decide_eq_true_eq,squareSum_eq,shiftInt] at test
  have h := AuxBound.convertInt (gramInt i j) (fac i) (fac j) i j test
  exact (abs_sub_le _ ((gramInt i j : ℝ)/10^52) _).trans
    ((add_le_add g h).trans (by norm_num))

theorem witness_upper     (b k : ℝ) (nk : k ≠ 0) (p : params true b k) :
    ∃ v : Fin 64 → ℝ, (∑ i, v i^2) = 1 ∧ output (fullA b k nk) v < 203972/100000000 :=
  AuxBound.upper _ fac ray (close_first b k nk p) ray_int

theorem convertSecond (g : ℕ) (u v : Fin 64 → ℤ) (i j : Fin 64)
    (h : |(g : ℤ) - ((∑ k, u k * v k) + if i=j then 79*20397^2*10^38+10^41 else 0)| ≤ 2*10^38) :
    |(g : ℝ)/10^52 - ((∑ k, ((u k : ℝ)/10^26)*((v k : ℝ)/10^26)) +
      if i=j then 79*(20397/10000000:ℝ)^2 + 1/10^11 else 0)| ≤ 2/10^14 := by
  have hh : |(g : ℝ) - ((∑ k, (u k : ℝ) * (v k : ℝ)) +
      if i=j then 79*20397^2*10^38+10^41 else 0)| ≤ 2*10^38 := by
    exact_mod_cast h
  have grid : ∀ k, ((u k : ℝ)/10^26)*((v k : ℝ)/10^26) =
      (u k : ℝ) * (v k : ℝ) / 10^52 := by
    intro k
    rw [div_mul_div_comm]
    norm_num
  have shift : (if i=j then 79*(20397/10000000:ℝ)^2 + 1/10^11 else 0) =
      (if i=j then 79*20397^2*10^38+10^41 else 0) / (10:ℝ)^52 := by
    split <;> norm_num
  simp_rw [grid]
  rw [← sum_div,shift,← add_div,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<10^52)]
  exact (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ)≤10^52)).trans (by norm_num)

theorem close_second (f : Idx → Idx → ℤ)
    (step : ∀ i j : Idx, |squareSum i j - ((∑ k, f i k * f j k) +
      if i=j then 79*(20397^2-20395^2)*10^38 else 0)| ≤ 10^38)
    (b k : ℝ) (nk : k ≠ 0) (p : params true b k) :
    ∀ v : Fin 64 → ℝ, (∑ i, v i^2) = 1 → 20397/10000000 ≤ output (fullA b k nk) v := by
  refine AuxBound.lower (fullA b k nk) (fun i j => (f i j : ℝ)/10^26)
    (79*(20397/10000000:ℝ)^2 + 1/10^11) (3/10^14) _ ?_ (by norm_num)
  intro i j
  have g : |(∑ w, ∑ y, fullA b k nk w i y * fullA b k nk w j y) -
      (gramInt i j : ℝ)/10^52| ≤ 1/10^14 := by
    have e := fullA_close b k nk p i j
    by_cases h : tally (decode i) = tally (decode j)
    · simpa only [gramInt,if_pos h,esum_eq,rows553_eq] using e
    · simpa only [gramInt,if_neg h,Nat.cast_zero,zero_div] using e
  have test := integer_gram i j
  simp only [safeEntry,decide_eq_true_eq,shiftInt] at test
  have h := convertSecond (gramInt i j) (f i) (f j) i j (by
    obtain ⟨ta,tb⟩ := abs_le.mp test
    obtain ⟨sa,sb⟩ := abs_le.mp (step i j)
    by_cases c : i = j <;> simp only [c,if_true,if_false] at ta tb sa sb ⊢ <;>
      rw [abs_le] <;> constructor <;> linarith only [ta,tb,sa,sb])
  exact (abs_sub_le _ ((gramInt i j : ℝ)/10^52) _).trans
    ((add_le_add g h).trans (by norm_num))

end Kinetic.Uniform.Grid.Fast.VI
