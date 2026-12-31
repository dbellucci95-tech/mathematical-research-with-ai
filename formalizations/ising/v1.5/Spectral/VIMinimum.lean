import VICloser
import VIBin
noncomputable section
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample SCV.Stat.Calibration AuxBound Finset
set_option maxHeartbeats 1500000

theorem attained_minimum (b k : ℝ) (nk : k ≠ 0) (p : params true b k) :
    ∃ v : Fin 64 → ℝ, (∑ i, v i^2) = 1 ∧
      (∀ u : Fin 64 → ℝ, (∑ i, u i^2) = 1 → output (fullA b k nk) v ≤ output (fullA b k nk) u) ∧
      |1000000 * output (fullA b k nk) v - 2040| < 1/2 ∧
      Real.sqrt 79 * output (fullA b k nk) v < 181295/10000000 :=
  AuxBound.bin _ fac ray (close_first b k nk p) ray_int

theorem raw_lower (s : ℝ) (lo : 20397/10000000 ≤ s) :
    181285/10000000 < Real.sqrt 79 * s := by
  have l : (888819/100000:ℝ) < Real.sqrt 79 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have := mul_le_mul l.le lo (by norm_num) (Real.sqrt_nonneg _)
  linarith

end Kinetic.Uniform.Grid.Fast.VI
