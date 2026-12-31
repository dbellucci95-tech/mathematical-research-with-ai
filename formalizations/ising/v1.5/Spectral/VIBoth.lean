import VIMinimum
import VISharper

noncomputable section
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample SCV.Stat.Calibration AuxBound Finset

theorem revised_tighter (b k : ℝ) (nk : k ≠ 0) (p : params true b k) :
    ∀ v : Fin 64 → ℝ, (∑ i, v i^2) = 1 → 20397/10000000 ≤ output (fullA b k nk) v :=
  close_second sharper sharper_bound b k nk p

/-- Attainment, a narrow interval and both nearest-six-decimal assertions
for the revised full endpoint experiment. The initial counter is observed. -/
theorem both_bins (b k : ℝ) (nk : k ≠ 0) (p : params true b k) :
    ∃ v : Fin 64 → ℝ, (∑ i, v i^2) = 1 ∧
      (∀ u : Fin 64 → ℝ, (∑ i, u i^2) = 1 → output (fullA b k nk) v ≤ output (fullA b k nk) u) ∧
      20397/10000000 ≤ output (fullA b k nk) v ∧
      output (fullA b k nk) v < 203972/100000000 ∧
      |1000000 * output (fullA b k nk) v - 2040| < 1/2 ∧
      |1000000 * (Real.sqrt 79 * output (fullA b k nk) v) - 18129| < 1/2 := by
  obtain ⟨v,hv,m,r,h⟩ := attained_minimum b k nk p
  obtain ⟨z,hz,a⟩ := witness_upper b k nk p
  have l := revised_tighter b k nk p v hv
  have u := raw_lower _ l
  exact ⟨v,hv,m,l,(m z hz).trans_lt a,r,abs_lt.mpr ⟨by linarith only [u],by linarith only [h]⟩⟩
end Kinetic.Uniform.Grid.Fast.VI
