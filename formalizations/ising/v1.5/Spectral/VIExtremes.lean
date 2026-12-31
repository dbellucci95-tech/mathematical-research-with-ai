import VIBoth
import VITopRay
import VITopWitness
import VITopBound
import VICeiling
noncomputable section
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample SCV.Stat.Calibration AuxBound Finset

/-- The upper end of the singular spectrum for the same real endpoint matrix. -/
theorem maximum_bin (b k : ℝ) (nk : k ≠ 0) (p : params true b k) :
    ∃ v : Fin 64 → ℝ, (∑ i, v i^2) = 1 ∧
      (∀ u : Fin 64 → ℝ, (∑ i, u i^2) = 1 → output (fullA b k nk) u ≤ output (fullA b k nk) v) ∧
      |1000000 * (Real.sqrt 79 * output (fullA b k nk) v) - 17794923| < 1/2 := by
  have hh := close_first b k nk p
  obtain ⟨v,hv,m,lo⟩ := AuxBound.top_witness _ fac topRay hh top_int
  have cap : ∀ i j : Idx, |(∑ k, fac i k * fac j k) + (∑ k, topfac i k * topfac j k) -
      (if i=j then 31665897*10^47 else 0)| ≤ 10^38 := by
    intro i j
    rw [←squareSum_eq]
    exact ceiling_bound i j
  have hi := AuxBound.top_bound _ fac topfac hh cap v hv
  exact ⟨v,hv,m,abs_lt.mpr ⟨by linarith only [lo],by linarith only [hi]⟩⟩
end Kinetic.Uniform.Grid.Fast.VI
