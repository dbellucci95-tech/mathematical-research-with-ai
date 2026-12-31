import VIExtremes
open Kinetic.Uniform.Grid Kinetic.Uniform.Grid.Fast.VI
open Kinetic.Layer.TV SCV.Stat.Calibration AuxBound
#check @fullA_endpoint
#check @rows553_eq
#check @fullA_close
#check @via_factor
#check @integer_gram
#check @revised_floor
#check @revised_strong
#check @half_margin
#check @calibrated_rank
#check @calibrated_floor
#check @revised_gen
#check @endpoint_eq
#print axioms Kinetic.Uniform.Grid.Fast.VI.revised_floor
#print axioms Kinetic.Uniform.Grid.Fast.VI.revised_strong
#print axioms Kinetic.Uniform.Grid.Fast.VI.half_margin
#print axioms Kinetic.Uniform.Grid.Fast.VI.calibrated_rank
#print axioms Kinetic.Uniform.Grid.Fast.VI.calibrated_floor
example (b k : ℝ) (nk : k ≠ 0) (p : params true b k) :
    ∀ v : Fin 64 → ℝ, (∑ i, v i^2) = 1 → 20395/10000000 ≤ output (fullA b k nk) v :=
  revised_floor b k nk p
example (b k : ℝ) (nk : k ≠ 0) (par : params true b k)
    (H : Letter → MatR 6) (h : ∀ a, Gen (H a)) (δ : ℝ)
    (p : 0 ≤ δ) (small : δ ≤ 424/1000000)
    (diff : ∀ a x, ∑ y, |revisedG b k nk a x y - H a x y| ≤ δ) :
    Module.finrank ℝ (LinearMap.range (endpointMatrix H).mulVecLin) = 64 :=
  calibrated_rank b k nk par H h δ p small diff

#check @ray_int
#check @witness_upper
#check @sharper_bound
#check @attained_minimum
#check @revised_tighter
#check @both_bins
#print axioms Kinetic.Uniform.Grid.Fast.VI.revised_tighter
#print axioms Kinetic.Uniform.Grid.Fast.VI.both_bins
example (b k : ℝ) (nk : k ≠ 0) (p : params true b k) :
    ∃ v : Fin 64 → ℝ, (∑ i, v i^2) = 1 ∧
      (∀ u : Fin 64 → ℝ, (∑ i, u i^2) = 1 → output (fullA b k nk) v ≤ output (fullA b k nk) u) ∧
      20397/10000000 ≤ output (fullA b k nk) v ∧
      output (fullA b k nk) v < 203972/100000000 ∧
      |1000000 * output (fullA b k nk) v - 2040| < 1/2 ∧
      |1000000 * (Real.sqrt 79 * output (fullA b k nk) v) - 18129| < 1/2 :=
  both_bins b k nk p

#check @top_int
#check @ceiling_bound
#check @maximum_bin
#print axioms Kinetic.Uniform.Grid.Fast.VI.maximum_bin
example (b k : ℝ) (nk : k ≠ 0) (p : params true b k) :
    ∃ v : Fin 64 → ℝ, (∑ i, v i^2) = 1 ∧
      (∀ u : Fin 64 → ℝ, (∑ i, u i^2) = 1 → output (fullA b k nk) u ≤ output (fullA b k nk) v) ∧
      |1000000 * (Real.sqrt 79 * output (fullA b k nk) v) - 17794923| < 1/2 :=
  maximum_bin b k nk p
