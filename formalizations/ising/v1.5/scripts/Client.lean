import IsingRelease
open Ising Kinetic
example : Kinetic.RecoverSample := Kinetic.single_target
example : Kinetic.Layer.Target true := Kinetic.Layer.constant
example : Kinetic.Layer.Target false := Kinetic.Layer.nonconstant
example : Kinetic.LocalRecovery := Kinetic.local_recovery
example : Kinetic.MainEquality := Kinetic.main_equality
example : Kinetic.Layer.Operational := Kinetic.Layer.main_operational
example : Kinetic.Layer.Horizons := Kinetic.Layer.main_horizons
example : Kinetic.Pulses := Kinetic.pulse_descent
example {n : ℕ} [NeZero n] (hn : 6 ≤ n) (r : Rates) (ε τ : ℝ)
    (lo : -1 < ε) (ne : ε ≠ 0) (pos : 0 < τ) (L : List (X n)) (l : StateList L) (B : Mat n ℝ) :
    MagnetizationAlgebra realOps laws.toCoordinates L sensor
      (NormedSpace.exp ℝ (τ • Matrix.of (Q r (fun _ => 1))) : Matrix (X n) (X n) ℝ)
      (NormedSpace.exp ℝ (τ • Matrix.of (Q r (fun j => if j = 0 then 1+ε else 1))) : Matrix (X n) (X n) ℝ) B
    ↔ product realOps L (permutation realOps) B = product realOps L B (permutation realOps) :=
  reflection_commutant hn r ε τ lo ne pos L l B
example {n : ℕ} (h : 6 ≤ n) :
    Module.finrank ℝ (evenSpace n) = (2^n + 2^(n/2+1))/2 := even_dimension h
example {r : ℕ} {C V : Sample.Rows} (b : Sample.valid r C V = true) (M : Sample.MatR r)
    (h : ∀ i j, |(Sample.D:ℝ) * M i j - Sample.entry V i.val j.val| ≤ 20000) :
    IsUnit M := Sample.robust_of_valid b M h

#print Kinetic.MainEquality
#print Kinetic.LocalRecovery
#print Kinetic.Layer.Operational
#print Kinetic.Layer.Horizons
#print Sample.Robust
#check @Kinetic.single_target
#print axioms Kinetic.single_target
#check @Kinetic.Layer.constant_case
#print axioms Kinetic.Layer.constant_case
#check @Kinetic.Layer.nonconstant_case
#print axioms Kinetic.Layer.nonconstant_case
#check @Kinetic.local_recovery
#print axioms Kinetic.local_recovery
#check @Kinetic.main_equality
#print axioms Kinetic.main_equality
#check @Kinetic.reflection_commutant
#print axioms Kinetic.reflection_commutant
#check @Kinetic.history_span
#print axioms Kinetic.history_span
#check @Kinetic.identification
#print axioms Kinetic.identification
#check @Kinetic.strong_quotient
#print axioms Kinetic.strong_quotient
#check @Kinetic.pulse_descent
#print axioms Kinetic.pulse_descent
#check @Kinetic.controlled_equilibrium
#print axioms Kinetic.controlled_equilibrium
#check @Kinetic.Layer.main_blocks
#print axioms Kinetic.Layer.main_blocks
#check @Kinetic.Layer.insertion
#print axioms Kinetic.Layer.insertion
#check @Kinetic.Layer.main_operational
#print axioms Kinetic.Layer.main_operational
#check @Kinetic.Layer.main_horizons
#print axioms Kinetic.Layer.main_horizons
#check @Kinetic.Layer.Zero.classification
#print axioms Kinetic.Layer.Zero.classification
#check @Sample.residual_unit
#print axioms Sample.residual_unit
#check @Sample.robust0
#print axioms Sample.robust0
#check @Sample.robust27
#print axioms Sample.robust27
#print Kinetic.Uniform.Grid.Fast.checked
#print Kinetic.Rates
#print Kinetic.Q
#print Kinetic.sample
#check @Kinetic.Layer.algebra_identity
#print axioms Kinetic.Layer.algebra_identity
#check @Kinetic.Coarse.magnet_sample
#print axioms Kinetic.Coarse.magnet_sample
#check @Kinetic.Coarse.joint_sample
#print axioms Kinetic.Coarse.joint_sample
#check @Kinetic.sample_positive
#print axioms Kinetic.sample_positive
#check @Kinetic.mirror_endpoint
#print axioms Kinetic.mirror_endpoint
#check @Kinetic.barrier_nonconstant
#print axioms Kinetic.barrier_nonconstant
#check @SCV.Design.positive_outcome
#print axioms SCV.Design.positive_outcome
#check @SCV.Design.fisher_entry
#print axioms SCV.Design.fisher_entry
#check @SCV.Stat.four_cells
#print axioms SCV.Stat.four_cells
#check @SCV.Stat.adaptive_test
#print axioms SCV.Stat.adaptive_test
#check @SCV.Stat.planned_test
#print axioms SCV.Stat.planned_test
#check @SCV.Stat.repeated_test
#print axioms SCV.Stat.repeated_test
#check @SCV.Stat.hard_pair
#print axioms SCV.Stat.hard_pair
#check @SCV.Structured.minimax
#print axioms SCV.Structured.minimax
#check @SCV.Structured.same_data
#print axioms SCV.Structured.same_data
#check @Kinetic.Uniform.Grid.Fast.rank_checked
#print axioms Kinetic.Uniform.Grid.Fast.rank_checked
#check @Kinetic.Uniform.Grid.upper
#print axioms Kinetic.Uniform.Grid.upper
#check @Kinetic.Uniform.Grid.lower
#print axioms Kinetic.Uniform.Grid.lower
#check @Kinetic.Layer.TV.generator_stability
#print axioms Kinetic.Layer.TV.generator_stability
#check @SCV.Stat.Calibration.frobenius_bound
#print axioms SCV.Stat.Calibration.frobenius_bound
#check @SCV.Stat.Calibration.sufficient
#print axioms SCV.Stat.Calibration.sufficient
#check @SCV.Stat.Calibration.numerical_bound
#print axioms SCV.Stat.Calibration.numerical_bound
#check @SCV.Stat.Calibration.normalized_bound
#print axioms SCV.Stat.Calibration.normalized_bound
#check @SCV.Stat.Calibration.revised_margin
#print axioms SCV.Stat.Calibration.revised_margin
#check @SCV.Stat.Calibration.concave_min
#print axioms SCV.Stat.Calibration.concave_min
#check @SCV.Path.endpoint_matrix
#print axioms SCV.Path.endpoint_matrix
#check @SCV.Path.history
#print axioms SCV.Path.history
#check @SCV.Path.confusion
#print axioms SCV.Path.confusion
#check @SCV.Stat.Calibration.Shots.rare_se
#print axioms SCV.Stat.Calibration.Shots.rare_se
#check @SCV.Stat.Calibration.Shots.of_independent
#print axioms SCV.Stat.Calibration.Shots.of_independent
#check @SCV.Path.endpoint_pair
#print axioms SCV.Path.endpoint_pair
#check @SCV.Stat.Calibration.endpoint_bound
#print axioms SCV.Stat.Calibration.endpoint_bound
#check @Kinetic.Uniform.Grid.exact_weights
#print axioms Kinetic.Uniform.Grid.exact_weights
#check @SCV.Stat.Calibration.rank_stability
#print axioms SCV.Stat.Calibration.rank_stability
