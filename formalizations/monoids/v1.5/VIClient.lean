import MonoidVIDirect
universe u
open Integral
example {A : Type u} (x y : List A) : Mono.FreeInfinity x y ↔
    ∀ n : ℕ, FPH.FP (Integral.E x y) n (Integral.R x y) := Integral.semantic x y
example {A : Type u} (x y : List A) (ha : Mono.Listed A) (s : ℕ) :
    FPH.FP (Integral.E x y) (s+2) (Integral.R x y) ↔
    FPH.FP (Integral.E x y) s (Integral.W x y) := Integral.finite_shift x y ha s
example {A : Type u} {r x y : List A} (u : Mono.Unbordered r) (c : Mono.Common r x y) :
    Function.Injective (Integral.alpha x y r) ∧ Function.Surjective (Integral.beta x y r) ∧
    ∀ z, Integral.beta x y r z = 0 ↔ ∃ w, Integral.alpha x y r w = z :=
  ⟨(comparison_exact u c).inj,(comparison_exact u c).onto,(comparison_exact u c).im⟩
example : PositiveOuter.{u} → PositiveQuotient.{u} → Mono.TransferObligation.{u} :=
  fun p q => transfer_of (infinite_transfer_of (finite_transfer_of p q))
example : PositiveOuter.{u} → PositiveQuotient.{u} → SpecialRest.{u} → IncompressibleRest.{u} →
    Mono.Goal.{u} ∧ Integral.Main.{u} := Integral.reduction_four

#print Mono.TransferObligation
#print Mono.BaseObligation
#print Mono.Goal
#print Integral.Main
#print PositiveOuter
#print PositiveQuotient
#print SpecialRest
#print IncompressibleRest
#check @Integral.semantic
#print axioms Integral.semantic
#check @Integral.main_equivalence
#print axioms Integral.main_equivalence
#check @Integral.tensorIso
#print axioms Integral.tensorIso
#check @Integral.comparison_exact
#print axioms Integral.comparison_exact
#check @Integral.finite_test
#print axioms Integral.finite_test
#check @Integral.finite_shift
#print axioms Integral.finite_shift
#check @Integral.empty_iff
#print axioms Integral.empty_iff
#check @Integral.graph_cyclic
#print axioms Integral.graph_cyclic
#check @Integral.one_generator
#print axioms Integral.one_generator
#check @Integral.balancing
#print axioms Integral.balancing
#check @Integral.reduction_four
#print axioms Integral.reduction_four
#check @Integral.Check.ababa_ordinary
#print axioms Integral.Check.ababa_ordinary
#check @Integral.Check.rank_control
#print axioms Integral.Check.rank_control
#print Integral.Comparison
#print Integral.Sides
#print Integral.Middle
#print Integral.SidesObligation
#print Integral.MiddleObligation
#print Integral.SpecialBord
#print Integral.IncBord
#check @Integral.unbordered_ordinary
#print axioms Integral.unbordered_ordinary
#check @Integral.unbordered_conormal
#print axioms Integral.unbordered_conormal
#check @Mono.NoOverlap.direct
#print axioms Mono.NoOverlap.direct
#check @Integral.combined
#print axioms Integral.combined
#check @Integral.conormal_iff
#print axioms Integral.conormal_iff
#check @Integral.compression_iff
#print axioms Integral.compression_iff
#check @Integral.compatible_compression
#print axioms Integral.compatible_compression
#check @Integral.comparison_exterior
#print axioms Integral.comparison_exterior
#check @Integral.simultaneous
#print axioms Integral.simultaneous
#check @Integral.outer_of_sides
#print axioms Integral.outer_of_sides
#check @Integral.quotient_of_comparisons
#print axioms Integral.quotient_of_comparisons
#check @Integral.positive_augmented
#print axioms Integral.positive_augmented
#check @Exterior.product_fp
#print axioms Exterior.product_fp
example : MiddleObligation.{u} := Chart.middle
example : SidesObligation.{u} := Chart.sides
example : FiniteTransfer.{u} ∧ Mono.TransferObligation.{u} := Chart.transfer
#print axioms Integral.Chart.middle
#print axioms Integral.Chart.sides
#print axioms Integral.Chart.transfer
#print axioms Integral.Chart.compatible
#print axioms Integral.Chart.finite
#print axioms Integral.Chart.ordinary
#print axioms Integral.Chart.bases_suffice
#print axioms Integral.Family.finite_coordinates
#print axioms Integral.Family.back
#print axioms Integral.Family.Overlap.ababa
#print axioms Integral.Chart.left_action
#print axioms Integral.Chart.right_action
#print axioms Integral.Short.border
#print axioms Integral.Short.layers
#print axioms Integral.Short.layer_unique
#print axioms Integral.Short.missing
#print axioms Integral.Short.Double.normal
#print axioms Integral.Short.Double.nonzero
#print axioms Integral.Short.Double.square
example : IncBord.{u} := incBord_closed
example : SpecialBord.{u} → Mono.Goal.{u} ∧ Main.{u} := last_base
example : OrderedRoots.{u} → Mono.Goal.{u} ∧ Main.{u} := ordered_suffices
#check @Integral.Chart.middle
#check @Integral.Chart.sides
#check @Integral.Chart.finite
#check @Integral.Chart.compatible
#check @Integral.Chart.ordinary
#check @Integral.outer_transfer
#check @Integral.incompressible_ordinary
#check @Integral.new_special_ordinary
#check @Integral.new_special_conormal
#check @Integral.primitive_suffices
#check @Integral.residual
#check @Integral.last_base
#check @Integral.ordered_suffices
#check @Integral.BaseTests.remaining_live
#check @Integral.BaseTests.ababa_live
#check @Integral.BaseTests.aa_live
#check @Mono.Power.Projection.kernel
#check @Mono.Signed.braid
#check @Mono.NoOverlap.test_shorter
#check @Integral.Family.Overlap.ababa
#print Integral.OrderedRoots
#print Mono.Power.Kernel
#print Integral.SpecialRemainder
#print axioms Integral.ordered_suffices
#print axioms Integral.primitive_suffices
#print axioms Integral.outer_transfer
#print axioms Integral.incBord_closed
#check @Integral.Geometry.presentation_cycles
#check @Integral.Geometry.finite_attachment
#check @Mono.Power.Klein.powers
#check @Integral.BaseTests.ababbaba_live
#check @Integral.selective_suffices
#print Integral.SeparationRemainder
#print Integral.HasSeparatingAction
#print axioms Integral.selective_suffices
#print axioms Integral.BaseTests.ababbaba_live
#print axioms Integral.Geometry.finite_attachment
#check @Integral.Geometry.attachment_step
#check @Integral.Geometry.free_extension
#check @Integral.Geometry.no_discrete_inverse
#print axioms Integral.Geometry.no_discrete_inverse


example : Mono.Goal.{u} ∧ Integral.Main.{u} := Integral.one_relator
example {A : Type u} (ha : Mono.Listed A) (x y : List A) :
    ∀ n : ℕ, FPH.FP (Integral.E x y) n (Integral.R x y) := Integral.biFP_infinity ha x y
example {A : Type u} (ha : Mono.Listed A) (x y : List A) :
    FPH.Resolution (Integral.E x y) (Integral.R x y) :=
  FPH.all_iff_resolution.mp (Integral.all_degrees ha x y)
example {A : Type u} (ha : Mono.Listed A) (x y : List A) :
    Mono.FreeInfinity x y := Integral.compatible_free ha x y
example {A : Type u} (ha : Mono.Listed A) (x y : List A) :
    Mono.FreeInfinity x y ∧ Integral.Ordinary x y :=
  ⟨Integral.compatible_free ha x y, (Integral.last_base Integral.special_closed).2 ha x y⟩
example : Mono.FreeInfinity ([] : List Empty) [] := Integral.compatible_free ⟨[],by intro a;cases a⟩ [] []
example (w : List Bool) :
    Mono.FreeInfinity w [] ∧ Mono.FreeInfinity [] w ∧ Mono.FreeInfinity w w := by
  have h : Mono.Listed Bool := ⟨[false,true], by intro b;cases b <;> simp⟩
  exact ⟨Integral.compatible_free h w [],Integral.compatible_free h [] w,Integral.compatible_free h w w⟩
#print Mono.Power.Lift.Action
#print Mono.Power.Lift.HasStates
#check @Mono.Power.Lift.different
#check @Mono.Power.Lift.proportional
#check @Mono.Power.Lift.split_pair
#check @Mono.Power.Lift.all_states
#check @Mono.Power.Lift.separating
#check @Integral.special_kernel
#check @Integral.separation_closed
#check @Integral.special_closed
#check @Integral.one_relator
#check @Integral.all_degrees
#check @Integral.compatible_free
#check @Integral.biFP_infinity
#print axioms Mono.Power.Lift.all_states
#print axioms Integral.special_kernel
#print axioms Integral.one_relator
#print axioms Integral.all_degrees
#print axioms Integral.compatible_free
#print axioms Integral.biFP_infinity
example : Mono.Goal.{u} ∧ Main.{u} := Integral.combined Chart.sides Chart.middle special_closed incBord_closed
#check @Integral.direct
#check @Integral.resolution
#print axioms Integral.direct
#print axioms Integral.resolution
