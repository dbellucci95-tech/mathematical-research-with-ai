import MonoidRelease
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
