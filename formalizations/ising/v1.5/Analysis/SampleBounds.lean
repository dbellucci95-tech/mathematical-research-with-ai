import SamplePerturb
import SampleResidual
noncomputable section
namespace Sample
theorem robust_of_valid {r : ℕ} {C cols : Rows} (h : valid r C cols = true) : Robust r cols :=
  fun M e => residual_unit (leftM r C) (grid r cols) M e (valid_bound h)
theorem robust0 : Robust 1 columns0 := robust_of_valid minor0
theorem robust1 : Robust 4 columns1 := robust_of_valid minor1
theorem robust2 : Robust 9 columns2 := robust_of_valid minor2
theorem robust3 : Robust 12 columns3 := robust_of_valid minor3
theorem robust4 : Robust 9 columns4 := robust_of_valid minor4
theorem robust5 : Robust 4 columns5 := robust_of_valid minor5
theorem robust6 : Robust 1 columns6 := robust_of_valid minor6
theorem robust7 : Robust 1 columns7 := robust_of_valid minor7
theorem robust8 : Robust 6 columns8 := robust_of_valid minor8
theorem robust9 : Robust 15 columns9 := robust_of_valid minor9
theorem robust10 : Robust 20 columns10 := robust_of_valid minor10
theorem robust11 : Robust 15 columns11 := robust_of_valid minor11
theorem robust12 : Robust 6 columns12 := robust_of_valid minor12
theorem robust13 : Robust 1 columns13 := robust_of_valid minor13
theorem robust14 : Robust 1 columns14 := robust_of_valid minor14
theorem robust15 : Robust 4 columns15 := robust_of_valid minor15
theorem robust16 : Robust 9 columns16 := robust_of_valid minor16
theorem robust17 : Robust 12 columns17 := robust_of_valid minor17
theorem robust18 : Robust 9 columns18 := robust_of_valid minor18
theorem robust19 : Robust 4 columns19 := robust_of_valid minor19
theorem robust20 : Robust 1 columns20 := robust_of_valid minor20
theorem robust21 : Robust 1 columns21 := robust_of_valid minor21
theorem robust22 : Robust 6 columns22 := robust_of_valid minor22
theorem robust23 : Robust 15 columns23 := robust_of_valid minor23
theorem robust24 : Robust 20 columns24 := robust_of_valid minor24
theorem robust25 : Robust 15 columns25 := robust_of_valid minor25
theorem robust26 : Robust 6 columns26 := robust_of_valid minor26
theorem robust27 : Robust 1 columns27 := robust_of_valid minor27
end Sample
