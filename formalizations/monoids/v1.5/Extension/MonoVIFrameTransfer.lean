import MonoVIFrameMiddle
import MonoVIFrameSides
import MonoVCombined

/-! No base-case result is used for the transfer or its converse. -/
namespace Integral.Chart
open Mono FPH
universe u

theorem positive_outer : PositiveOuter.{u} := outer_of_sides sides
theorem positive_quotient : PositiveQuotient.{u} := quotient_of_comparisons sides middle

theorem transfer : FiniteTransfer.{u} ∧ Mono.TransferObligation.{u} :=
  transfer_of_comparisons sides middle

theorem bases_suffice (p : SpecialBord.{u}) (c : IncBord.{u}) : Mono.Goal.{u} ∧ Main.{u} :=
  combined sides middle p c

variable {A : Type u} {x y r : List A} {a b : List (Delta r)}
   (hA : Listed A) (enc : Encodes x y r a b) (ne : first a b ≠ second a b)

include hA enc ne

theorem comparisons : LocalComparisons x y r a b :=
  ⟨middle hA x y r a b enc ne,sides hA x y r a b enc ne⟩

theorem bounds {n : ℕ} (fp : CFin (first a b) (second a b) n) :
    FP (R x y) (n+1) (UL x y r) ∧ FP (R x y)ᵐᵒᵖ (n+1) (VR x y r) :=
  local_bounds enc ne (comparisons hA enc ne) fp

theorem conormal (n : ℕ) : CFin x y n ↔ CFin (first a b) (second a b) n :=
  conormal_iff enc ne (comparisons hA enc ne) n

theorem finite (n : ℕ) : BFin x y n ↔ BFin (first a b) (second a b) n :=
  compression_iff hA enc ne (comparisons hA enc ne) n

theorem ordinary : Ordinary x y ↔ Ordinary (first a b) (second a b) :=
  compression_infinity hA enc ne (comparisons hA enc ne)

theorem compatible : Resolution (E x y) (R x y) ↔
      Resolution (E (first a b) (second a b)) (R (first a b) (second a b)) :=
  compatible_compression hA enc ne (comparisons hA enc ne)
end Integral.Chart
