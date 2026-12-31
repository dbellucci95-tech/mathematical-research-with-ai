import MonoVIBaseIncompressible
import MonoVIBaseCount
import MonoVCombined
/-! Remove the incompressible input completely. -/
namespace Integral
open Mono
universe u

theorem incompressible_ordinary {A : Type u} (ha : Listed A) {x y : List A}
    (nx : x ≠ []) (ny : y ≠ []) (nc : ¬∃ r, Common r x y) : Ordinary x y :=
  ordinary_of_free (Signed.incompressible_resolution ha nx ny nc)

theorem incompressible_conormal {A : Type u} (ha : Listed A) {x y : List A}
    (nx : x ≠ []) (ny : y ≠ []) (nc : ¬∃ r, Common r x y)
    (n : ℕ) : CFin x y n :=
  (infinite_shift x y ha).mp (incompressible_ordinary ha nx ny nc) n

theorem incBord_closed : IncBord.{u} :=
  fun ha _ _ _ _ nx ny nc n => incompressible_conormal ha nx ny nc (n+1)

theorem incompressible_closed : IncompressibleRest.{u} :=
  fun ha _ _ _ nx ny nc n => incompressible_conormal ha nx ny nc (n+1)

theorem combined_three (s : SidesObligation.{u}) (m : MiddleObligation.{u})
    (p : SpecialBord.{u}) : Mono.Goal.{u} ∧ Main.{u} :=
  combined s m p incBord_closed
end Integral
