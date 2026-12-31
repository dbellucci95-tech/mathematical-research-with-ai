import MonoBaseV
import MonoVConverse
namespace Integral
universe u

/-- The two concrete tensor comparisons and the two restricted bases suffice. -/
theorem combined (s : SidesObligation.{u}) (m : MiddleObligation.{u}) (p : SpecialBord.{u})
    (c : IncBord.{u}) : Mono.Goal.{u} ∧ Main.{u} :=
  reduced (outer_of_sides s) (quotient_of_comparisons s m) p c
end Integral
