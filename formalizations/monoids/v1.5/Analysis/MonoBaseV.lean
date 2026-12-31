import MonoOriented
import MonoTransfer
noncomputable section
namespace Integral
open Mono Mono.NoOverlap
universe u

theorem unbordered_ordinary {A : Type u} (hA : Listed A) {x y : List A} (ne : x ≠ y)
    (h : Applicable x y) : Ordinary x y :=
  (semantic _ _).mp (direct hA ne h)

theorem unbordered_conormal {A : Type u} (hA : Listed A) {x y : List A} (ne : x ≠ y)
    (h : Applicable x y) (n : ℕ) : CFin x y n :=
  (infinite_shift x y hA).mp (unbordered_ordinary hA ne h) n

def SpecialBord := ∀ {A : Type u}, Listed A → ∀ x y : List A, Unresolved x y →
  ¬Applicable x y → x = [] ∨ y = [] → ∀ n : ℕ, CFin x y (n+1)
def IncBord := ∀ {A : Type u}, Listed A → ∀ x y : List A, Unresolved x y →
  ¬Applicable x y → x ≠ [] → y ≠ [] → (¬ ∃ r, Common r x y) → ∀ n : ℕ, CFin x y (n+1)

theorem special_reduction (p : SpecialBord.{u}) : SpecialRest.{u} := by
  intro A h x y m e n
  by_cases a : Applicable x y
  · exact unbordered_conormal h m.1.1 a _
  exact p h x y m a e n

theorem inc_reduction (p : IncBord.{u}) : IncompressibleRest.{u} := by
  intro A h x y m i j k n
  by_cases a : Applicable x y
  · exact unbordered_conormal h m.1.1 a _
  exact p h x y m a i j k n

theorem reduced (o : PositiveOuter.{u}) (q : PositiveQuotient.{u}) (p : SpecialBord.{u})
    (c : IncBord.{u}) : Mono.Goal.{u} ∧ Main.{u} :=
  reduction_four o q (special_reduction p) (inc_reduction c)
end Integral
