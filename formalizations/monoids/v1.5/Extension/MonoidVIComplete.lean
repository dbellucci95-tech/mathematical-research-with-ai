import Refine
import Split
import Cycle
import Extreme

/-! The general theorem for a single equation in the free monoid.
All proofs are universe-polymorphic. The lift uses the positive spelling
of the root. No theorem about ordered groups is used as input. -/

namespace Mono.Power.Lift
universe u
variable {A H : Type u} [LinearOrder H] {F : H → List A → H} {w : List A}

theorem split_pair (d : Action w F) (hp : Primitive w) (g : H)
    (h : ¬Set.InjOn (fun i : ℕ => F g (w.take i)) (Set.Iio w.length)) :
    ∃ i j : ℕ, i < w.length ∧ j < w.length ∧ F g (w.take i) = F g (w.take j) ∧
      chain F g (w.take i) - chain F g (w.take j) ∉ relations F w :=
  split_aux d g (different d hp g h) (proportional d hp.1 g)

theorem all_split (hp : Primitive w) : Splits w := by
  intro H _ F d g h
  exact split_pair d hp g h

theorem all_states (hp : Primitive w) : HasStates w w.length :=
  many_states (all_split hp) _ le_rfl

theorem separating (hp : Primitive w) : Integral.HasSeparatingAction w :=
  refinement_suffices hp (all_split hp)
end Mono.Power.Lift

namespace Integral
universe u
open Mono

theorem separation_closed : SeparationRemainder.{u} := by
  intro A _ w hp _
  exact Power.Lift.separating hp

theorem special_kernel {A : Type u} {w x y : List A} {k : ℕ}
    (hp : Power.Primitive w) (s : Power.Side w k x y) : Power.Kernel w k x y := by
  obtain ⟨H,_,o,a,F,d⟩ := Power.Lift.separating hp
  exact d.kernel s o

theorem special_closed : SpecialBord.{u} := by
  apply special_narrow
  apply primitive_reduction
  intro A _ x y _ _ _ w k hp s _
  exact special_kernel hp s

theorem one_relator : Mono.Goal.{u} ∧ Main.{u} :=
  selective_suffices separation_closed

theorem biFP_infinity : Main.{u} := one_relator.2

theorem compatible_free : Mono.Goal.{u} := one_relator.1

theorem all_degrees {A : Type u} (ha : Mono.Listed A) (x y : List A) :
    ∀ n : ℕ, FPH.FP (Integral.E x y) n (Integral.R x y) :=
  biFP_infinity ha x y
end Integral
