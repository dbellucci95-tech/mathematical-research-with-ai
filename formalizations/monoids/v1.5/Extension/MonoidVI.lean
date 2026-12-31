import MonoVIGeometry
import MonoVIBaseKlein
import MonoidRelease
import JoinVI
import MonoVIBaseOrdered
import MonoVIFrameAction
import MonoVIFrameFamilyStops
import MonoVIFrameDouble

namespace Integral
universe u

theorem ordered_suffices (h : OrderedRoots.{u}) : Mono.Goal.{u} ∧ Main.{u} :=
  combined_ordered Chart.sides Chart.middle h
end Integral

namespace Integral
open Mono
universe u

def HasSeparatingAction {A : Type u} (w : List A) : Prop :=
  ∃ (H : Type u) (_ : LinearOrder H) (_ : H) (a : A) (F : H → List A → H),
    Power.Selective w a F

def SeparationRemainder := ∀ {A : Type u}, Listed A → ∀ w : List A,
    Power.Primitive w → ¬Power.Families w → HasSeparatingAction w

theorem selective_suffices (h : SeparationRemainder.{u}) : Mono.Goal.{u} ∧ Main.{u} := by
  apply primitive_suffices
  intro A ha x y _ _ _ w k p s f
  obtain ⟨H,_,o,a,F,d⟩ := h ha w p f
  exact d.kernel s o
end Integral
