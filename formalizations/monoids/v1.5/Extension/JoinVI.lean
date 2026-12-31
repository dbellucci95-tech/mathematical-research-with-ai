import MonoVIFrameTransfer
import MonoVIBaseWitness
namespace Integral
open Mono FPH
universe u

theorem last_base (p : SpecialBord.{u}) : Mono.Goal.{u} ∧ Main.{u} :=
  combined_three Chart.sides Chart.middle p

theorem residual (p : SpecialRemainder.{u}) : Mono.Goal.{u} ∧ Main.{u} :=
  combined_narrow Chart.sides Chart.middle p

theorem primitive_suffices (p : PrimitiveKernel.{u}) : Mono.Goal.{u} ∧ Main.{u} :=
  residual (primitive_reduction p)

theorem outer_transfer {A : Type u} {x y r : List A} {a b : List (Delta r)}
   (hA : Listed A) (enc : Encodes x y r a b) (ne : first a b ≠ second a b)
   {n : ℕ} (fp : BFin (first a b) (second a b) (n+2)) :
    FP (R x y) (n+1) (UL x y r) ∧ FP (R x y)ᵐᵒᵖ (n+1) (VR x y r) :=
  Chart.bounds hA enc ne ((finite_shift _ _ (used_listed a b) n).mp fp)
end Integral
