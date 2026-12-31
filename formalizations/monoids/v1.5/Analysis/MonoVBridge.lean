import MonoVPrincipal
import MonoVConormal
import MonoVDetect
noncomputable section
namespace Integral
open FPH Function LinearMap Mono
universe u

/-- Two concrete identifications for a free right module. No homological
finiteness premise is built into this comparison. -/
def Comparison (B K U M X : Type u) [Ring B] [Ring K] [AddCommGroup U] [Module B U]
    [AddCommGroup M] [Module K M] [AddCommGroup X] [Module B X] :=
  ∃ (I : Type u) (_ : Nonempty I) (d : Induced.Frame B K I),
    Nonempty (Induced.Tensor d K ≃ₗ[B] U) ∧ Nonempty (Induced.Tensor d M ≃ₗ[B] X)

section
variable {B K U M X : Type u} [Ring B] [Ring K] [AddCommGroup U] [Module B U]
    [AddCommGroup M] [Module K M] [AddCommGroup X] [Module B X]

theorem comparison_forward (h : Comparison B K U M X) {n : ℕ} (a : FP B n U) (m : FP K n M) :
    FP B n X := by
  obtain ⟨I,_,d,⟨f⟩,⟨g⟩⟩ := h
  exact retract_fp g.symm.toLinearMap g.toLinearMap g.apply_symm_apply
    (Induced.preserves d (retract_fp f.toLinearMap f.symm.toLinearMap f.symm_apply_apply a) m)

theorem comparison_backward (h : Comparison B K U M X) {n : ℕ} (a : FP B n U) (m : FP B (n+1) X) :
    FP K (n+1) M := by
  obtain ⟨I,_,d,⟨f⟩,⟨g⟩⟩ := h
  exact Induced.detects d (retract_fp f.toLinearMap f.symm.toLinearMap f.symm_apply_apply a)
    (retract_fp g.toLinearMap g.symm.toLinearMap g.symm_apply_apply m)
end

variable {A : Type u} {x y r : List A} {a b : List (Delta r)}

def Sides (x y r : List A) {L : Type u} (p q : List L) :=
  ∃ e : R p q →ₐ[ℤ] ℤ, (∀ v, e (basisWord p q v) = emptyValue v) ∧
    Comparison (R x y) (R p q) (UL x y r) (DLeft e) (AL x y r) ∧
    Comparison (R x y)ᵐᵒᵖ (R p q)ᵐᵒᵖ (VR x y r) (DRight e) (AR x y r)

def Middle (x y r : List A) {L : Type u} (p q : List L) :=
    Comparison (E x y) (E p q) (UV x y r) (W p q) (Q x y r)

theorem simultaneous {L : Type u} {p q : List L} (h : Sides x y r p q) {n : ℕ}
    (m : CFin p q n) :
    FP (R x y) (n+1) (UL x y r) ∧ FP (R x y)ᵐᵒᵖ (n+1) (VR x y r) := by
  obtain ⟨e,_,l,r'⟩ := h
  have step {j : ℕ} (w : CFin p q j)
      (u : FP (R x y) j (UL x y r)) (v : FP (R x y)ᵐᵒᵖ j (VR x y r)) :
      FP (R x y) (j+1) (UL x y r) ∧ FP (R x y)ᵐᵒᵖ (j+1) (VR x y r) := by
    obtain ⟨d,f⟩ := conormal_augmented e w
    exact ⟨(range_succ _ _).mpr (comparison_forward l u d),
      (range_succ _ _).mpr (comparison_forward r' v f)⟩
  induction n with
  | zero => exact step m (range_cyclic _) (range_cyclic _)
  | succ n ih =>
    obtain ⟨u,v⟩ := ih (lower m)
    exact step m u v

def SidesObligation := ∀ {A : Type u}, Listed A → ∀ x y r : List A, ∀ a b : List (Delta r),
    Encodes x y r a b → first a b ≠ second a b → first a b ≠ [] → second a b ≠ [] →
    Sides x y r (first a b) (second a b)
def MiddleObligation := ∀ {A : Type u}, Listed A → ∀ x y r : List A, ∀ a b : List (Delta r),
    Encodes x y r a b → first a b ≠ second a b → Middle x y r (first a b) (second a b)

theorem outer_of_sides (h : SidesObligation.{u}) : PositiveOuter.{u} := by
  intro A hA x y r a b enc ne ha hb n m
  obtain ⟨u,v⟩ := simultaneous (h hA x y r a b enc ne ha hb) m
  exact outer_of_ideals enc ne u v

theorem quotient_of_comparisons (h : SidesObligation.{u}) (g : MiddleObligation.{u}) :
    PositiveQuotient.{u} := by
  intro A hA x y r a b enc ne n m
  apply comparison_forward (g hA x y r a b enc ne) _ m
  by_cases e : first a b = [] ∨ second a b = []
  · exact empty_ideals enc ne e
  · obtain ⟨u,v⟩ := simultaneous (h hA x y r a b enc ne
      (fun z => e (.inl z)) (fun z => e (.inr z))) m
    exact lower (idealsFP u v)

theorem transfer_of_comparisons (h : SidesObligation.{u}) (g : MiddleObligation.{u}) :
    FiniteTransfer.{u} ∧ Mono.TransferObligation.{u} := by
  have H : FiniteTransfer.{u} := finite_transfer_of (outer_of_sides h) (quotient_of_comparisons h g)
  exact ⟨H,transfer_of (infinite_transfer_of H)⟩

theorem reduction_structural (h : SidesObligation.{u}) (g : MiddleObligation.{u})
    (s : SpecialRest.{u}) (i : IncompressibleRest.{u}) : Mono.Goal.{u} ∧ Main.{u} :=
  reduction_four (outer_of_sides h) (quotient_of_comparisons h g) s i
end Integral
