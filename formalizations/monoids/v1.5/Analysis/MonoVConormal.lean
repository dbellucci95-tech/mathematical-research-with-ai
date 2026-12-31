import MonoVAugRegular
import MonoAugment
noncomputable section
namespace Integral
open TensorProduct Function LinearMap MulOpposite Mono
universe u

variable {A : Type u} {x y : List A}
def killL (e : R x y →ₐ[ℤ] ℤ) : Aug.Setup (R x y) (R x y)ᵐᵒᵖ (E x y) :=
  ⟨(lft x y).toRingHom,(rgt x y).toRingHom,e.toRingHom,lr_commute x y⟩

def killR (e : R x y →ₐ[ℤ] ℤ) : Aug.Setup (R x y)ᵐᵒᵖ (R x y) (E x y) :=
  ⟨(rgt x y).toRingHom,(lft x y).toRingHom,
    (e.fromOpposite (fun _ _ => mul_comm _ _)).toRingHom,fun k h => (lr_commute x y h k).symm⟩

abbrev DLeft (e : R x y →ₐ[ℤ] ℤ) := Aug.Obj (killR e) (W x y)
abbrev DRight (e : R x y →ₐ[ℤ] ℤ) := Aug.Obj (killL e) (W x y)

theorem conormal_augmented (e : R x y →ₐ[ℤ] ℤ) {n : ℕ} (fp : CFin x y n) :
    FPH.FP (R x y) n (DLeft e) ∧ FPH.FP (R x y)ᵐᵒᵖ n (DRight e) := by
  constructor
  · let t := (Algebra.TensorProduct.comm ℤ (R x y)ᵐᵒᵖ (R x y)).trans (tensorIso x y)
    apply Aug.tensor_fp (killR e) t _ (over_E_right x y) (conormal_sides x y).2 fp
    intro k h
    change tensorTo x y (h ⊗ₜ[ℤ] k) = rgt x y k * lft x y h
    rw [tensorTo,Algebra.TensorProduct.lift_tmul,(lr_commute _ _ _ _).eq]
  · apply Aug.tensor_fp (killL e) (tensorIso x y) _ (over_E_left x y) (conormal_sides x y).1 fp
    intro k h
    exact Algebra.TensorProduct.lift_tmul (lft x y) (rgt x y) (lr_commute x y) k h

theorem positive_augmented (hx : x ≠ []) (hy : y ≠ []) :
    ∃ e : R x y →ₐ[ℤ] ℤ, (∀ v, e (basisWord x y v) = emptyValue v) ∧
      ∀ n : ℕ, CFin x y n → FPH.FP (R x y) n (DLeft e) ∧ FPH.FP (R x y)ᵐᵒᵖ n (DRight e) := by
  obtain ⟨e,he⟩ := compressed_aug hx hy
  exact ⟨e,he,fun _ => conormal_augmented e⟩
end Integral
