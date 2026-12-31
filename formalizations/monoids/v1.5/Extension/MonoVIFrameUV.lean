import MonoVIFrameIdeals
noncomputable section
namespace Integral.Chart
open Mono Function Finsupp MulOpposite TensorProduct
universe u

variable {A L : Type u} {r : List A} (f : L → Delta r) (p q : List L)
section
variable {K : Type u} [Ring K]
theorem split_image (a : K) (s : K →ₗ[ℤ] K) (h : ∀ t, s (t*a) * a = t*a) :
    ∃ t : K →ₗ[ℤ] image a, ∀ z : image a, t z.val = z := by
  refine ⟨((multR a).rangeRestrict.restrictScalars ℤ).comp s,?_⟩
  rintro ⟨_,u,rfl⟩
  exact Subtype.ext (h u)

variable (x y r : List A)
local notation "e" => (tensorIso x y)
def uvIncl : UV x y r →ₗ[E x y] E x y :=
  (Exterior.regular e).toLinearMap.comp (Exterior.act e (UL x y r).subtype (VR x y r).subtype)

theorem uvIncl_injective : Injective (uvIncl x y r) := by
  have H : ∃ t : R x y →ₗ[ℤ] UL x y r, ∀ z : UL x y r, t z.val = z := by
    let f : Presented x y → Presented x y := (· * word x y r)
    apply split_image _ (zselect x y f)
    intro t
    induction t using MonoidAlgebra.induction_on with
    | hadd _ _ i j => rw [add_mul,map_add,add_mul,i,j]
    | hsmul _ _ i => rw [smul_mul_assoc,map_smul,smul_mul_assoc,i]
    | hM a =>
      unfold basisWord
      rw [← map_mul,zselect_on,← map_mul]
      exact congrArg (MonoidAlgebra.of ℤ _) (invFun_eq ⟨a,rfl⟩ : f (invFun f (f a)) = f a)
  have J : ∃ t : (R x y)ᵐᵒᵖ →ₗ[ℤ] VR x y r, ∀ z : VR x y r, t z.val = z := by
    let f : Presented x y → Presented x y := (word x y r * ·)
    let w := opLinearEquiv ℤ (M:=R x y)
    apply split_image _ (w.toLinearMap.comp ((zselect x y f).comp w.symm.toLinearMap))
    intro t
    obtain ⟨t,rfl⟩ := op_surjective t
    change op (zselect x y f (basisWord x y r * t)) * _ = _
    rw [← op_mul,← op_mul]
    apply congrArg op
    induction t using MonoidAlgebra.induction_on with
    | hadd _ _ i j => rw [mul_add,map_add,mul_add,i,j]
    | hsmul _ _ i => rw [mul_smul_comm,map_smul,mul_smul_comm,i]
    | hM a =>
      unfold basisWord
      rw [← map_mul,zselect_on,← map_mul]
      exact congrArg (MonoidAlgebra.of ℤ _) (invFun_eq ⟨a,rfl⟩ : f (invFun f (f a)) = f a)
  obtain ⟨l,hl⟩ := H
  obtain ⟨k,hk⟩ := J
  apply (Exterior.regular e).injective.comp
  apply LeftInverse.injective (g:=Exterior.zact e l k)
  intro z
  induction z using Exterior.induction e with
  | hz => rw [map_zero,map_zero]
  | ha _ _ i j => rw [map_add,map_add,i,j]
  | ht a b =>
    rw [Exterior.act_pure,Exterior.zact_pure,Submodule.subtype_apply,Submodule.subtype_apply,hl,hk]

theorem uvRange : LinearMap.range (uvIncl x y r) = image (outer x y r r) := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    induction z using Exterior.induction e with
    | hz => rw [map_zero]; exact Submodule.zero_mem _
    | ha _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
    | ht a b =>
      obtain ⟨u,hu⟩ := a.property
      obtain ⟨v,hv⟩ := b.property
      refine ⟨e (u ⊗ₜ[ℤ] v),?_⟩
      change e _ * outer x y r r = e (a.val ⊗ₜ[ℤ] b.val)
      rw [← tensor_on_words,← map_mul,Algebra.TensorProduct.tmul_mul_tmul,← hu,← hv]
      rfl
  · rintro _ ⟨z,rfl⟩
    let a : UL x y r := ⟨_,1,show 1 * basisWord x y r = _ from one_mul _⟩
    let b : VR x y r := ⟨_,1,show 1 * op (basisWord x y r) = _ from one_mul _⟩
    refine ⟨z • Exterior.pure e a b,?_⟩
    rw [map_smul]
    exact congrArg (z * ·) (tensor_on_words x y r r)

def uvIso : UV x y r ≃ₗ[E x y] image (outer x y r r) :=
  (LinearEquiv.ofInjective _ (uvIncl_injective x y r)).trans (LinearEquiv.ofEq _ _ (uvRange x y r))
end
end Integral.Chart
