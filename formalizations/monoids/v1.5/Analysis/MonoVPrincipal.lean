import MonoVOuter
noncomputable section
namespace Integral
open TensorProduct Function LinearMap MulOpposite Mono
universe u

variable {K : Type u} [Ring K]

theorem zrange [Module.Projective ℤ K] {a : K}
    (h : ∃ t : K →ₗ[ℤ] ker (multR a), ∀ z : ker (multR a), t z.val = z) :
    Module.Projective ℤ (LinearMap.range (multR a)) := by
  obtain ⟨t,ht⟩ := h
  let f := (multR a).rangeRestrict.restrictScalars ℤ
  let v : K →ₗ[ℤ] K := LinearMap.id - ((ker (multR a)).subtype.restrictScalars ℤ).comp t
  have zero (x : K) (hx : f x = 0) : v x = 0 := by
    let y : ker (multR a) := ⟨x,congrArg Subtype.val hx⟩
    change x - (t y.val).val = 0
    rw [ht]
    exact sub_self _
  have eq (x y : K) (e : f x = f y) : v x = v y := by
    have H := zero (x-y) (by rw [map_sub,e,sub_self])
    rwa [map_sub,sub_eq_zero] at H
  have onto : Surjective f := by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩
  choose s hs using onto
  let j : LinearMap.range (multR a) →ₗ[ℤ] K := {
    toFun := fun z => v (s z)
    map_add' := by intro x y; rw [← map_add]; apply eq; rw [hs,map_add,hs,hs]
    map_smul' := by intro n x; rw [RingHom.id_apply,← map_smul]; apply eq; rw [hs,map_smul,hs]
  }
  apply Module.Projective.of_split j f
  apply LinearMap.ext
  intro z
  change f (s z - (t (s z)).val) = z
  rw [map_sub,hs,show f (t (s z)).val = 0 from Subtype.ext (mem_ker.mp (t (s z)).property),sub_zero]

variable {A : Type u} {x y r : List A} {a b : List (Delta r)}
abbrev UV (x y r : List A) := Exterior.Prod (tensorIso x y) (UL x y r) (VR x y r)
theorem idealsFP {s : ℕ} (l : FPH.FP (R x y) s (UL x y r)) (h : FPH.FP (R x y)ᵐᵒᵖ s (VR x y r)) :
    FPH.FP (E x y) s (UV x y r) := by
  haveI : Module.Free ℤ (R x y) := Module.Free.finsupp ℤ ℤ (Presented x y)
  haveI : Module.Free ℤ (R x y)ᵐᵒᵖ := Module.Free.of_equiv (opLinearEquiv ℤ (M:=R x y))
  haveI := zrange (split_AL x y r)
  haveI := zrange (split_AR x y r)
  exact Exterior.product_fp (tensorIso x y) l h

theorem empty_ideals {s : ℕ} (enc : Encodes x y r a b) (ne : first a b ≠ second a b)
    (e : first a b = [] ∨ second a b = []) : FPH.FP (E x y) s (UV x y r) := by
  obtain ⟨⟨⟨l,k⟩,_⟩,⟨⟨h,j⟩,_⟩⟩ := empty_outer enc ne e
  exact idealsFP (FPH.proj_all s) (FPH.proj_all s)
end Integral
