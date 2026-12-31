import MonoVGraph
noncomputable section
namespace Integral
open TensorProduct Function LinearMap MulOpposite Mono
universe u

variable {A : Type u} {x y r : List A} {a b : List (Delta r)}
theorem annFP {s : ℕ} (enc : Encodes x y r a b) (ne : first a b ≠ second a b)
    (l : FPH.FP (R x y) s (AL x y r)) (h : FPH.FP (R x y)ᵐᵒᵖ s (AR x y r)) :
    FPH.FP (E x y) s (G x y r) := by
  haveI : Module.Free ℤ (R x y) := Module.Free.finsupp ℤ ℤ (Presented x y)
  haveI : Module.Free ℤ (R x y)ᵐᵒᵖ := Module.Free.of_equiv (opLinearEquiv ℤ (M:=R x y))
  obtain ⟨t,ht⟩ := split_AL x y r
  obtain ⟨s',hs⟩ := split_AR x y r
  haveI := Module.Projective.of_split ((AL x y r).subtype.restrictScalars ℤ) t (LinearMap.ext ht)
  haveI := Module.Projective.of_split ((AR x y r).subtype.restrictScalars ℤ) s' (LinearMap.ext hs)
  let g := graphIso enc ne
  exact FPH.retract_fp g.symm.toLinearMap g.toLinearMap g.apply_symm_apply
    (Exterior.product_fp (tensorIso x y) l h)

theorem comparison_exterior (enc : Encodes x y r a b) (ne : first a b ≠ second a b) :
    FPH.Exact (R:=E x y) (A:=Anns x y r) (B:=↥(W x y)) (C:=Q x y r) ((alpha x y r).comp (graphIso enc ne).toLinearMap) (beta x y r) := by
  have h := comparison_exact enc.2.1 enc.1.1
  refine ⟨h.inj.comp (graphIso enc ne).injective,h.onto,?_⟩
  intro z
  rw [h.im]
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨w,rfl⟩ := (graphIso enc ne).surjective v
    exact ⟨w,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨graphIso enc ne v,rfl⟩

theorem range_succ {K : Type u} [Ring K] (t : K) (n : ℕ) :
    FPH.FP K (n+1) (LinearMap.range (multR t)) ↔ FPH.FP K n (ker (multR t)) := by
  let f := (multR t).rangeRestrict
  have hf : Surjective f := by rintro ⟨_,u,rfl⟩; exact ⟨u,rfl⟩
  have eq : ker f = ker (multR t) := by
    ext z
    rw [mem_ker,mem_ker,Subtype.ext_iff]
    rfl
  rw [FPH.shift f hf,eq]

theorem range_cyclic {K : Type u} [Ring K] (t : K) :
    FPH.FP K 0 (LinearMap.range (multR t)) := by
  exact Module.Finite.of_surjective (multR t).rangeRestrict (by rintro ⟨_,u,rfl⟩; exact ⟨u,rfl⟩)

theorem outer_of_ideals {s : ℕ} (enc : Encodes x y r a b) (ne : first a b ≠ second a b)
    (l : FPH.FP (R x y) (s+1) (UL x y r)) (h : FPH.FP (R x y)ᵐᵒᵖ (s+1) (VR x y r)) :
    FPH.FP (E x y) s (G x y r) :=
  annFP enc ne ((range_succ _ s).mp l) ((range_succ _ s).mp h)
end Integral
