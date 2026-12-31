import MonoVOuter
noncomputable section
namespace Integral
open TensorProduct Function LinearMap MulOpposite Mono
universe u

variable {A : Type u} {x y r : List A} {a b : List (Delta r)}

theorem lift_product_zero {v w : S A}
    (h : project x y v = 0) (k : project x y w = 0) : D x y (v*w) = 0 :=
  (D_zero x y _ (by rw [map_mul,h,zero_mul])).mpr
    (AddSubgroup.subset_closure ⟨v,w,h,k,rfl⟩)

theorem lift_independent {v w v' w' : S A}
    (l : project x y v = project x y v') (k : project x y w = project x y w')
    (hl : project x y v * basisWord x y r = 0) (hk : basisWord x y r * project x y w = 0) :
    D x y (v * mon r * w) = D x y (v' * mon r * w') := by
  have L := lift_product_zero (x:=x) (y:=y) (v:=v-v') (w:=mon r * w)
    (by rw [map_sub,l,sub_self]) (by rw [map_mul,project_mon,hk])
  have H := lift_product_zero (x:=x) (y:=y) (v:=v' * mon r) (w:=w-w')
    (by rw [map_mul,project_mon,← l,hl]) (by rw [map_sub,k,sub_self])
  rw [sub_mul,← mul_assoc,← mul_assoc,map_sub,sub_eq_zero] at L
  rw [mul_sub,map_sub,sub_eq_zero] at H
  exact L.trans H

theorem alpha_pure_box (enc : Encodes x y r a b) (ne : first a b ≠ second a b) (z : Box x y r) :
    (alpha x y r (graphIso enc ne
      (Exterior.pure (tensorIso x y) (lbox x y r z) (rbox x y r z)))).val =
    D x y ((mon z.a - mon z.c) * mon r * (mon z.b - mon z.d)) := by
  have h : graphIso enc ne
      (Exterior.pure (tensorIso x y) (lbox x y r z) (rbox x y r z)) = elem (.gen z) := by
    apply (inj_both enc.2.1 enc.1.1).1
    rw [graphIso_on,annIncl_pure]
    exact (tensor_box z).symm
  rw [h]
  change D x y (F (.gen z)) = _
  apply congrArg (D x y)
  simp only [F,Lin.bind,alphaGen,rect,Lin.sub,val,← sub_eq_add_neg,mon_mul,sub_mul,mul_sub]
  exact sub_sub_sub_comm _ _ _ _
end Integral
