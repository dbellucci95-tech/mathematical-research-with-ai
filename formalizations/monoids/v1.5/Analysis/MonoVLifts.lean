import MonoVAlpha
noncomputable section
namespace Integral
open TensorProduct Function LinearMap MulOpposite Mono
universe u

variable {A : Type u} {x y r : List A} {a b : List (Delta r)}

theorem D_multiply {c : S A} (h : project x y c = 0) (v w : S A) :
    D x y (v*c*w) = tensorIso x y (project x y v ⊗ₜ[ℤ] op (project x y w)) • D x y c := by
  obtain ⟨z,rfl⟩ := word_surj [] [] v
  induction z with
  | zero => rw [val,zero_mul,zero_mul,map_zero,map_zero,zero_tmul,map_zero,zero_smul]
  | add _ _ i j => rw [val,add_mul,add_mul,map_add,i,j,map_add,add_tmul,map_add,add_smul]
  | neg _ i => rw [val,neg_mul,neg_mul,map_neg,i,map_neg,neg_tmul,map_neg,neg_smul]
  | gen s =>
    obtain ⟨z,rfl⟩ := word_surj [] [] w
    induction z with
    | zero => rw [val,mul_zero,map_zero,map_zero,op_zero,tmul_zero,map_zero,zero_smul]
    | add _ _ i j => rw [val] at i j; rw [val,val,mul_add,map_add,i,j,map_add,op_add,tmul_add,map_add,add_smul]
    | neg _ i => rw [val] at i; rw [val,val,mul_neg,map_neg,i,map_neg,op_neg,tmul_neg,map_neg,neg_smul]
    | gen t =>
      simp only [val,project_mon,tensor_on_words]
      exact D_context x y s t c h

/-- The actual comparison map, on arbitrary lifts, in the derivative realization. -/
theorem alpha_lifts (enc : Encodes x y r a b) (ne : first a b ≠ second a b)
    (l : AL x y r) (k : AR x y r) (v w : S A)
    (hv : project x y v = l.val) (hw : op (project x y w) = k.val) :
    (alpha x y r (graphIso enc ne (Exterior.pure (tensorIso x y) l k))).val =
      D x y (v * mon r * w) := by
  obtain ⟨u,t,hx,hy,h⟩ := (sealed_data enc ne).2.1
  have H : Rel x y x y := by simpa using Rel.step (x:=x) (y:=y) [] []
  let z : Box x y r := ⟨u,t,expand a,expand b,by rw [← hx,← hy]; exact H,
    by rw [← enc.2.2.1,← enc.2.2.2]; exact H⟩
  obtain ⟨c,hc⟩ := (ann_left h l.val).mp l.property
  obtain ⟨d,hd⟩ := (ann_right h k.val.unop).mp (congrArg unop (mem_ker.mp k.property))
  obtain ⟨s,rfl⟩ := project_surj x y c
  obtain ⟨g,rfl⟩ := project_surj x y d
  let L := mon z.a - mon z.c
  let P := mon z.b - mon z.d
  have hl : project x y L = (lbox x y r z).val := by unfold L; rw [map_sub,project_mon,project_mon]; rfl
  have hk : op (project x y P) = (rbox x y r z).val := by unfold P; rw [map_sub,project_mon,project_mon]; rfl
  have vl : project x y v = project x y (s*L) := by rw [hv,map_mul,hl]; exact hc
  have wk : project x y w = project x y (P*g) := by
    apply op_injective
    rw [hw,map_mul,op_mul,hk]
    exact congrArg op hd
  have hl' : l = project x y s • lbox x y r z := Subtype.ext hc
  have hk' : k = op (project x y g) • rbox x y r z := Subtype.ext (congrArg op hd)
  have hl0 : project x y v * basisWord x y r = 0 := by rw [hv]; exact l.property
  have hk0 : basisWord x y r * project x y w = 0 := by
    apply op_injective
    rw [op_mul,hw,op_zero]; exact k.property
  have hh : project x y (L * mon r * P) = 0 := by
    rw [map_mul,map_mul,hl,project_mon,show (lbox x y r z).val * basisWord x y r = 0
      from (lbox x y r z).property,zero_mul]
  rw [lift_independent vl wk hl0 hk0,show s*L*mon r*(P*g) = s*(L*mon r*P)*g by simp [mul_assoc],
    D_multiply hh,hl',hk',← Exterior.smul_pure,map_smul,map_smul,Submodule.coe_smul_of_tower,
    alpha_pure_box enc ne]
end Integral
