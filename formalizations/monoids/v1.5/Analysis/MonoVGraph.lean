import MonoVAnn
noncomputable section
namespace Integral
open TensorProduct Function LinearMap MulOpposite Mono
universe u

variable {A : Type u} (x y r : List A)
local notation "e" => (tensorIso x y)
abbrev Anns := Exterior.Prod e (AL x y r) (AR x y r)
def annIncl : Anns x y r →ₗ[E x y] E x y :=
  (Exterior.regular e).toLinearMap.comp (Exterior.act e (AL x y r).subtype (AR x y r).subtype)

theorem annIncl_pure (a : AL x y r) (b : AR x y r) :
    annIncl x y r (Exterior.pure e a b) = e (a.val ⊗ₜ[ℤ] b.val) := rfl

theorem annIncl_injective : Injective (annIncl x y r) := by
  obtain ⟨l,hl⟩ := split_AL x y r
  obtain ⟨k,hk⟩ := split_AR x y r
  apply (Exterior.regular e).injective.comp
  apply LeftInverse.injective (g:=Exterior.zact e l k)
  intro z
  induction z using Exterior.induction e with
  | hz => rw [map_zero,map_zero]
  | ha _ _ i j => rw [map_add,map_add,i,j]
  | ht a b =>
    rw [Exterior.act_pure,Exterior.zact_pure,Submodule.subtype_apply,Submodule.subtype_apply,hl,hk]

def lbox (z : Box x y r) : AL x y r :=
  ⟨spread x y z.a z.c,by
    change spread _ _ _ _ * basisWord x y r = 0
    unfold spread basisWord
    rw [sub_mul,← map_mul,← map_mul,← word_mul,← word_mul,(word_eq _ _).mpr z.left,sub_self]⟩

def rbox (z : Box x y r) : AR x y r :=
  ⟨op (spread x y z.b z.d),by
    change op (spread x y z.b z.d) * op (basisWord x y r) = 0
    rw [← op_mul]
    unfold spread basisWord
    rw [mul_sub,← map_mul,← map_mul,← word_mul,← word_mul,(word_eq _ _).mpr z.right,sub_self,op_zero]⟩

theorem left_sub_ann : LinearMap.range (left x y r) ≤ LinearMap.range (annIncl x y r) := by
  rintro _ ⟨g,rfl⟩
  obtain ⟨z,rfl⟩ := elem_surj g
  change T z ∈ LinearMap.range (annIncl x y r)
  induction z with
  | zero => exact Submodule.zero_mem _
  | add _ _ h k => exact Submodule.add_mem _ h k
  | neg _ h => exact Submodule.neg_mem _ h
  | gen z =>
    exact ⟨Exterior.pure e (lbox x y r z) (rbox x y r z),(tensor_box z).symm⟩

variable {x y r}
theorem ann_sub_left {u t p q : List A}
    (hx : x = u ++ r) (hy : y = t ++ r) (hp : x = r ++ p) (hq : y = r ++ q)
    (h : AnnSpec x y r u t p q) :
    LinearMap.range (annIncl x y r) ≤ LinearMap.range (left x y r) := by
  rintro _ ⟨z,rfl⟩
  induction z using Exterior.induction e with
  | hz => rw [map_zero]; exact Submodule.zero_mem _
  | ha _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
  | ht a b =>
    have H : Rel x y x y := by simpa using Rel.step (x:=x) (y:=y) [] []
    let z : Box x y r := ⟨u,t,p,q,by rw [← hx,← hy]; exact H,by rw [← hp,← hq]; exact H⟩
    obtain ⟨c,hc⟩ := (ann_left h a.val).mp a.property
    obtain ⟨d,hd⟩ := (ann_right h b.val.unop).mp (congrArg unop (mem_ker.mp b.property))
    have hb : b.val = op (spread x y p q * d) := congrArg op hd
    refine ⟨e (c ⊗ₜ[ℤ] op d) • elem (.gen z),?_⟩
    rw [map_smul,annIncl_pure,hc,hb,op_mul]
    change e _ * T (.gen z) = _
    rw [tensor_box,← map_mul,Algebra.TensorProduct.tmul_mul_tmul]

def graphIso {a b : List (Delta r)} (enc : Encodes x y r a b) (ne : first a b ≠ second a b) :
    Anns x y r ≃ₗ[E x y] G x y r :=
  (LinearEquiv.ofInjective _ (annIncl_injective x y r)).trans
    ((LinearEquiv.ofEq _ _ (by
      obtain ⟨u,t,hx,hy,h⟩ := (sealed_data enc ne).2.1
      exact le_antisymm (ann_sub_left hx hy enc.2.2.1 enc.2.2.2 h) (left_sub_ann x y r))).trans
      (LinearEquiv.ofInjective _ (inj_both enc.2.1 enc.1.1).1).symm)

theorem graphIso_on {a b : List (Delta r)} (enc : Encodes x y r a b)
    (ne : first a b ≠ second a b) (z : Anns x y r) :
    left x y r (graphIso enc ne z) = annIncl x y r z := by
  unfold graphIso
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.ofInjective_symm_apply]
  rfl
end Integral
