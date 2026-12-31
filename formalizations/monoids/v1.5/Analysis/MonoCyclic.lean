import MonoOuter
import MonoTensor
noncomputable section
namespace Integral
open Mono Function LinearMap TensorProduct MulOpposite
universe u
variable {A : Type u} {x y r u t p q : List A}

abbrev spread (x y : List A) (a b : List A) := basisWord x y a - basisWord x y b

theorem suffix_val (x y r : List A) (z : Lin (List A)) :
    val (basisWord x y) (z.bind (fun a => .gen (a++r))) = val (basisWord x y) z * basisWord x y r := by
  induction z <;> simp only [Lin.bind,val,add_mul,neg_mul,zero_mul,basisWord,word_mul,map_mul, *]
theorem prefix_val (x y r : List A) (z : Lin (List A)) :
    val (basisWord x y) (z.bind (fun a => .gen (r++a))) = basisWord x y r * val (basisWord x y) z := by
  induction z <;> simp only [Lin.bind,val,mul_add,mul_neg,mul_zero,basisWord,word_mul,map_mul, *]

theorem suffix_diff (x y u t : List A) (z : Lin (List A)) :
    val (basisWord x y) (z.bind (fun a => .add (.gen (a++u)) (.neg (.gen (a++t))))) =
      val (basisWord x y) z * spread x y u t := by
  induction z with
  | zero => exact (zero_mul _).symm
  | add _ _ i j => exact (congrArg₂ (· + ·) i j).trans (add_mul _ _ _).symm
  | neg _ i => exact (congrArg Neg.neg i).trans (neg_mul _ _).symm
  | gen i => simp only [Lin.bind,val,spread,basisWord,word_mul,map_mul,mul_add,mul_neg,sub_eq_add_neg]

theorem prefix_diff (x y p q : List A) (z : Lin (List A)) :
    val (basisWord x y) (z.bind (fun a => .add (.gen (p++a)) (.neg (.gen (q++a))))) =
      spread x y p q * val (basisWord x y) z := by
  induction z with
  | zero => exact (mul_zero _).symm
  | add _ _ i j => exact (congrArg₂ (· + ·) i j).trans (mul_add _ _ _).symm
  | neg _ i => exact (congrArg Neg.neg i).trans (mul_neg _ _).symm
  | gen i => simp only [Lin.bind,val,spread,basisWord,word_mul,map_mul,add_mul,neg_mul,sub_eq_add_neg]

theorem ann_left (h : AnnSpec x y r u t p q) (a : R x y) :
    a * basisWord x y r = 0 ↔ ∃ z, a = z * spread x y u t := by
  obtain ⟨b,rfl⟩ := word_surj x y a
  have H := h.1 b
  simp only [word_iff,suffix_val,suffix_diff,val] at H
  rw [H]
  constructor
  · rintro ⟨z,e⟩; exact ⟨_,e⟩
  · rintro ⟨z,e⟩
    obtain ⟨v,rfl⟩ := word_surj x y z
    exact ⟨v,e⟩

theorem ann_right (h : AnnSpec x y r u t p q) (a : R x y) :
    basisWord x y r * a = 0 ↔ ∃ z, a = spread x y p q * z := by
  obtain ⟨b,rfl⟩ := word_surj x y a
  have H := h.2 b
  simp only [word_iff,prefix_val,prefix_diff,val] at H
  rw [H]
  constructor
  · rintro ⟨z,e⟩; exact ⟨_,e⟩
  · rintro ⟨z,e⟩
    obtain ⟨v,rfl⟩ := word_surj x y z
    exact ⟨v,e⟩

theorem tensor_box (z : Box x y r) : T (.gen z) =
    tensorIso x y (spread x y z.a z.c ⊗ₜ[ℤ] op (spread x y z.b z.d)) := by
  simp only [T,Lin.bind,outerGen,rect,Lin.sub,val,atPair,spread,op_sub,sub_tmul,tmul_sub,
    map_sub,tensor_on_words,← sub_eq_add_neg]
  exact sub_sub_sub_comm _ _ _ _

theorem tensor_multiple (h : AnnSpec x y r u t p q) (z : Box x y r) :
    ∃ a : E x y, T (.gen z) = a * tensorIso x y (spread x y u t ⊗ₜ[ℤ] op (spread x y p q)) := by
  have L : spread x y z.a z.c * basisWord x y r = 0 := by
    unfold spread basisWord
    rw [sub_mul,← map_mul,← map_mul,← word_mul,← word_mul,(word_eq _ _).mpr z.left,sub_self]
  have H : basisWord x y r * spread x y z.b z.d = 0 := by
    unfold spread basisWord
    rw [mul_sub,← map_mul,← map_mul,← word_mul,← word_mul,(word_eq _ _).mpr z.right,sub_self]
  obtain ⟨a,ha⟩ := (ann_left h _).mp L
  obtain ⟨b,hb⟩ := (ann_right h _).mp H
  refine ⟨tensorIso x y (a ⊗ₜ[ℤ] op b),?_⟩
  rw [tensor_box,ha,hb,op_mul,← map_mul,Algebra.TensorProduct.tmul_mul_tmul]

theorem graph_cyclic (hr : Unbordered r) (hc : Common r x y)
    (hx : x = u ++ r) (hy : y = t ++ r) (hp : x = r ++ p) (hq : y = r ++ q)
    (h : AnnSpec x y r u t p q) : ∃ g : G x y r, ∀ b : G x y r, ∃ a : E x y, a • g = b := by
  have H : Rel x y x y := by simpa using Rel.step (x:=x) (y:=y) [] []
  let e : Box x y r := ⟨u,t,p,q,by rw [← hx,← hy]; exact H,by rw [← hp,← hq]; exact H⟩
  refine ⟨elem (.gen e),?_⟩
  intro b
  obtain ⟨z,rfl⟩ := elem_surj b
  suffices hh : ∃ a : E x y, T z = a * T (.gen e) by
    obtain ⟨a,ha⟩ := hh
    exact ⟨a,(inj_both hr hc).1 ha.symm⟩
  rw [tensor_box]
  induction z with
  | zero => exact ⟨0,(zero_mul _).symm⟩
  | gen i => exact tensor_multiple h i
  | add _ _ i j =>
    obtain ⟨a,ha⟩ := i
    obtain ⟨b,hb⟩ := j
    exact ⟨a+b,(congrArg₂ (· + ·) ha hb).trans (add_mul _ _ _).symm⟩
  | neg _ i =>
    obtain ⟨a,ha⟩ := i
    exact ⟨-a,(congrArg Neg.neg ha).trans (neg_mul _ _).symm⟩

theorem graph_finite {a b : List (Delta r)} (enc : Encodes x y r a b)
    (ne : first a b ≠ second a b) : Module.Finite (E x y) (G x y r) := by
  obtain ⟨u,t,hx,hy,h⟩ := (sealed_data enc ne).2.1
  obtain ⟨g,hg⟩ := graph_cyclic enc.2.1 enc.1.1 hx hy enc.2.2.1 enc.2.2.2 h
  exact Module.Finite.of_surjective ((LinearMap.id : E x y →ₗ[E x y] E x y).smulRight g) hg
end Integral
