import MonoExact
import MonoRegular
noncomputable section
namespace Integral
open Mono Function LinearMap
universe u
variable {A : Type u} {x y r w : List A} {p v : List (Delta r)}

def unitBox (h : Rel x y (r++w++r) r) : Box x y r where
  a := []
  c := r++w
  b := []
  d := w++r
  left := h.flip
  right := by simpa [List.append_assoc] using h.flip

theorem outer_one (x y : List A) : outer x y [] [] = 1 :=
  map_one (MonoidAlgebra.of ℤ (Pairs x y))
theorem T_unit (h : Rel x y (r++w++r) r) :
    T (.gen (unitBox h)) =
    (1 - outer x y (r++w) []) * (1 - outer x y [] (w++r)) := by
  rw [sub_mul,one_mul,mul_sub,mul_one,outer_mul]
  simp only [T,unitBox,Lin.bind,outerGen,rect,Lin.sub,val,atPair,outer_one,sub_eq_add_neg,
    List.append_nil]

theorem T_killL (w : List A) (z : Lin (Box x y r)) : T z * outer x y (r++w) [] = 0 := by
  induction z with
  | zero => exact zero_mul _
  | add a b i j =>
    change (T a + T b) * _ = _
    rw [add_mul,i,j,add_zero]
  | neg a i =>
    change -T a * _ = _
    rw [neg_mul,i,neg_zero]
  | gen b =>
    have h : word x y (b.a ++ (r++w)) = word x y (b.c ++ (r++w)) :=
      (word_eq _ _).mpr (by simpa only [List.append_assoc] using rel_product b.left (.same w))
    simp only [T,Lin.bind,outerGen,rect,Lin.sub,val,atPair,← sub_eq_add_neg,sub_mul,outer_mul,
      List.nil_append]
    unfold outer pair
    rw [h,sub_self]

theorem T_killR (w : List A) (z : Lin (Box x y r)) : T z * outer x y [] (w++r) = 0 := by
  induction z with
  | zero => exact zero_mul _
  | add a b i j =>
    change (T a + T b) * _ = _
    rw [add_mul,i,j,add_zero]
  | neg a i =>
    change -T a * _ = _
    rw [neg_mul,i,neg_zero]
  | gen b =>
    have h : word x y (w++r++b.b) = word x y (w++r++b.d) :=
      (word_eq _ _).mpr (by simpa only [List.append_assoc] using rel_product (.same w) b.right)
    simp only [T,Lin.bind,outerGen,rect,Lin.sub,val,atPair,← sub_eq_add_neg,sub_mul,outer_mul,
      List.append_nil]
    unfold outer pair
    rw [h,sub_self,sub_self,sub_self]

theorem graph_projective (hr : Unbordered r) (hc : Common r x y) (reg : RegularSpec x y r) :
    Good (E x y) (G x y r) := by
  obtain ⟨w,h,_⟩ := reg
  let v := elem (.gen (unitBox h))
  let p : E x y →ₗ[E x y] G x y r := (LinearMap.id : E x y →ₗ[E x y] E x y).smulRight v
  apply good_split (left x y r) p
  intro u
  obtain ⟨z,rfl⟩ := elem_surj u
  apply (inj_both hr hc).1
  change T z * T (.gen (unitBox h)) = T z
  rw [T_unit,← mul_assoc,mul_sub (T z),mul_one,T_killL,sub_zero,mul_sub,mul_one,T_killR,sub_zero]

theorem empty_compression (hA : Listed A) (enc : Encodes x y r p v)
    (ne : first p v ≠ second p v) (e : first p v = [] ∨ second p v = []) (n : ℕ)
    (q : FPH.FP (E x y) n (Q x y r)) : FPH.FP (E x y) (n+2) (R x y) := by
  obtain ⟨fin,proj⟩ := graph_projective enc.2.1 enc.1.1 (empty_side_regular enc ne e)
  exact compression_step hA enc n (FPH.proj_all n) q
end Integral
