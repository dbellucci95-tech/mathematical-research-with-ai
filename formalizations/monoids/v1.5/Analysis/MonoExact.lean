import Mathlib.LinearAlgebra.Quotient.Basic
import MonoBoxes
noncomputable section
namespace Integral
open Mono Function LinearMap
universe u
variable {A : Type u} {x y r : List A} {p v : List (Delta r)}

def left (x y r : List A) : G x y r →ₗ[E x y] E x y :=
  (fst _ _ _).comp (G x y r).subtype

def alpha (x y r : List A) : G x y r →ₗ[E x y] W x y :=
  ((snd _ _ _).comp (G x y r).subtype).codRestrict (W x y) (by
    intro u
    obtain ⟨z,_,e⟩ := u.property
    exact (D_image x y _).mpr ⟨_,(ideal_iff _ _ _).mp (alpha_ideal z),e⟩)

def elem (z : Lin (Box x y r)) : G x y r := ⟨(T z,D x y (F z)),z,rfl,rfl⟩

theorem elem_surj : Surjective (elem (x:=x) (y:=y) (r:=r)) := by
  intro u
  obtain ⟨z,a,b⟩ := u.property
  exact ⟨z,Subtype.ext (Prod.ext a b)⟩

theorem inj_both (hr : Unbordered r) (hc : Common r x y) :
    Injective (left x y r) ∧ Injective (alpha x y r) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u
    obtain ⟨z,rfl⟩ := elem_surj u
    intro h
    exact Subtype.ext (Prod.ext h ((T_zero hr hc z).mpr h))
  · apply (injective_iff_map_eq_zero _).mpr
    intro u
    obtain ⟨z,rfl⟩ := elem_surj u
    intro h
    have H : D x y (F z) = 0 := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext ((T_zero hr hc z).mp H) H)

section
variable {K M N : Type u} [Ring K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
abbrev Cok (i : M →ₗ[K] N) := N ⧸ (LinearMap.range i)
abbrev cproj (i : M →ₗ[K] N) : N →ₗ[K] Cok i := (LinearMap.range i).mkQ
theorem cexact {i : M →ₗ[K] N} (h : Injective i) : FPH.Exact i (cproj i) := by
  refine ⟨h,Submodule.mkQ_surjective _,?_⟩
  intro b
  unfold cproj
  rw [← mem_ker,Submodule.ker_mkQ]
  rfl
end

abbrev Q (x y r : List A) := Cok (K:=E x y) (M:=↥(G x y r)) (N:=↥(W x y)) (alpha x y r)
abbrev beta (x y r : List A) := cproj (K:=E x y) (M:=↥(G x y r)) (N:=↥(W x y)) (alpha x y r)

theorem comparison_exact (hr : Unbordered r) (hc : Common r x y) :
    FPH.Exact (R:=E x y) (A:=↥(G x y r)) (B:=↥(W x y)) (C:=Q x y r) (alpha x y r) (beta x y r) := cexact (K:=E x y) (M:=↥(G x y r)) (N:=↥(W x y)) (i:=alpha x y r) (inj_both hr hc).2

def cycle {z} (h : Mono.Ideal x y z) : W x y :=
  ⟨D x y (val mon z),(D_image _ _ _).mpr ⟨_,(ideal_iff _ _ _).mp h,rfl⟩⟩

theorem cycle_surj (a : W x y) : ∃ z, ∃ h : Mono.Ideal x y z, cycle h = a := by
  obtain ⟨z,h,e⟩ := (deriv_exact x y _).mp a.property
  exact ⟨z,h,Subtype.ext ((D_val _ _ _).trans e)⟩

theorem sub_square {z t} (h : Mono.Ideal x y z) (k : Mono.Ideal x y t) :
    Square x y (z.sub t) ↔ cycle k = cycle h := by
  have H : project x y (val mon (z.sub t)) = 0 := by
    simp only [Lin.sub,val,map_add,map_neg,(ideal_iff _ _ _).mp h,(ideal_iff _ _ _).mp k,neg_zero,add_zero]
  rw [square_iff,← D_zero x y _ H,Subtype.ext_iff]
  simp only [Lin.sub,val,map_add,map_neg,← sub_eq_add_neg,sub_eq_zero,map_sub,cycle]
  exact eq_comm

theorem residue_zero (hr : Unbordered r) (hc : Common r x y) {z} (h : Mono.Ideal x y z) :
    beta x y r (cycle h) = 0 ↔
      ∃ u : Lin (Box x y r), Square x y (z.sub (u.bind alphaGen)) := by
  rw [(comparison_exact hr hc).im]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨u,rfl⟩ := elem_surj a
    exact ⟨u,(sub_square h (alpha_ideal u)).mpr ha⟩
  · rintro ⟨u,hu⟩
    exact ⟨elem u,(sub_square h (alpha_ideal u)).mp hu⟩

theorem finite_test (enc : Encodes x y r p v) {z} (h : Mono.Ideal x y z)
    (c : Lin (Indexed r (fun t : Used p v => t.val)))
    (e : EqLin Eq (z.bind decodeBlock)
      (c.bind (represented (fun t : Used p v => t.val) (first p v) (second p v)))) :
    beta x y r (cycle h) = 0 ↔
    EqLin (FrameRel (fun t : Used p v => t.val) (first p v) (second p v))
      (c.bind (frameFace (fun t : Used p v => t.val) (first p v) (second p v))) .zero :=
  (residue_zero enc.2.1 enc.1.1 h).trans
    ((comparison_finite enc).2.2.2.2 z h c e).symm

theorem compression_step (hA : Listed A) (enc : Encodes x y r p v) (n : ℕ)
    (a : FPH.FP (E x y) n (G x y r)) (q : FPH.FP (E x y) n (Q x y r)) :
    FPH.FP (E x y) (n+2) (R x y) :=
  (finite_shift x y hA n).mpr (FPH.extension (comparison_exact enc.2.1 enc.1.1) n a q)
end Integral
