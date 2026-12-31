import MonoVIFrameAug
noncomputable section
namespace Integral.Chart
open Mono Function Finsupp MulOpposite TensorProduct
universe u

variable {L : Type u} {p q : List L} (e : R p q →ₐ[ℤ] ℤ)
    (he : ∀ w, e (basisWord p q w) = emptyValue w)

theorem left_regular :
    ∃ t : R p q ≃ₗ[R p q] Aug.Obj (killR e) (E p q),
    ∀ a, t a = Aug.proj (killR e) (E p q) ((killR e).j a) := by
  let t := (Algebra.TensorProduct.comm ℤ (R p q)ᵐᵒᵖ (R p q)).trans (tensorIso p q)
  apply Aug.tensor_regular (killR e) t
  intro k h
  change tensorTo p q (h ⊗ₜ[ℤ] k) = rgt p q k * lft p q h
  rw [tensorTo,Algebra.TensorProduct.lift_tmul,(lr_commute _ _ _ _).eq]

theorem right_regular :
    ∃ t : (R p q)ᵐᵒᵖ ≃ₗ[(R p q)ᵐᵒᵖ] Aug.Obj (killL e) (E p q),
    ∀ a, t a = Aug.proj (killL e) (E p q) ((killL e).j a) := by
  apply Aug.tensor_regular (killL e) (tensorIso p q)
  intro k h
  exact Algebra.TensorProduct.lift_tmul (lft p q) (rgt p q) (lr_commute p q) k h

variable (t : R p q ≃ₗ[R p q] Aug.Obj (killR e) (E p q))
    (ht : ∀ a, t a = Aug.proj (killR e) (E p q) ((killR e).j a))
    (v : (R p q)ᵐᵒᵖ ≃ₗ[(R p q)ᵐᵒᵖ] Aug.Obj (killL e) (E p q))
    (hv : ∀ a, v a = Aug.proj (killL e) (E p q) ((killL e).j a))

theorem outer_lr (s u : List L) :
    outer p q s u = lft p q (basisWord p q s) * rgt p q (op (basisWord p q u)) := by
  rw [← tensor_on_words]
  exact Algebra.TensorProduct.lift_tmul (lft p q) (rgt p q) (lr_commute p q) _ _

include he ht in
theorem scanL (s u : List L) (a : L) :
    scan (killR e) t (basic p q (s,a,u)) = single a (emptyValue u • basisWord p q s) := by
  change mapRange _ (map_zero (cut (killR e) t)) (single a (outer p q s u)) = _
  rw [mapRange_single,outer_lr,(lr_commute _ _ _ _).eq]
  rw [← he]
  exact congrArg (single a) (cut_pure (killR e) t ht (op (basisWord p q u)) (basisWord p q s))

include he hv in
theorem scanR (s u : List L) (a : L) :
    scan (killL e) v (basic p q (s,a,u)) = single a (emptyValue s • op (basisWord p q u)) := by
  change mapRange _ (map_zero (cut (killL e) v)) (single a (outer p q s u)) = _
  rw [mapRange_single,outer_lr,← he]
  exact congrArg (single a) (cut_pure (killL e) v hv (basisWord p q s) (op (basisWord p q u)))

include he ht in
theorem last_path (s u : List L) (a : L) :
    scan (killR e) t (val (basic p q) (path s (u ++ [a]) [])) =
      single a (basisWord p q (s ++ u)) := by
  induction u generalizing s with
  | nil =>
    simp only [List.nil_append,path,val,map_add,map_zero,add_zero,scanL e he t ht,
      emptyValue,one_smul,List.append_nil]
  | cons b u ih =>
    simp only [List.cons_append,path,val,map_add,scanL e he t ht,List.append_nil]
    have hn : emptyValue (u ++ [a]) = 0 := by cases u <;> rfl
    rw [hn,zero_smul,single_zero,zero_add,ih,List.append_assoc,List.singleton_append]

include he hv in
theorem first_path (a : L) (u : List L) :
    scan (killL e) v (val (basic p q) (path [] (a :: u) [])) =
      single a (op (basisWord p q u)) := by
  have H (s l : List L) : scan (killL e) v (val (basic p q) (path (a :: s) l [])) = 0 := by
    induction l generalizing s with
    | nil => rw [path,val,map_zero]
    | cons b l ih =>
      rw [path,val,val,map_add,scanR e he v hv,emptyValue,zero_smul,single_zero,zero_add,List.cons_append,ih]
  rw [path,val,val,map_add,scanR e he v hv,emptyValue,one_smul,List.append_nil,List.nil_append,H,add_zero]

theorem rel_one :
    (rel p q 1).val = val (basic p q) (path [] p []) - val (basic p q) (path [] q []) := by
  have E : coeff p q ([],PUnit.unit,[]) = 1 := map_one (MonoidAlgebra.of ℤ (Pairs p q))
  rw [← E,rel_face]
  exact (sub_eq_add_neg _ _).symm

include he ht in
theorem last_vector (s u : List L) (a b : L) (hp : p = s ++ [a]) (hq : q = u ++ [b]) :
    scan (killR e) t (rel p q 1).val = single a (basisWord p q s) - single b (basisWord p q u) := by
  rw [rel_one,map_sub]
  have z (w h : List L) (l : L) (hw : w = h ++ [l]) :
      scan (killR e) t (val (basic p q) (path [] w [])) = single l (basisWord p q h) := by
    rw [hw,last_path e he t ht,List.nil_append]
  rw [z _ _ _ hp,z _ _ _ hq]

include he hv in
theorem first_vector (s u : List L) (a b : L) (hp : p = a :: s) (hq : q = b :: u) :
    scan (killL e) v (rel p q 1).val = single a (op (basisWord p q s)) - single b (op (basisWord p q u)) := by
  rw [rel_one,map_sub]
  have z (w h : List L) (l : L) (hw : w = l :: h) :
      scan (killL e) v (val (basic p q) (path [] w [])) = single l (op (basisWord p q h)) := by
    rw [hw,first_path e he v hv]
  rw [z _ _ _ hp,z _ _ _ hq]

end Integral.Chart
