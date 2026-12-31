import MonoVIFrameLift
import MonoVIFrameAtom
import MonoVIFrameEnds
noncomputable section
namespace Integral.Chart
open Mono Function Finsupp MulOpposite
universe u

variable {A L : Type u} {r : List A} (f : L → Delta r) (p q : List L)
    (hr : Unbordered r)
local notation "xx" => full f p
local notation "yy" => full f q

def endL (u : List L) (a : L) := expand (u.map f) ++ rem f hr a
def endR (a : L) (u : List L) := rem f hr a ++ sharp f u

theorem endL_spec (u : List L) (a : L) : endL f hr u a ++ r = expand ((u ++ [a]).map f) := by
  rw [endL,List.append_assoc,rem_spec,List.map_append,expand_append]
  simp [expand]
theorem endR_spec (u : List L) (a : L) : endR f hr a u ++ r = expand ((a :: u).map f) := by
  rw [endR,List.append_assoc,sharp_eq,← List.append_assoc,rem_spec]
  simp [expand]

abbrev bb := direct (World f p q)
abbrev kk := direct (Presented p q)
abbrev br := opposite (World f p q)
abbrev kr := opposite (Presented p q)

theorem oneL (i : LI f p q) (t : Presented p q) (a : L) (u : List L) :
    marked (bb f p q) (kk p q) (mL f p q hr)
      (single i ((kk p q).g t • single a (basisWord p q u))) =
      pt (lc f p q (i,t)) * basisWord xx yy (endL f hr u a) := by
  rw [Finsupp.smul_single,smul_eq_mul]
  change marked _ _ _ (single i ((single a ((kk p q).g t * (kk p q).g (word p q u))))) = _
  rw [dot,marked_single]
  change pt (lc f p q (i,t * word p q u) * name f p q (rem f hr a)) =
    pt (lc f p q (i,t)) * pt (name f p q (endL f hr u a))
  rw [lc_mul,← map_mul,mul_assoc]
  rfl

theorem oneR (i : RI f p q) (t : Presented p q) (a : L) (u : List L) :
    marked (br f p q) (kr p q) (mR f p q hr)
      (single i ((kr p q).g t • single a (op (basisWord p q u)))) =
      op (pt (rc f p q (i,t))) * op (basisWord xx yy (endR f hr a u)) := by
  rw [Finsupp.smul_single,smul_eq_mul]
  change marked _ _ _ (single i ((single a ((kr p q).g t * (kr p q).g (word p q u))))) = _
  rw [rdot,marked_single]
  change op (pt (name f p q (rem f hr a) * rc f p q (i,word p q u * t))) =
    op (pt (rc f p q (i,t))) * op (pt (name f p q (endR f hr a u)))
  rw [rc_mul,← op_mul,← map_mul,← mul_assoc]
  rfl

include hr in
theorem left_ann (u w : List A) (hx : u ++ r = expand (p.map f))
    (hy : w ++ r = expand (q.map f)) (z : R xx yy) :
    z * basisWord xx yy r = 0 ↔
      ∃ k, k * (basisWord xx yy r * spread xx yy u w) = z := by
  have H := cyclic_annihilators hr (x:=xx) (y:=yy) (u:=r++u) (v:=r++w)
    (by rw [List.append_assoc,hx]; rfl) (by rw [List.append_assoc,hy]; rfl)
    (show xx = r ++ expand (p.map f) from rfl) (show yy = r ++ expand (q.map f) from rfl)
  rw [ann_left H]
  have e : basisWord xx yy r * spread xx yy u w = spread xx yy (r++u) (r++w) := by
    simp only [spread,basisWord,mul_sub,← map_mul,word_mul]
  rw [e]
  exact exists_congr (fun _ => eq_comm)

include hr in
theorem right_ann (u w : List A) (hx : u ++ r = expand (p.map f))
    (hy : w ++ r = expand (q.map f)) (z : (R xx yy)ᵐᵒᵖ) :
    z * op (basisWord xx yy r) = 0 ↔
      ∃ k, k * (op (basisWord xx yy r) * op (spread xx yy u w)) = z := by
  have H := cyclic_annihilators hr (x:=xx) (y:=yy) (u:=sharp f p) (v:=sharp f q)
    (sharp_eq f p).symm (sharp_eq f q).symm
    (show xx = r ++ expand (p.map f) from rfl) (show yy = r ++ expand (q.map f) from rfl)
  have e : spread xx yy u w * basisWord xx yy r = spread xx yy (expand (p.map f)) (expand (q.map f)) := by
    rw [← hx,← hy]
    simp only [spread,basisWord,sub_mul,← map_mul,word_mul]
  obtain ⟨z,rfl⟩ := op_surjective z
  rw [← op_mul,← op_mul,e]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (ann_right H z).mp (congrArg unop h)
    exact ⟨op k,congrArg op hk.symm⟩
  · rintro ⟨k,hk⟩
    exact congrArg op ((ann_right H z).mpr ⟨k.unop,congrArg unop hk.symm⟩)



include hr in
theorem left_compare (hf : OneToOne f) (ne : r ≠ []) (e : R p q →ₐ[ℤ] ℤ)
    (he : ∀ w, e (basisWord p q w) = emptyValue w)
    (s u : List L) (a b : L) (hp : p = s ++ [a]) (hq : q = u ++ [b]) :
    Comparison (R xx yy) (R p q) (UL xx yy r) (DLeft e) (AL xx yy r) := by
  obtain ⟨d,hd⟩ := left_chart f p q hf
  obtain ⟨t,ht⟩ := left_regular e
  let w := spread xx yy (endL f hr s a) (endL f hr u b)
  refine compare_ann d (bb f p q) (kk p q) (mL f p q hr) (mL_inj f p q hr hf ne)
    (genMap (killR e) (rel p q 1))
    (genMap_surj _ t ht _ (rel_surj p q)) (scan (killR e) t (rel p q 1).val) w
    (aug_detector _ t (over_E_right p q) (over_R_right p q)) ?_ ?_
  · intro i z
    rw [last_vector e he t ht s u a b hp hq,smul_sub,single_sub,map_sub,
      oneL,oneL]
    change _ = (d.iso (single i (pt z))).val * spread _ _ _ _
    rw [hd,spread,mul_sub]
  · exact left_ann f p q hr _ _ (by rw [hp,endL_spec]) (by rw [hq,endL_spec])

include hr in
theorem right_compare (hf : OneToOne f) (ne : r ≠ []) (e : R p q →ₐ[ℤ] ℤ)
    (he : ∀ w, e (basisWord p q w) = emptyValue w)
    (s u : List L) (a b : L) (hp : p = a :: s) (hq : q = b :: u) :
    Comparison (R xx yy)ᵐᵒᵖ (R p q)ᵐᵒᵖ (VR xx yy r) (DRight e) (AR xx yy r) := by
  obtain ⟨d,hd⟩ := right_chart f p q hf
  obtain ⟨t,ht⟩ := right_regular e
  let w := op (spread xx yy (endR f hr a s) (endR f hr b u))
  refine compare_ann d (br f p q) (kr p q) (mR f p q hr) (mR_inj f p q hr hf ne)
    (genMap (killL e) (rel p q 1))
    (genMap_surj _ t ht _ (rel_surj p q)) (scan (killL e) t (rel p q 1).val) w
    (aug_detector _ t (over_E_left p q) (over_R_left p q)) ?_ ?_
  · intro i z
    rw [first_vector e he t ht s u a b hp hq,smul_sub,single_sub,map_sub,
      oneR,oneR]
    change _ = (d.iso (single i (op (pt z)))).val * op (spread _ _ _ _)
    rw [hd,spread,op_sub,mul_sub]
  · exact right_ann f p q hr _ _ (by rw [hp,endR_spec]) (by rw [hq,endR_spec])

theorem both (hf : OneToOne f) (hr : Unbordered r) (ne : r ≠ [])
    (hp : p ≠ []) (hq : q ≠ []) : Sides xx yy r p q := by
  obtain ⟨e,he⟩ := compressed_aug hp hq
  have H (v : List L) (hv : v ≠ []) : ∃ a s, v = a::s := by
    cases v with
    | nil => exact False.elim (hv rfl)
    | cons a s => exact ⟨a,s,rfl⟩
  have J (v : List L) (hv : v ≠ []) : ∃ s a, v = s ++ [a] := by
    obtain ⟨a,s,g⟩ := H v.reverse (by simpa using hv)
    exact ⟨s.reverse,a,by simpa using congrArg List.reverse g⟩
  obtain ⟨s,a,ha⟩ := J p hp
  obtain ⟨u,b,hb⟩ := J q hq
  obtain ⟨c,w,hc⟩ := H p hp
  obtain ⟨k,t,hk⟩ := H q hq
  exact ⟨e,he,left_compare f p q hr hf ne e he s u a b ha hb,
    right_compare f p q hr hf ne e he w t c k hc hk⟩

theorem sides : SidesObligation.{u} := by
  intro A hA x y r a b enc ne ha hb
  let g : Used a b → Delta r := Subtype.val
  have inj : OneToOne g := fun _ _ h => Subtype.ext h
  have ex : x = full g (first a b) := by
    rw [enc.2.2.1]
    simp only [full,g,first,List.attachWith_map_subtype_val]
  have ey : y = full g (second a b) := by
    rw [enc.2.2.2]
    simp only [full,g,second,List.attachWith_map_subtype_val]
  subst x y
  exact both g _ _ inj enc.2.1 enc.1.1.1.1 ha hb

end Integral.Chart
