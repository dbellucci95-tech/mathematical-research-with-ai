import MonoVIFrameRaw
import MonoVIFrameUV
import MonoVIFrameCyclic
noncomputable section
namespace Integral.Chart
open Mono Function Finsupp MulOpposite
universe u

variable {A L : Type u} {r : List A} (f : L → Delta r) (p q : List L)
local notation "xx" => full f p
local notation "yy" => full f q

def rep (c : Lin (Indexed r f)) : Lin (Vert A) := c.bind (fun i => Lin.gen (raw f i))
theorem rep_surj : Surjective (rep f) := by
  intro c
  induction c with
  | zero => exact ⟨.zero,rfl⟩
  | gen i =>
    obtain ⟨i,rfl⟩ := raw_surj f i
    exact ⟨.gen i,rfl⟩
  | add _ _ h k =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := k
    exact ⟨.add a b,rfl⟩
  | neg _ h =>
    obtain ⟨a,rfl⟩ := h
    exact ⟨.neg a,rfl⟩

abbrev PF := FreeImage (outer xx yy r r) (E p q) (IX f p q)
variable (d : PF f p q) (hd : ∀ i t, (d.iso (single i (pt t))).val = pt (pc f p q (i,t)))
include hd
theorem transport_raw (z : Indexed r f) :
    Induced.coord (M:=↥(W p q)) d.frame (transport (M:=↥(W p q)) d (Integral.Chart.rel p q) (coeff xx yy (raw f z))) =
      single (idx f p q z.1 z.2.1) (rel p q (coeff p q z.2.2)) := by
  apply transport_single (M:=↥(W p q))
  change (d.iso (single _ (pt (pair p q z.2.2.1 z.2.2.2.2)))).val =
    pt (pair xx yy (raw f z).1 (raw f z).2.2) * pt (pair xx yy r r)
  rw [hd,pair_formula,map_mul]

def includeW : (IX f p q →₀ ↥(W p q)) →+ (IX f p q →₀ Free p q L) :=
  Finsupp.mapRange.addMonoidHom (W p q).subtype.toAddMonoidHom

theorem transport_val (c : Lin (Indexed r f)) :
    includeW f p q (Induced.coord (M:=↥(W p q)) d.frame (transport (M:=↥(W p q)) d (Integral.Chart.rel p q)
      (val (coeff xx yy) (rep f c)))) = val (vec f p q) (c.bind (frameFace f p q)) := by
  let m : E xx yy →+ (IX f p q →₀ Free p q L) := (includeW f p q).comp
    (transport (M:=↥(W p q)) d (Integral.Chart.rel p q)).toAddMonoidHom
  have hh (i : Indexed r f) : m (coeff xx yy (raw f i)) =
      val (vec f p q) (frameFace f p q i) := by
    change includeW f p q (Induced.coord (M:=↥(W p q)) d.frame
      (transport (M:=↥(W p q)) d (Integral.Chart.rel p q) (coeff xx yy (raw f i)))) = _
    rw [transport_raw f p q d hd,vec_face,← rel_face]
    exact mapRange_single (hf:=map_zero (W p q).subtype)
  change m (val (coeff xx yy) (rep f c)) = _
  unfold rep
  induction c with
  | zero => exact map_zero m
  | gen i => exact hh i
  | add a b h k => simp only [Lin.bind,val,map_add,h,k]
  | neg a h => simp only [Lin.bind,val,map_neg,h]

theorem transport_eq_zero (c : Lin (Indexed r f)) :
    transport (M:=↥(W p q)) d (Integral.Chart.rel p q) (val (coeff xx yy) (rep f c)) = 0 ↔
      EqLin (FrameRel f p q) (c.bind (frameFace f p q)) .zero := by
  rw [test_iff,← transport_val f p q d hd]
  have h : Injective (includeW f p q) :=
    mapRange_injective _ (map_zero (W p q).subtype) (W p q).subtype_injective
  let z := Induced.coord (M:=↥(W p q)) d.frame
    (transport (M:=↥(W p q)) d (Integral.Chart.rel p q) (val (coeff xx yy) (rep f c)))
  change z = 0 ↔ includeW f p q z = 0
  exact ⟨fun e => by rw [e,map_zero],fun e => h (e.trans (map_zero _).symm)⟩

omit hd in
theorem middle : MiddleObligation.{u} := by
  intro A hA x y r a b enc ne
  let g : Used a b → Delta r := Subtype.val
  have inj : OneToOne g := fun _ _ h => Subtype.ext h
  have ex : x = full g (first a b) := by
    rw [enc.2.2.1]
    simp only [full,g,first,List.attachWith_map_subtype_val]
  have ey : y = full g (second a b) := by
    rw [enc.2.2.2]
    simp only [full,g,second,List.attachWith_map_subtype_val]
  subst x y
  let s := first a b
  let t := second a b
  obtain ⟨w,hw⟩ := pair_chart g s t inj
  refine ⟨_,inferInstance,w.frame,⟨w.regular.trans (uvIso _ _ _).symm⟩,?_⟩
  refine compare w (rel s t) (rel_surj _ _)
    ((beta _ _ r).comp (rel _ _)) ((comparison_exact enc.2.1 enc.1.1).onto.comp (rel_surj _ _)) ?_
  intro u
  obtain ⟨c,rfl⟩ := coeff_surj _ _ u
  obtain ⟨c,rfl⟩ := rep_surj g c
  rw [LinearMap.comp_apply,rel_cycle,transport_eq_zero g s t w hw]
  apply finite_test enc (generator_ideal _ _ (rep g c)) c
  unfold rep
  rw [rawLin]
  exact fun _ _ => rfl

end Integral.Chart
