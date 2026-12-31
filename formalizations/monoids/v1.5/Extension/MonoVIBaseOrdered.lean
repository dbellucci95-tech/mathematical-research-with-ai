import MonoVIBaseSpecial
import Mathlib.Data.Finset.Max

/-!
Right-ordered group criterion for the remaining special roots.
Select the extremal occurrence *after* fixing a maximal left context.
No left invariance of the order is assumed. The only required separation
is that proper nonempty subwords of the root have nonidentity image.
-/
namespace Mono.Power
set_option autoImplicit false
universe u v
variable {A : Type u} {H : Type v} [Group H] [LinearOrder H]
variable {w p q x y : List A} {a : A} {k : Nat} {π : List A → H}

structure Projection (w : List A) (π : List A → H) : Prop where
  right : ∀ {g h : H}, g < h → ∀ t : H, g*t < h*t
  mul : ∀ l t, π (l++t) = π l * π t
  root : π w = 1
  subword : ∀ l t r, w = l++t++r → t ≠ [] → t.length < w.length → π t ≠ 1

variable (d : Projection w π)
include d

theorem Projection.nil : π [] = 1 := by
  have e := d.mul [] []
  rw [List.nil_append] at e
  exact mul_left_cancel (show π [] * π [] = π [] * 1 from by rw [mul_one]; exact e.symm)

theorem Projection.pow (n : Nat) : π (pw w n) = 1 := by
  induction n with
  | zero => exact d.nil
  | succ n ih => rw [pw,d.mul,d.root,ih,one_mul]

theorem Projection.respect (s : Side w k x y) {l r : List A} (h : Rel x y l r) :
    π l = π r := by
  induction h with
  | same => rfl
  | flip _ ih => exact ih.symm
  | chain _ _ ih ih' => exact ih.trans ih'
  | step l t =>
    rcases s with ⟨i,j⟩|⟨i,j⟩ <;> simp only [i,j,d.mul,d.pow,d.nil]

theorem Projection.prefixes {p r : List A} (hp : p <+: w) (hr : r <+: w)
    (lp : p.length < w.length) (lr : r.length < w.length)
    (e : π p = π r) : p = r := by
  have go (l t : List A) (hl : l++t <+: w) (lt : (l++t).length < w.length)
      (j : π l = π (l++t)) : l = l++t := by
    by_cases z : t = []
    · simp [z]
    obtain ⟨s,h⟩ := hl
    have le : t.length < w.length := by rw [List.length_append] at lt; omega
    apply False.elim
    apply d.subword l t s h.symm z le
    rw [d.mul] at j
    exact mul_left_cancel (show π l * π t = π l * 1 from by rw [mul_one]; exact j.symm)
  rcases List.prefix_or_prefix_of_prefix hp hr with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact go _ _ hr lr e
  · exact (go _ _ hp lp e.symm).symm

theorem Projection.peak (nw : w ≠ []) (g : H) :
    ∃ p a q, w = p++a::q ∧ ∀ r j b, w = r++j::b → r ≠ p → g * π r < g * π p := by
  let I := Finset.range w.length
  have ne : I.Nonempty := ⟨0,Finset.mem_range.mpr (List.length_pos_iff.mpr nw)⟩
  obtain ⟨n,hn,m⟩ := Finset.exists_max_image I (fun i => g * π (w.take i)) ne
  have nl := Finset.mem_range.mp hn
  have ex : ∃ a q, w.drop n = a::q := by
    cases e : w.drop n with
    | nil =>
      have u := congrArg List.length e
      rw [List.length_drop,List.length_nil] at u
      omega
    | cons a q => exact ⟨a,q,rfl⟩
  obtain ⟨a,q,hq⟩ := ex
  have eq : w = w.take n ++ a::q := by rw [← hq,List.take_append_drop]
  refine ⟨_,_,_,eq,?_⟩
  intro r j b h off
  have rl : r.length < w.length := by rw [h,List.length_append,List.length_cons]; omega
  have e : w.take r.length = r := by rw [h];simp
  have le := m r.length (Finset.mem_range.mpr rl)
  rw [e] at le
  apply lt_of_le_of_ne le
  intro t
  apply off
  exact d.prefixes ⟨j::b,h.symm⟩ ⟨a::q,eq.symm⟩ rl
    (by rw [List.length_take];omega) (mul_left_cancel t)

omit d in
theorem read_peak (s : Side (p++a::q) k x y) (D : Projection (p++a::q) π)
    (B : H) (top : ∀ r j b, p++a::q = r++j::b → r ≠ p → B * π r < B * π p)
    {g : Vert A → Int} (hg : Respect (BasisRel x y) g)
    (zero : ∀ i : Vert A, π i.1 < B → g i = 0)
    (i : Vert A) (le : π i.1 ≤ B) :
    (path i.1 (p++a::q) (pw (p++a::q) k++i.2.2)).eval
      (letterTest a (extract p a q k g)) = g i := by
  rcases i with ⟨l,⟨⟩,t⟩
  let v := pw (p++a::q) k
  let f := letterTest a (extract p a q k g)
  change π l ≤ B at le
  have K : π p * π (a::q) = 1 := by rw [← D.mul,D.root]
  have low (r : List A) (j : A) (b : List A) (off : r ≠ p)
      (u : List A) (h : p++a::q = r++j::b) : f (l++r,j,u) = 0 := by
    by_cases hj : j = a
    · subst j
      have z := top r a b h off
      have low : π l * π r < B * π p := by
        rcases lt_or_eq_of_le le with h|h
        · exact lt_trans (D.right h _) z
        · rwa [h]
      have Q := D.right low (π (a::q))
      rw [mul_assoc B,K,mul_one] at Q
      simp only [f,letterTest,if_pos rfl,ite_true,extract]
      apply zero
      simp only [D.mul,D.pow,mul_one]
      exact Q
    · simp [f,letterTest,hj]
  have left : (path l p ((a::q)++(v++t))).eval f = 0 := by
    apply path_zero
    intro r j b h
    exact low r j (b++a::q) (by
      have d := congrArg List.length h
      simp only [List.length_append,List.length_cons] at d
      intro c
      rw [c] at d
      omega) _ (by simp [h])
  have right : (path ((l++p)++[a]) q (v++t)).eval f = 0 := by
    apply path_zero
    intro r j b h
    simpa only [List.append_assoc] using low (p++[a]++r) j b (by
      intro c
      have d := congrArg List.length c
      simp only [List.length_append,List.length_cons,List.length_nil] at d
      omega) (b++(v++t)) (by simp [h])
  change (path l (p++a::q) (v++t)).eval f = _
  rw [path_split,left,path,Lin.eval,right,Lin.eval,Int.zero_add,Int.add_zero]
  simp only [f,letterTest,if_pos rfl,ite_true,extract]
  refine hg _ _ ⟨by simpa [pw] using rel_product (.same l) s.cut,rfl,?_⟩
  simpa [v,pw] using rel_product s.cut (.same t)

omit d [Group H] in
theorem finite_levels (π : List A → H) (z : Lin (Vert A)) :
    ∃ S : Finset H, ∀ f : Vert A → Int,
      (∀ i, π i.1 ∈ S → f i = 0) → z.eval f = 0 := by
  induction z with
  | zero => exact ⟨∅,fun _ _ => rfl⟩
  | gen i => exact ⟨{π i.1},fun _ h => h i (by simp)⟩
  | neg u ih =>
    obtain ⟨S,h⟩ := ih
    exact ⟨S,fun f k => by rw [Lin.eval,h f k,Int.neg_zero]⟩
  | add u v ih jh =>
    obtain ⟨S,h⟩ := ih
    obtain ⟨T,j⟩ := jh
    refine ⟨S ∪ T,?_⟩
    intro f t
    rw [Lin.eval,h f (fun i a => t i (Finset.mem_union.mpr (.inl a))),
        j f (fun i a => t i (Finset.mem_union.mpr (.inr a)))]
    rfl

theorem Projection.kernel (s : Side w k x y) (nw : w ≠ []) : Kernel w k x y := by
  intro c hc g hg
  let z := c.bind (Cycle.trail (rot w k) (k+1))
  let On (S : Finset H) := ∀ f : Vert A → Int, Respect (BasisRel x y) f →
      (∀ i, π i.1 ∈ S → f i = 0) → z.eval f = 0
  have peel (S : Finset H) (hS : On S) (B : H)
      (le : ∀ u ∈ S, u ≤ B) : On (S.erase B) := by
    intro f hf low
    let G (i : Vert A) := if π i.1 = B then f i else 0
    have good : Respect (BasisRel x y) G := by
      intro i j h
      unfold G
      rw [d.respect s h.1,hf i j h]
    obtain ⟨p,a,q,eq,top⟩ := d.peak nw B
    let F := letterTest a (extract p a q k G)
    have Hf := letter_respects a _ (extract_respects good p a q k)
    let T (i : Vert A) := (path i.1 w (pw w k++i.2.2)).eval F
    have hz : z.eval T = 0 := root_annihilates s hc F Hf
    have th : Respect (BasisRel x y) T := by
      intro i j h
      exact path_invariant F Hf h.1 (rel_product (.same _) h.2.2) _
    have diff : Respect (BasisRel x y) (fun i => T i - f i) :=
      fun i j h => by dsimp only; rw [th i j h,hf i j h]
    have K := hS _ diff (by
      intro i hi
      have lowG (j : Vert A) (h : π j.1 < B) : G j = 0 := if_neg (ne_of_lt h)
      have read : T i = G i := by
        unfold T
        rw [eq]
        exact read_peak (eq ▸ s) (eq ▸ d) B (eq ▸ top) good lowG i (le _ hi)
      change T i - f i = 0
      rw [read,sub_eq_zero]
      unfold G
      split
      · rfl
      · rename_i h
        exact (low i (Finset.mem_erase.mpr ⟨h,hi⟩)).symm)
    rw [eval_diff T f,hz] at K
    omega
  have vanish (S : Finset H) (hs : On S) : z.eval g = 0 := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases h : S.Nonempty
      · obtain ⟨B,hB,m⟩ := Finset.exists_max_image S (fun u => u) h
        exact ih (S.erase B) (Finset.erase_ssubset hB) (peel S hs B m)
      · exact hs g hg (fun i e => False.elim (h ⟨_,e⟩))
  obtain ⟨S,h⟩ := finite_levels π z
  exact vanish S (fun f _ => h f)

theorem Projection.resolution (ha : Listed A) (s : Side w k x y) (nw : w ≠ []) :
    FreeInfinity x y :=
  kernel_resolution ha s nw (d.kernel s nw)

end Mono.Power

namespace Integral
open Mono
universe u

/-- Sufficient group-theoretic input. Its proof for arbitrary primitive positive
relators is outside this module. This contains no homological assumption. -/
def OrderedRoots := ∀ {A : Type u}, Listed A → ∀ w : List A, Power.Primitive w →
    ¬Power.Families w → ∃ (H : Type u) (_ : Group H) (_ : LinearOrder H) (π : List A → H),
      Power.Projection w π

theorem primitive_of_ordered (o : OrderedRoots.{u}) : PrimitiveKernel.{u} := by
  intro A ha x y _ _ _ w k p s f
  obtain ⟨H,_,_,π,d⟩ := o ha w p f
  exact d.kernel s p.1

theorem special_of_ordered (o : OrderedRoots.{u}) : SpecialBord.{u} :=
  special_narrow (primitive_reduction (primitive_of_ordered o))

theorem combined_ordered (s : SidesObligation.{u}) (m : MiddleObligation.{u})
    (o : OrderedRoots.{u}) : Mono.Goal.{u} ∧ Main.{u} :=
  combined_three s m (special_of_ordered o)
end Integral
