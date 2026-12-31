import MonoidPaper.Regular
/-! Both exterior annihilators are cyclic. Peel the final or initial seal
    off an arbitrary signed sum of contextual replacements. -/
namespace Mono
set_option autoImplicit false
universe u
variable {A : Type u} {r p q x y a b u v : List A}

open scoped Classical in
noncomputable def peel (r w : List A) :=
  if r <:+ w then w.take (w.length - r.length) else []
open scoped Classical in
noncomputable def strip (r w : List A) :=
  if r <+: w then w.drop r.length else []

theorem peel_end (r w : List A) : peel r (w ++ r) = w := by
  simp [peel,List.suffix_append]
theorem strip_start (r w : List A) : strip r (r ++ w) = w := by
  simp [strip,List.prefix_append]

theorem peel_missing (hr : Unbordered r) (ha : r <:+ a)
    (ne : b ≠ []) (missing : ¬r <:+ b) : peel r (a ++ b) = [] := by
  obtain ⟨l,hl⟩ := ha
  have bad : ¬r <:+ a ++ b := by
    intro h
    rw [← hl,List.append_assoc] at h
    have ret : Returns r b := suffix_cancel h (by simp)
    exact missing ((unbordered_iff hr ne).mp ret)
  simp [peel,bad]

theorem strip_missing (hr : Unbordered r) (hb : r <+: b)
    (ne : a ≠ []) (missing : ¬r <+: a) : strip r (a ++ b) = [] := by
  have bad : ¬r <+: a ++ b := fun h =>
    missing (safe_before hr hb a ne (List.suffix_refl _) h)
  simp [strip,bad]

open scoped Classical in
noncomputable def leftTerm (i : Vert A) : Lin (List A) :=
  if i.2.2 = [] then .gen i.1 else .zero
open scoped Classical in
noncomputable def rightTerm (i : Vert A) : Lin (List A) :=
  if i.1 = [] then .gen i.2.2 else .zero

def leftDiff (u v a : List A) : Lin (List A) :=
  .add (.gen (a++u)) (.neg (.gen (a++v)))
def rightDiff (p q b : List A) : Lin (List A) :=
  .add (.gen (p++b)) (.neg (.gen (q++b)))

theorem peel_term (hr : Unbordered r) (hx : x = u ++ r) (hy : y = v ++ r)
    (f : List A → Int) (hf : Respect (Rel x y) f) (i : Vert A) :
    (generator x y i).eval (fun w => f (peel r w)) =
      (leftTerm i).eval (fun a => (leftDiff u v a).eval f) := by
  rcases i with ⟨l,_,t⟩
  simp only [generator,eval_sub,Lin.eval,leftTerm]
  by_cases ne : t = []
  · simp [hx,hy,ne,leftDiff,Lin.eval,← List.append_assoc,peel_end,Int.sub_eq_add_neg]
  rw [if_neg ne,Lin.eval]
  apply Int.sub_eq_zero.mpr
  by_cases h : r <:+ t
  · obtain ⟨b,rfl⟩ := h
    rw [← List.append_assoc,← List.append_assoc,peel_end,peel_end]
    exact hf _ _ (.step _ _)
  · have a : r <:+ l ++ x := by rw [hx,← List.append_assoc]; exact List.suffix_append _ _
    have b : r <:+ l ++ y := by rw [hy,← List.append_assoc]; exact List.suffix_append _ _
    rw [peel_missing hr a ne h,peel_missing hr b ne h]

theorem strip_term (hr : Unbordered r) (hx : x = r ++ p) (hy : y = r ++ q)
    (f : List A → Int) (hf : Respect (Rel x y) f) (i : Vert A) :
    (generator x y i).eval (fun w => f (strip r w)) =
      (rightTerm i).eval (fun b => (rightDiff p q b).eval f) := by
  rcases i with ⟨l,_,t⟩
  simp only [generator,eval_sub,Lin.eval,rightTerm]
  by_cases ne : l = []
  · simp [hx,hy,ne,rightDiff,Lin.eval,strip_start,Int.sub_eq_add_neg]
  rw [if_neg ne,Lin.eval]
  apply Int.sub_eq_zero.mpr
  by_cases h : r <+: l
  · obtain ⟨a,rfl⟩ := h
    simp only [List.append_assoc,strip_start]
    exact hf _ _ (by simpa using Rel.step (x:=x) (y:=y) a t)
  · have a : r <+: x ++ t := by rw [hx,List.append_assoc]; exact List.prefix_append _ _
    have b : r <+: y ++ t := by rw [hy,List.append_assoc]; exact List.prefix_append _ _
    rw [List.append_assoc,List.append_assoc,strip_missing hr a ne h,strip_missing hr b ne h]

theorem cyclic_annihilators (hr : Unbordered r)
    (hx : x = u ++ r) (hy : y = v ++ r) (gx : x = r ++ p) (gy : y = r ++ q) :
    AnnSpec x y r u v p q := by
  constructor
  · intro z
    constructor
    · intro h
      obtain ⟨c,hc⟩ := ideal_generated h
      refine ⟨c.bind leftTerm,?_⟩
      intro f hf
      have g := hc (fun w => f (peel r w)) (by intro i j k; rw [k])
      simp only [eval_bind,Lin.eval,peel_end,peel_term hr hx hy f hf] at g
      rw [eval_bind,eval_bind]
      exact g.symm
    · rintro ⟨c,hc⟩ f hf
      simp only [eval_bind,Lin.eval]
      rw [hc _ (fun i j k => hf _ _ (rel_product k (.same _))),eval_bind]
      apply eval_zero
      intro a
      simp only [Lin.eval,List.append_assoc,← hx,← hy]
      have h := hf _ _ (rel_product (.same a) (show Rel x y x y by
        simpa using Rel.step (x:=x) (y:=y) [] []))
      omega
  · intro z
    constructor
    · intro h
      obtain ⟨c,hc⟩ := ideal_generated h
      refine ⟨c.bind rightTerm,?_⟩
      intro f hf
      have g := hc (fun w => f (strip r w)) (by intro i j k; rw [k])
      simp only [eval_bind,Lin.eval,strip_start,strip_term hr gx gy f hf] at g
      rw [eval_bind,eval_bind]
      exact g.symm
    · rintro ⟨c,hc⟩ f hf
      simp only [eval_bind,Lin.eval]
      rw [hc _ (fun i j k => hf _ _ (rel_product (.same _) k)),eval_bind]
      apply eval_zero
      intro b
      simp only [Lin.eval,← List.append_assoc,← gx,← gy]
      have h := hf _ _ (rel_product (show Rel x y x y by
        simpa using Rel.step (x:=x) (y:=y) [] []) (.same b))
      omega
end Mono
