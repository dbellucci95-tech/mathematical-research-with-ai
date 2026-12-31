import MonoEnvelope

/-! Principal ideals have explicit monoid coordinates, even for an arbitrary
seal and without restricting the number of ambient return letters. -/
noncomputable section
namespace Integral.Chart
open Mono Function
universe u

variable {A L : Type u} {r : List A} (f : L → Delta r) (p q : List L)

def full (f : L → Delta r) (p : List L) := r ++ expand (p.map f)
abbrev World := Presented (full f p) (full f q)
abbrev name : List A → World f p q := word (full f p) (full f q)

/-- Indices for the right-free left ideal. The stopped tail is taken modulo
the actual congruence by storing the element of the outer monoid. -/
def LI := {z : World f p q // ∃ l s, Initial r l ∧ Stop f s.reverse ∧
  z = name f p q (inContext l r [] s)}

/-- Indices for the left-free right ideal, with the opposite stopping condition. -/
def RI := {z : World f p q // ∃ l s, Terminal r l ∧ Stop f s ∧
  z = name f p q (inContext [] r l s)}

theorem start (r : List A) : Initial r [] := by
  intro a e
  have := e.length_le
  simp at this
  exact this

theorem finish (r : List A) : Terminal r [] := by
  intro a _ e
  simpa using e.eq_of_length_le (by simp)

theorem stops : Stop f [] := by simp [Stop]

def li : LI f p q := ⟨_,[],[],start r,stops f,rfl⟩
def ri : RI f p q := ⟨_,[],[],finish r,stops f,rfl⟩

instance : Nonempty (LI f p q) := ⟨li f p q⟩
instance : Nonempty (RI f p q) := ⟨ri f p q⟩

def sharp (v : List L) : List A := Classical.choose (expanded_returns (v.map f))

theorem sharp_eq (v : List L) : sharp f v ++ r = r ++ expand (v.map f) :=
  Classical.choose_spec (expanded_returns (v.map f))

def repr (t : Presented p q) : List L := (word_onto p q t).choose

theorem repr_word (t : Presented p q) : word p q (repr p q t) = t := (word_onto p q t).choose_spec

def lc (z : LI f p q × Presented p q) : World f p q :=
  z.1.val * name f p q (expand ((repr p q z.2).map f))

def rc (z : RI f p q × Presented p q) : World f p q :=
  name f p q (sharp f (repr p q z.2)) * z.1.val

theorem mulL (l : List A) (s : List (Delta r)) (v : List L) :
    name f p q (inContext l r [] s) * name f p q (expand (v.map f)) =
      name f p q (inContext l r [] (s ++ v.map f)) := by
  rw [← word_mul]
  simp [inContext,expand_append]

theorem mulR (l : List A) (s : List (Delta r)) (v : List L) :
    name f p q (sharp f v) * name f p q (inContext [] r l s) =
      name f p q (inContext [] r l (v.map f ++ s)) := by
  rw [← word_mul]
  simp only [inContext,List.nil_append,expand_append,← List.append_assoc,sharp_eq]

theorem left_word (i : LI f p q) (v : List L) :
    lc f p q (i,word p q v) = i.val * name f p q (expand (v.map f)) := by
  obtain ⟨l,s,_,_,e⟩ := i.property
  change i.val * name f p q _ = _
  rw [e,mulL,mulL]
  apply (word_eq _ _).mpr
  apply lift_relation
  exact rel_product (.same _) (rel_map f ((word_eq _ _).mp (repr_word p q _)))

theorem right_word (i : RI f p q) (v : List L) :
    rc f p q (i,word p q v) = name f p q (sharp f v) * i.val := by
  obtain ⟨l,s,_,_,e⟩ := i.property
  change name f p q _ * i.val = _
  rw [e,mulR,mulR]
  apply (word_eq _ _).mpr
  apply lift_relation
  exact rel_product (rel_map f ((word_eq _ _).mp (repr_word p q _))) (.same _)

theorem lc_inj (hf : OneToOne f) : Injective (lc f p q) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  obtain ⟨l,s,hl,hs,ei⟩ := i.property
  obtain ⟨m,t,hm,ht,ej⟩ := j.property
  change i.val * name f p q _ = j.val * name f p q _ at h
  rw [ei,ej,mulL,mulL,word_eq] at h
  obtain ⟨rfl,_,e⟩ := (presentation_coordinates hl hm (finish r) (finish r)).mp h
  obtain ⟨e,g⟩ := (back_iff hf hs ht).mp e
  apply Prod.ext
  · apply Subtype.ext
    exact ei.trans (((word_eq _ _).mpr (lift_relation e l [])).trans ej.symm)
  · exact (repr_word p q u).symm.trans (((word_eq _ _).mpr g).trans (repr_word p q v))

theorem rc_inj (hf : OneToOne f) : Injective (rc f p q) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  obtain ⟨l,s,hl,hs,ei⟩ := i.property
  obtain ⟨m,t,hm,ht,ej⟩ := j.property
  change name f p q _ * i.val = name f p q _ * j.val at h
  rw [ei,ej,mulR,mulR,word_eq] at h
  obtain ⟨_,rfl,e⟩ := (presentation_coordinates (start r) (start r) hl hm).mp h
  obtain ⟨g,e⟩ := (front_iff hf hs ht).mp e
  apply Prod.ext
  · apply Subtype.ext
    exact ei.trans (((word_eq _ _).mpr (lift_relation e [] l)).trans ej.symm)
  · exact (repr_word p q u).symm.trans (((word_eq _ _).mpr g).trans (repr_word p q v))

/-- Coverage of *all* principal ideal elements, including unused return letters. -/
theorem lc_hits (z : World f p q) :
    ∃ i t, z * name f p q r = lc f p q (i,t) := by
  obtain ⟨a,rfl⟩ := word_onto _ _ z
  obtain ⟨l,hl,s,e⟩ := initial_split r a
  obtain ⟨u,v,hv,h⟩ := front_exists f s.reverse
  have E : s = v.reverse ++ u.reverse.map f := by
    simpa using congrArg List.reverse h
  let i : LI f p q := ⟨_,l,v.reverse,hl,by simpa using hv,rfl⟩
  refine ⟨i,word p q u.reverse,?_⟩
  rw [left_word,← word_mul]
  change name f p q _ = name f p q (inContext l r [] v.reverse) * _
  rw [mulL,e,E]
  simp [inContext]

theorem rc_hits (z : World f p q) :
    ∃ i t, name f p q r * z = rc f p q (i,t) := by
  obtain ⟨a,rfl⟩ := word_onto _ _ z
  obtain ⟨l,hl,s,e⟩ := terminal_split r a
  obtain ⟨u,v,hv,h⟩ := front_exists f s
  let i : RI f p q := ⟨_,l,v,hl,hv,rfl⟩
  refine ⟨i,word p q u,?_⟩
  rw [right_word,← word_mul]
  change name f p q _ = _ * name f p q (inContext [] r l v)
  rw [mulR,e,h]
  simp [inContext]

theorem lc_mem (i : LI f p q) (t : Presented p q) :
    ∃ z, lc f p q (i,t) = z * name f p q r := by
  obtain ⟨l,s,_,_,ei⟩ := i.property
  obtain ⟨v,rfl⟩ := word_onto _ _ t
  rw [left_word,ei,mulL]
  obtain ⟨w,hw⟩ := expanded_returns (s ++ v.map f)
  refine ⟨name f p q (l++w),?_⟩
  rw [← word_mul]
  simp only [inContext,List.append_nil,List.append_assoc,hw]

theorem rc_mem (i : RI f p q) (t : Presented p q) :
    ∃ z, rc f p q (i,t) = name f p q r * z := by
  obtain ⟨l,s,_,_,ei⟩ := i.property
  obtain ⟨v,rfl⟩ := word_onto _ _ t
  rw [right_word,ei,mulR]
  refine ⟨name f p q (expand (v.map f ++ s) ++ l),?_⟩
  rw [← word_mul]
  simp [inContext]

theorem sharp_append (u v : List L) :
    sharp f (u ++ v) = sharp f u ++ sharp f v := by
  apply List.append_cancel_right (bs:=r)
  rw [sharp_eq,List.append_assoc,sharp_eq,← List.append_assoc,sharp_eq]
  simp [expand_append]
theorem lc_mul (i : LI f p q) (u : Presented p q) (v : List L) :
    lc f p q (i,u * word p q v) =
      lc f p q (i,u) * name f p q (expand (v.map f)) := by
  obtain ⟨w,rfl⟩ := word_onto _ _ u
  rw [← word_mul,left_word,left_word,List.map_append,expand_append,mul_assoc]
  rfl
theorem rc_mul (i : RI f p q) (u : Presented p q) (v : List L) :
    rc f p q (i,word p q v * u) =
      name f p q (sharp f v) * rc f p q (i,u) := by
  obtain ⟨w,rfl⟩ := word_onto _ _ u
  rw [← word_mul,right_word,right_word,sharp_append,← mul_assoc]
  rfl

end Integral.Chart
