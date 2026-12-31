import MonoidPaper.Comparison
/-! Freeness of the large monoid over the small one on each side.
    The alphabet map is any injection, even when either side is empty. -/
namespace Mono
set_option autoImplicit false
universe u
variable {B D : Type u} {f : B → D} {x y a b : List B} {s t : List D}

def OneToOne (f : B → D) := ∀ i j, f i = f j → i = j
def Stop (f : B → D) (s : List D) := ∀ i t, s ≠ f i :: t

theorem front_exists (f : B → D) (w : List D) :
    ∃ a : List B, ∃ t, Stop f t ∧ w = a.map f ++ t := by
  induction w with
  | nil => exact ⟨[],[],by simp [Stop],rfl⟩
  | cons i w ih =>
    by_cases h : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := h
      obtain ⟨a,t,g,e⟩ := ih
      exact ⟨j::a,t,g,by simp [e]⟩
    · refine ⟨[],i::w,?_,rfl⟩
      intro j t k
      exact h ⟨j,(List.cons.inj k).1.symm⟩

theorem front_unique (inj : OneToOne f) (hs : Stop f s) (ht : Stop f t)
    (e : a.map f ++ s = b.map f ++ t) : a = b ∧ s = t := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,e⟩
    | cons i b => exact False.elim (hs i _ e)
  | cons i a ih =>
    cases b with
    | nil => exact False.elim (ht i _ e.symm)
    | cons j b =>
      obtain ⟨g,k⟩ := List.cons.inj e
      obtain ⟨rfl,rfl⟩ := ih k
      rw [inj i j g]
      exact ⟨rfl,rfl⟩

theorem stop_extend (h : Stop f s) (ne : s ≠ []) (t : List D) : Stop f (s ++ t) := by
  cases s with
  | nil => contradiction
  | cons i s =>
    intro j v k
    exact h j s (by rw [(List.cons.inj k).1])

theorem rel_map (f : B → D) (h : Rel x y a b) :
    Rel (x.map f) (y.map f) (a.map f) (b.map f) := by
  induction h with
  | same => exact .same _
  | step => rw [List.map_append,List.map_append,List.map_append,List.map_append]; exact .step _ _
  | flip _ ih => exact .flip ih
  | chain _ _ ih ih' => exact .chain ih ih'

theorem front_decompose (inj : OneToOne f) {u v : List D}
    (h : Rel (x.map f) (y.map f) u v) :
    ∃ a b : List B, ∃ s t, Stop f s ∧ Stop f t ∧ u = a.map f ++ s ∧ v = b.map f ++ t ∧
      Rel x y a b ∧ Rel (x.map f) (y.map f) s t := by
  induction h with
  | same w =>
    obtain ⟨a,t,g,e⟩ := front_exists f w
    exact ⟨a,a,t,t,g,g,e,e,.same _,.same _⟩
  | step l q =>
    obtain ⟨a,t,g,e⟩ := front_exists f l
    by_cases z : t = []
    · obtain ⟨b,s,k,m⟩ := front_exists f q
      refine ⟨a++x++b,a++y++b,s,s,k,k,?_,?_,.step _ _,.same _⟩ <;>
        simp [e,z,m,List.append_assoc]
    · refine ⟨a,a,t++x.map f++q,t++y.map f++q,?_,?_,?_,?_,.same _,.step _ _⟩
      · rw [List.append_assoc]; exact stop_extend g z _
      · rw [List.append_assoc]; exact stop_extend g z _
      · simp [e,List.append_assoc]
      · simp [e,List.append_assoc]
  | flip _ ih =>
    obtain ⟨a,b,s,t,g,k,e,m,h1,h2⟩ := ih
    exact ⟨b,a,t,s,k,g,m,e,.flip h1,.flip h2⟩
  | chain _ _ ih ih' =>
    obtain ⟨a,b,s,t,g,k,e,m,h1,h2⟩ := ih
    obtain ⟨c,d,u,v,j,l,q,n,h3,h4⟩ := ih'
    obtain ⟨rfl,rfl⟩ := front_unique inj k j (m.symm.trans q)
    exact ⟨a,d,s,v,g,l,e,n,.chain h1 h3,.chain h2 h4⟩

theorem front_iff (inj : OneToOne f) (hs : Stop f s) (ht : Stop f t) :
    Rel (x.map f) (y.map f) (a.map f ++ s) (b.map f ++ t) ↔
      Rel x y a b ∧ Rel (x.map f) (y.map f) s t := by
  constructor
  · intro h
    obtain ⟨c,d,u,v,g,k,e,m,h1,h2⟩ := front_decompose inj h
    obtain ⟨rfl,rfl⟩ := front_unique inj hs g e
    obtain ⟨rfl,rfl⟩ := front_unique inj ht k m
    exact ⟨h1,h2⟩
  · rintro ⟨h,k⟩
    exact rel_product (rel_map f h) k

theorem rel_rev (h : Rel x y a b) : Rel x.reverse y.reverse a.reverse b.reverse := by
  induction h with
  | same => exact .same _
  | step l t =>
    simpa [List.append_assoc] using
      Rel.step (x:=x.reverse) (y:=y.reverse) t.reverse l.reverse
  | flip _ ih => exact .flip ih
  | chain _ _ ih ih' => exact .chain ih ih'

theorem rev_iff : Rel x.reverse y.reverse a.reverse b.reverse ↔ Rel x y a b :=
  ⟨fun h => by simpa using rel_rev h,rel_rev⟩

theorem back_iff (inj : OneToOne f) (hs : Stop f s.reverse) (ht : Stop f t.reverse) :
    Rel (x.map f) (y.map f) (s ++ a.map f) (t ++ b.map f) ↔
      Rel (x.map f) (y.map f) s t ∧ Rel x y a b := by
  rw [← rev_iff,List.reverse_append,List.reverse_append,← List.map_reverse,
    ← List.map_reverse,← List.map_reverse,← List.map_reverse,front_iff inj hs ht,
    rev_iff,List.map_reverse,List.map_reverse,rev_iff,and_comm]
end Mono
