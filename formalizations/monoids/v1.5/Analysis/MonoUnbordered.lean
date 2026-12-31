import MonoidPaper.Elimination
/-! A direct integral proof via potentials for a terminating unbordered rule. -/
namespace Mono.NoOverlap
universe u
variable {A : Type u} {x y : List A}

def Decreases (x y : List A) (μ : List A → Nat) :=
  ∀ l r, μ (l ++ y ++ r) < μ (l ++ x ++ r)

theorem disjoint (h : Unbordered x) {r s p : List A}
    (e : x ++ r = p ++ (x ++ s)) (np : p ≠ []) :
    ∃ t, p = x ++ t ∧ r = t ++ (x ++ s) := by
  rcases List.append_eq_append_iff.mp e with k | ⟨z,hz,he⟩
  · exact k
  by_cases zn : z = []
  · subst z
    simp only [List.append_nil,List.nil_append] at hz he
    exact ⟨[],by simp [hz],by simp [he]⟩
  have q : z <+: x := by
    rcases List.prefix_or_prefix_of_prefix (show z <+: x ++ s from ⟨r,he.symm⟩)
        (List.prefix_append x s) with h' | h'
    · exact h'
    · have a := h'.length_le
      have b := congrArg List.length hz
      rw [List.length_append] at b
      have c : 0 < p.length := List.length_pos_iff.mpr np
      omega
  have H := h z ⟨zn,q,⟨p,hz.symm⟩⟩
  have b := congrArg List.length hz
  rw [List.length_append] at b
  have c : 0 < p.length := List.length_pos_iff.mpr np
  omega

variable {μ : List A → Nat} (d : Decreases x y μ) (g : Vert A → Int)
open scoped Classical in
noncomputable def charge (d : Decreases x y μ) (g : Vert A → Int) (w : List A) : Int :=
  if h : ∃ q : List A × List A, w = q.1 ++ x ++ q.2 then
    charge d g (h.choose.1 ++ y ++ h.choose.2) + g (h.choose.1,PUnit.unit,h.choose.2)
  else 0
termination_by μ w
decreasing_by exact lt_of_lt_of_eq (d _ _) (congrArg μ h.choose_spec.symm)

include d in
theorem local_diamond (h : Unbordered x) (hg : Respect (BasisRel x y) g)
    (w : List A) (ih : ∀ l r, μ (l ++ x ++ r) < μ w →
       charge d g (l ++ x ++ r) = charge d g (l ++ y ++ r) + g (l,PUnit.unit,r))
    (l r p s : List A) (e : w = l ++ x ++ r) (f : w = (l ++ p) ++ x ++ s) :
    charge d g (l ++ y ++ r) + g (l,PUnit.unit,r) =
    charge d g (l ++ p ++ y ++ s) + g (l ++ p,PUnit.unit,s) := by
  have t := e.symm.trans f
  simp only [List.append_assoc] at t
  have q := List.append_cancel_left t
  by_cases np : p = []
  · subst p
    have rs := List.append_cancel_left (by simpa using q : x ++ r = x ++ s)
    simp [rs]
  obtain ⟨z,rfl,rfl⟩ := disjoint h q np
  have a := ih (l ++ y ++ z) s (by
    rw [e]
    simpa only [List.append_assoc] using d l (z ++ (x ++ s)))
  have b := ih l (z ++ (y ++ s)) (by
    rw [f]
    simpa only [List.append_assoc] using d (l ++ (x ++ z)) s)
  have c := hg (l ++ x ++ z,PUnit.unit,s) (l ++ y ++ z,PUnit.unit,s)
    ⟨.step _ _,rfl,.same _⟩
  have k := hg (l,PUnit.unit,z ++ (x ++ s)) (l,PUnit.unit,z ++ (y ++ s))
    ⟨.same _,rfl,by simpa only [List.append_assoc] using Rel.step (x:=x) (y:=y) z s⟩
  simp only [List.append_assoc] at a b c ⊢
  omega

include d in
theorem charge_step (h : Unbordered x) (hg : Respect (BasisRel x y) g) (l r : List A) :
    charge d g (l ++ x ++ r) = charge d g (l ++ y ++ r) + g (l,PUnit.unit,r) := by
  suffices ∀ n : Nat, ∀ l r, μ (l ++ x ++ r) = n →
      charge d g (l ++ x ++ r) = charge d g (l ++ y ++ r) + g (l,PUnit.unit,r) from
    this _ _ _ rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l r e
    let w := l ++ x ++ r
    have k : ∃ q : List A × List A, w = q.1 ++ x ++ q.2 := ⟨(l,r),rfl⟩
    have recu := fun l' r' (z : μ (l' ++ x ++ r') < μ w) =>
      ih _ (lt_of_lt_of_eq z e) l' r' rfl
    change charge d g w = _
    rw [charge, dif_pos k]
    have z := k.choose_spec
    generalize k.choose = q at z ⊢
    obtain ⟨p,s⟩ := q
    change w = p ++ x ++ s at z
    have u : l <+: w := ⟨x ++ r, (List.append_assoc _ _ _).symm⟩
    have v : p <+: w := ⟨x ++ s, by rw [z,List.append_assoc]⟩
    rcases List.prefix_or_prefix_of_prefix u v with ⟨a,rfl⟩|⟨a,b⟩
    · exact (local_diamond d g h hg w recu l r a s rfl z).symm
    · have f := local_diamond d g h hg w recu p s a r z (by rw [b])
      rw [b] at f
      exact f

def Integrates (x y : List A) :=
  ∀ g : Vert A → Int, Respect (BasisRel x y) g →
    ∃ f : List A → Int, ∀ l r, f (l ++ x ++ r) - f (l ++ y ++ r) = g (l,PUnit.unit,r)

theorem interchange {a b c e : List A} {f : List A → Int}
    (hg : Respect (BasisRel x y) g)
    (df : ∀ l r, f (l ++ x ++ r) - f (l ++ y ++ r) = g (l,PUnit.unit,r))
    (h : Rel x y a c) (k : Rel x y b e) :
    f (a ++ b) - f (a ++ e) = f (c ++ b) - f (c ++ e) := by
  induction k with
  | same => omega
  | flip _ ih => omega
  | chain _ _ ih ih' => omega
  | step l r =>
    have u := df (a ++ l) r
    have v := df (c ++ l) r
    have w := hg (a ++ l,PUnit.unit,r) (c ++ l,PUnit.unit,r)
      ⟨rel_product h (.same _),rfl,.same _⟩
    simp only [List.append_assoc] at u v ⊢
    omega

theorem kills {f : List A → Int}
    (hg : Respect (BasisRel x y) g)
    (df : ∀ l r, f (l ++ x ++ r) - f (l ++ y ++ r) = g (l,PUnit.unit,r))
    {z} (s : Square x y z) : z.eval f = 0 := by
  induction s with
  | zero => rfl
  | product h k =>
    rw [eval_rect]
    rw [interchange g hg df h k,Int.sub_self]
  | add _ _ p q => rw [Lin.eval,p,q,Int.add_zero]
  | neg _ p => rw [Lin.eval,p,Int.neg_zero]
  | eqv _ e p => exact (e f (by intro i j h; rw [h])).symm.trans p

theorem injective (k : Integrates x y) : FaceInjective x y := by
  intro c hc g hg
  obtain ⟨f,df⟩ := k g hg
  have e := kills g hg df ((face_kernel x y c).mp hc)
  have m : (fun v => (generator x y v).eval f) = g := by
    funext v
    rcases v with ⟨l,⟨⟩,r⟩
    exact df l r
  rw [eval_bind,m] at e
  exact e

theorem swapped {u v : List A} (h : Rel x y u v) : Rel y x u v := by
  induction h with
  | same => exact .same _
  | step => exact .flip (.step _ _)
  | flip _ p => exact .flip p
  | chain _ _ p q => exact .chain p q

theorem reverse_rule (k : Integrates x y) : Integrates y x := by
  intro g hg
  obtain ⟨f,h⟩ := k g (fun i j r => hg i j ⟨swapped r.1,r.2.1,swapped r.2.2⟩)
  exact ⟨fun w => -f w,by intro l r; dsimp only; have := h l r; omega⟩

theorem integrate (h : Unbordered x) (dec : Decreases x y μ) : Integrates x y := by
  intro g hg
  exact ⟨charge dec g,fun l r => by rw [charge_step dec g h hg]; omega⟩

theorem shorter (h : Unbordered x) (len : y.length < x.length) : Integrates x y :=
  integrate (μ:=List.length) h (by intro l r; simp only [List.length_append]; omega)

theorem unbordered_special (ha : Listed A) (h : Unbordered x) (ne : x ≠ []) :
    FreeInfinity x [] ∧ FreeInfinity [] x := by
  have p := shorter (y:=[]) h (List.length_pos_iff.mpr ne)
  exact ⟨resolution_two ha (injective p),resolution_two ha (injective (reverse_rule p))⟩
end Mono.NoOverlap
