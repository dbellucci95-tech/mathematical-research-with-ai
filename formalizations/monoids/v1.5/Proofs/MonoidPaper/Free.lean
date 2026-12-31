import MonoidPaper.Compression
namespace Mono
set_option autoImplicit false
universe u
variable {A B C : Type u}

theorem eval_bind (f : A → Lin B) (g : B → Int) (z : Lin A) :
    (z.bind f).eval g = z.eval (fun a => (f a).eval g) := by
  induction z <;> simp_all [Lin.bind,Lin.eval]

theorem eval_zero (g : A → Int) (z : Lin A) (h : ∀ a, g a = 0) : z.eval g = 0 := by
  induction z <;> simp_all [Lin.eval]

theorem eval_diff (f g : A → Int) (z : Lin A) :
    z.eval (fun a => f a - g a) = z.eval f - z.eval g := by
  induction z <;> simp_all [Lin.eval] <;> omega

theorem rel_free {x p q : List A} (h : Rel x x p q) : p = q := by
  induction h with
  | same => rfl
  | step => rfl
  | flip _ ih => exact ih.symm
  | chain _ _ ih ih' => exact ih.trans ih'

theorem basis_free {x : List A} {p q : Basis A B} (h : BasisRel x x p q) : p = q :=
  Prod.ext (rel_free h.1) (Prod.ext h.2.1 (rel_free h.2.2))

theorem test_free {x : List A} (f : Basis A B → Int) : Respect (BasisRel x x) f :=
  fun _ _ h => congrArg f (basis_free h)

/-- The path over a word has vertices its cuts and edges its marked letters. -/
abbrev Vert (A : Type u) := Basis A PUnit
abbrev Edge (A : Type u) := Basis A A

def aug (a : Vert A) : Lin (List A) := .gen (a.1 ++ a.2.2)
def split (w : List A) : Lin (Vert A) := .gen ([],PUnit.unit,w)
def delta (a : Edge A) : Lin (Vert A) :=
  .add (.gen (a.1 ++ [a.2.1],PUnit.unit,a.2.2))
       (.neg (.gen (a.1,PUnit.unit,a.2.1 :: a.2.2)))

theorem aug_is_map (x : List A) : AugMap x x aug := by
  constructor
  · intro a b h f _
    rw [basis_free h]
  · intro s t a f _
    simp [Lin.eval,Lin.bind,act,aug]

theorem delta_is_map (x : List A) : BiMap x x delta := by
  constructor
  · intro a b h f _
    rw [basis_free h]
  · intro s t a f _
    simp [Lin.eval,Lin.bind,act,action,delta]

theorem aug_onto (x : List A) (v : Lin (List A)) :
    ∃ c, EqLin (Rel x x) (Lin.bind aug c) v := by
  refine ⟨v.bind split,?_⟩
  intro f _
  rw [eval_bind,eval_bind]
  simp [split,Lin.eval,aug]

/-- Path from a fixed cut to a cut further right. -/
def path (p : List A) : List A → List A → Lin (Edge A)
| [],_ => .zero
| a :: l,r => .add (.gen (p,a,l ++ r)) (path (p ++ [a]) l r)

theorem path_step (p l : List A) (a : A) (r : List A) (f : Edge A → Int) :
    (path p (l ++ [a]) r).eval f = (path p l (a::r)).eval f + f (p ++ l,a,r) := by
  induction l generalizing p with
  | nil => simp [path,Lin.eval]
  | cons b l ih =>
    simp only [List.cons_append,path,Lin.eval,ih,List.append_assoc,List.nil_append,List.singleton_append,Int.add_assoc]

theorem path_telescope (p l r : List A) (f : Vert A → Int) :
    (path p l r).eval (fun e => (delta e).eval f) =
     f (p ++ l,PUnit.unit,r) - f (p,PUnit.unit,l ++ r) := by
  induction l generalizing p with
  | nil => simp [path,Lin.eval]
  | cons a l ih =>
    rw [path,Lin.eval,ih]
    simp only [Lin.eval,delta,List.cons_append,List.append_assoc,List.nil_append,List.singleton_append]
    omega

def sectionPath (v : Vert A) : Lin (Edge A) := path [] v.1 v.2.2
def potential (f : Edge A → Int) (v : Vert A) := (sectionPath v).eval f

theorem potential_diff (f : Edge A → Int) (e : Edge A) : (delta e).eval (potential f) = f e := by
  rcases e with ⟨l,a,r⟩
  simp only [delta,Lin.eval,potential,sectionPath,path_step,List.nil_append]
  omega

theorem delta_injective (x : List A) (b c : Lin (Edge A))
    (h : EqLin (BasisRel x x) (b.bind delta) (c.bind delta)) :
    EqLin (BasisRel x x) b c := by
  intro f _
  specialize h (potential f) (test_free _)
  rw [eval_bind,eval_bind] at h
  simpa only [potential_diff] using h

theorem exact_at_vertex (x : List A) (c : Lin (Vert A)) :
    EqLin (Rel x x) (c.bind aug) .zero ↔
      ∃ b, EqLin (BasisRel x x) (Lin.bind delta b) c := by
  constructor
  · intro h
    refine ⟨c.bind sectionPath,?_⟩
    intro f _
    let g : List A → Int := fun w => f ([],PUnit.unit,w)
    have z := h g (fun _ _ h => congrArg g (rel_free h))
    rw [eval_bind,Lin.eval] at z
    rw [eval_bind,eval_bind]
    have eq (a : Vert A) : (sectionPath a).eval (fun e => (delta e).eval f) =
        f a - (aug a).eval g := by
      rcases a with ⟨l,⟨⟩,r⟩
      simp only [sectionPath,path_telescope,List.nil_append,aug,g,Lin.eval]
    simp only [eq]
    rw [eval_diff f (fun a => (aug a).eval g),z,Int.sub_zero]
  · rintro ⟨b,h⟩ f _
    rw [eval_bind,Lin.eval,← h _ (test_free _),eval_bind]
    exact eval_zero _ b (by intro a; simp [delta,Lin.eval,aug]; omega)

def modules (A : Type u) : Nat → Type u
| 0 => PUnit
| 1 => A
| _+2 => PEmpty
def boundary (A : Type u) : ∀ n : Nat, Basis A (modules A (n+1)) → Lin (Basis A (modules A n))
| 0 => delta
| _+1 => fun v => nomatch v.2.1

theorem finite_modules (h : Listed A) : ∀ n, Listed (modules A n)
| 0 => ⟨[PUnit.unit], by intro i; cases i; simp⟩
| 1 => h
| _+2 => ⟨[],fun i => nomatch i⟩

theorem free_resolution : FreeCase.{u} (@FreeInfinity) := by
  intro A h x
  refine ⟨modules A,finite_modules h,aug,boundary A,aug_is_map x,?_,aug_onto x,exact_at_vertex x,?_⟩
  · intro n
    cases n with
    | zero => exact delta_is_map x
    | succ n =>
      constructor
      · intro a
        exact nomatch a.2.1
      · intro s t a
        exact nomatch a.2.1
  · intro n c
    constructor
    · intro z
      refine ⟨.zero,?_⟩
      cases n with
      | zero => exact delta_injective x _ _ (fun f hf => (z f hf).symm)
      | succ n => exact fun f _ => (eval_zero f c (fun a => nomatch a.2.1)).symm
    · rintro ⟨b,hb⟩ f _
      rw [eval_bind,Lin.eval,← hb _ (test_free _),eval_bind]
      exact eval_zero _ b (fun a => nomatch a.2.1)

theorem conditional_main (sp : SpecialCase.{u} (@FreeInfinity))
    (inc : IrreducibleCase.{u} (@FreeInfinity))
    (tr : ShortTransfer.{u} (@FreeInfinity)) : Goal.{u} :=
  induction_principle (@FreeInfinity) free_resolution sp inc tr
end Mono
