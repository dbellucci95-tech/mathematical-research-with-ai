import MonoidPaper.Annihilator
/-! An additional unconditional base family, by a distinguished letter. -/
namespace Mono
set_option autoImplicit false
universe u
variable {A : Type u} {a : A} {w x y : List A}

def FaceInjective (x y : List A) :=
  ∀ c, EqLin (BasisRel x y) (Lin.bind (face x y) c) .zero → EqLin (BasisRel x y) c .zero

def modulesTwo (A : Type u) : Nat → Type u
| 0 => PUnit
| 1 => A
| 2 => PUnit
| _+3 => PEmpty
def boundaryTwo (x y : List A) :
    ∀ n : Nat, Basis A (modulesTwo A (n+1)) → Lin (Basis A (modulesTwo A n))
| 0 => delta
| 1 => face x y
| _+2 => fun v => nomatch v.2.1

theorem finite_two (h : Listed A) : ∀ n, Listed (modulesTwo A n)
| 0 | 2 => ⟨[PUnit.unit], by intro i; cases i; simp⟩
| 1 => h
| _+3 => ⟨[],fun i => nomatch i⟩

theorem resolution_two (h : Listed A) (inj : FaceInjective x y) : FreeInfinity x y := by
  refine ⟨modulesTwo A,finite_two h,aug,boundaryTwo x y,aug_map x y,?_,aug_surjective x y,
    vertex_exact x y,?_⟩
  · intro n
    match n with
    | 0 => exact delta_map x y
    | 1 => exact face_map x y
    | _+2 =>
      constructor
      · intro a
        exact nomatch a.2.1
      · intro s t a
        exact nomatch a.2.1
  · intro n c
    match n with
    | 0 => exact edge_exact x y c
    | n+1 =>
      constructor
      · intro z
        refine ⟨.zero,?_⟩
        cases n with
        | zero => exact fun g hg => (inj _ z g hg).symm
        | succ n => exact fun g _ => (eval_zero g c (fun a => nomatch a.2.1)).symm
      · rintro ⟨b,hb⟩ f hf
        have k := (show BiMap x y (boundaryTwo x y (n+1)) from by
          cases n with
          | zero => exact face_map _ _
          | succ n => exact ⟨(fun a => nomatch a.2.1),(fun _ _ a => nomatch a.2.1)⟩)
        rw [eval_bind,Lin.eval,← hb _ (fun i j r => k.1 i j r f hf),eval_bind]
        exact eval_zero _ b (fun a => nomatch a.2.1)

open scoped Classical in
noncomputable def letterTest (a : A) (g : Vert A → Int) (e : Edge A) : Int :=
  if e.2.1 = a then g (e.1,PUnit.unit,e.2.2) else 0

theorem letter_respects (a : A) (g : Vert A → Int) (hg : Respect (BasisRel x y) g) :
    Respect (BasisRel x y) (letterTest a g) := by
  intro i j h
  unfold letterTest
  rw [h.2.1,hg (i.1,PUnit.unit,i.2.2) (j.1,PUnit.unit,j.2.2) ⟨h.1,rfl,h.2.2⟩]

theorem path_missing (ne : a ∉ w) (g : Vert A → Int) (l t : List A) :
    (path l w t).eval (letterTest a g) = 0 := by
  induction w generalizing l with
  | nil => rfl
  | cons i w ih =>
    simp at ne
    rw [path,Lin.eval,ih ne.2,Lin.eval]
    simp [letterTest,Ne.symm ne.1]

theorem eliminable (h : Listed A) (ne : a ∉ w)
    (side : (x = [a] ∧ y = w) ∨ (x = w ∧ y = [a])) : FreeInfinity x y := by
  apply resolution_two h
  intro c hc g hg
  have k := hc _ (letter_respects a g hg)
  rw [eval_bind,Lin.eval] at k
  rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have eq (v : Vert A) : (face [a] y v).eval (letterTest a g) = g v := by
      rcases v with ⟨l,⟨⟩,t⟩
      rw [face,eval_sub,path_missing ne]
      simp [path,Lin.eval,letterTest]
    rw [funext eq] at k
    exact k
  · have eq (v : Vert A) : (face x [a] v).eval (letterTest a g) = 0 - g v := by
      rcases v with ⟨l,⟨⟩,t⟩
      rw [face,eval_sub,path_missing ne]
      simp [path,Lin.eval,letterTest]
    rw [funext eq,eval_diff,eval_zero _ _ (fun _ => rfl)] at k
    rw [Lin.eval]
    omega
end Mono
