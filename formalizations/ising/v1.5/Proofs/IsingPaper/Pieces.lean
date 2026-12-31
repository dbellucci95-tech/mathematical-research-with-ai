import IsingPaper.Classes
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {L : List (X n)} {s : Scalars K} {A : Mat n K → Prop}
    {M : Mat n K}

theorem distinctScalars (t : Laws s) : s.u ≠ s.z := by
  intro eq
  have aux (a : K) : a = s.z := by rw [←s.um a,eq,s.zm]
  have no := t.inject 0 1 ((aux _).trans (aux _).symm)
  contradiction

theorem classPieces (l : StateList L) (c : Closed s L A) (M : Mat n K)
    (blocks : ∀ x, A (fun i j => if Agree s A x i then M i j else s.z)) : A M := by
  have aux (r : List (X n)) (N : Mat n K)
      (g : ∀ x, A (fun i j => if Agree s A x i then N i j else s.z))
      (h : ∀ i j, i ∉ r → N i j = s.z) : A N := by
    induction r generalizing N with
    | nil =>
      refine Eq.mpr (congrArg A ?_) c.1
      funext i j; exact h i j (by simp)
    | cons x r ih =>
      let B := fun i j => if Agree s A x i then s.z else N i j
      have u : A B := by
        apply ih
        · intro y
          by_cases e : Agree s A x y
          · refine Eq.mpr (congrArg A ?_) c.1
            funext i j
            by_cases p : Agree s A y i
            · simp [B,p,e.trans p]
            simp [p]
          refine Eq.mpr (congrArg A ?_) (g y)
          funext i j
          by_cases p : Agree s A y i
          · have no : ¬Agree s A x i := fun d => e (d.trans p.symm)
            simp [B,p,no]
          simp [p]
        intro i j ne
        by_cases e : Agree s A x i
        · simp [B,e]
        have ix : i ≠ x := by rintro rfl; exact e (agreeRefl s A _)
        simp [B,e,h i j (by simp [ix,ne])]
      refine Eq.mpr (congrArg A ?_) (c.2.1 _ _ (g x) u)
      funext i j; by_cases e : Agree s A x i <;> simp [e,B,s.az,s.za]
  exact aux L M blocks (fun i _ ne => (ne (l.2 i)).elim)

theorem classFunction (t : Laws s) (l : StateList L) (c : Closed s L A)
    (o : A (diagonal s (fun _ => s.u))) (f : Vec n K)
    (h : ∀ x y, Agree s A x y → f x = f y) : A (diagonal s f) := by
  apply classPieces l c
  intro x
  refine Eq.mpr (congrArg A ?_) (c.2.2.1 (f x) _ (classMask t.toCoordinates l c o x))
  funext i j
  by_cases e : Agree s A x i
  · by_cases d : i=j
    · subst j; simp [mask,diagonal,e,h x i e,s.mu]
    simp [mask,diagonal,d,s.mz]
  simp [mask,diagonal,e,s.mz]

end
end Ising
