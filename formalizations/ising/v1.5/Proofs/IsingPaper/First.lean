import IsingPaper.TaggedAgree
import IsingPaper.Pairs
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {L : List (X n)} {s : Scalars K} {A : Mat n K → Prop}
    {D : Mat n K} {obs : X n → Int} {i j : Fin n} {diagRate rate : Bool → Int → K}
    {x y : X n}

theorem Tagged.localReadout (r : Tagged s A obs i j D diagRate rate)
    (t : Laws s) (l : StateList L) (c : Closed s L A) (o : A (diagonal s (fun _ => s.u)))
    (h : Agree s A x y) : x i = y i ∧ plus x j = plus y j := by
  have g := r.flipTest t l c o h
  have h1 := h.observed t r.levels
  have h2 := g.observed t r.levels
  rw [r.change,r.change] at h2
  have e : x i = y i := by
    cases ex : x i <;> cases ey : y i <;> simp [sign,ex,ey] at h2 ⊢ <;> omega
  have u : i ≠ j := by
    intro eq
    have d := r.center
    rw [eq] at d
    exact r.neighbors.notFixed d.symm
  have v : i ≠ rev j := by
    intro eq; apply u; rw [←r.center,eq,rev_rev]
  have z (x : X n) : plus (toggle i x) j = plus x j := by
    simp [plus,toggle,Ne.symm u,Ne.symm v]
  refine ⟨e,r.identify x y (y i) ?_ ?_⟩
  · simpa only [r.diagonalEntry,e] using r.diagTest t l c o h
  simpa only [r.diagonalEntry,toggleAt,z,e] using r.diagTest t l c o g

theorem taggedGoal : TaggedGoal := by
  intro n K s t L l A c o obs i j D diagRate rate r
  refine ⟨classFunction t l c o _ ?_,classFunction t l c o _ ?_,?_⟩
  · intro x y h
    exact congrArg (fun b => t.value (sign b)) (r.localReadout t l c o h).1
  · intro x y h
    exact congrArg t.value (r.localReadout t l c o h).2
  apply classPieces l c
  intro x
  have mx := classMask t.toCoordinates l c o x
  have my := classMask t.toCoordinates l c o (toggle i x)
  obtain ⟨a,ha⟩ := s.inv _ (r.active x)
  refine Eq.mpr (congrArg A ?_) (c.2.2.1 a _ (cutClasses s l c r.generator mx my))
  funext u v
  by_cases b : Agree s A x u
  · by_cases d : v = toggle i u
    · subst v
      obtain ⟨p,q⟩ := r.localReadout t l c o b
      have eq : D u (toggle i u) = D x (toggle i x) := by rw [r.flipEntry,r.flipEntry,p,q]
      simp [flipMatrix,b,r.flipTest t l c o b,eq,ha]
    by_cases g : Agree s A (toggle i x) v
    · have ne : v ≠ u := by rintro rfl; exact r.different t x (b.trans g.symm)
      simp [flipMatrix,b,g,d,r.support u v ne d,s.mz]
    simp [flipMatrix,b,g,d,s.mz]
  simp [b,s.mz]

end
end Ising
