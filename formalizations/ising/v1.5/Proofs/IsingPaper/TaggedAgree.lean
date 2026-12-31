import IsingPaper.Tagged
import IsingPaper.Pieces
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {L : List (X n)} {s : Scalars K} {A : Mat n K → Prop}
    {D : Mat n K} {obs : X n → Int} {i j : Fin n} {diagRate rate : Bool → Int → K}
    {x y : X n}

@[simp] theorem toggleAt (i : Fin n) (x : X n) : toggle i x i = !(x i) := by simp [toggle]
@[simp] theorem toggleTwice (i : Fin n) (x : X n) : toggle i (toggle i x) = x := by
  funext k
  by_cases e : k=i <;> simp [toggle,e]

theorem Agree.observed (t : Laws s) (h : Agree s A x y) (levels : ∀ a, A (level s obs a)) :
    obs x = obs y := by
  have e := h _ (levels (obs x))
  by_cases d : obs y = obs x
  · exact d.symm
  simp [d,distinctScalars t] at e

theorem Tagged.different (r : Tagged s A obs i j D diagRate rate) (t : Laws s) (x : X n) :
    ¬ Agree s A x (toggle i x) := by
  intro h
  have eq := h.observed t r.levels
  rw [r.change] at eq
  cases e : x i <;> simp [sign,e] at eq <;> omega

theorem Tagged.diagTest (r : Tagged s A obs i j D diagRate rate)
    (t : Laws s) (l : StateList L) (c : Closed s L A) (o : A (diagonal s (fun _ => s.u)))
    (h : Agree s A x y) : D x x = D y y := by
  have mx := classMask t.toCoordinates l c o x
  let f := fun u => if Agree s A x u then D u u else s.z
  have a : A (diagonal s f) := by
    refine Eq.mpr (congrArg A ?_) (cutClasses s l c r.generator mx mx)
    funext u v
    by_cases e : u=v
    · subst v; simp [diagonal,f]
    by_cases b : Agree s A x u ∧ Agree s A x v
    · have ne : v ≠ toggle i u := by
        rintro rfl; exact r.different t _ (b.1.symm.trans b.2)
      simp [diagonal,e,b.1,b.2,r.support u v (Ne.symm e) ne]
    simp only [diagonal,if_neg e,if_neg b]
  simpa only [f,if_pos h,agreeRefl,if_true] using h f a

theorem Tagged.flipTest (r : Tagged s A obs i j D diagRate rate)
    (t : Laws s) (l : StateList L) (c : Closed s L A) (o : A (diagonal s (fun _ => s.u)))
    (h : Agree s A x y) : Agree s A (toggle i x) (toggle i y) := by
  let z := toggle i x
  let B : Mat n K := fun u v => if Agree s A x u ∧ Agree s A z v then D u v else s.z
  let C : Mat n K := fun u v => if Agree s A z u ∧ Agree s A x v then D u v else s.z
  have mx := classMask t.toCoordinates l c o x
  have mz := classMask t.toCoordinates l c o z
  have b : A B := cutClasses s l c r.generator mx mz
  have d : A C := cutClasses s l c r.generator mz mx
  have supp (u v) (a : B u v ≠ s.z) : v = toggle i u ∧ Agree s A z v := by
    unfold B at a; split at a
    · rename_i p
      refine ⟨?_,p.2⟩
      have ne : v ≠ u := by rintro rfl; exact r.different t x (p.1.trans p.2.symm)
      exact Classical.byContradiction fun no => a (r.support u v ne no)
    contradiction
  have supp' (u v) (a : C u v ≠ s.z) : v = toggle i u := by
    unfold C at a; split at a
    · rename_i p
      have ne : v ≠ u := by rintro rfl; exact r.different t x (p.2.trans p.1.symm)
      exact Classical.byContradiction fun no => a (r.support u v ne no)
    contradiction
  let f := fun u => product s L B C u u
  have diag : A (diagonal s f) := by
    refine Eq.mpr (congrArg A ?_) (c.2.2.2 _ _ b d)
    funext u v
    by_cases e : u=v
    · subst v; simp [diagonal,f]
    rw [diagonal,if_neg e]
    symm; apply sum_zero
    intro k _
    by_cases a : B u k = s.z
    · rw [a,s.zm]
    by_cases g : C k v = s.z
    · rw [g,s.mz]
    exact (e (by rw [supp' _ _ g,(supp _ _ a).1,toggleTwice])).elim
  have eval (u) : f u = s.mul (B u (toggle i u)) (C (toggle i u) u) := by
    refine sum_one _ l.1 (l.2 (toggle i u)) ?_
    intro k _ ne
    have zero := Classical.byContradiction fun no => ne (supp _ _ no).1
    rw [zero,s.zm]
  have active : f x ≠ s.z := by
    rw [eval]
    simp only [B,C,z,agreeRefl,and_self,if_true]
    exact productNe t (r.active _) (by simpa using r.active (toggle i x))
  have a : B y (toggle i y) ≠ s.z := by
    intro eq; apply active; rw [h _ diag,eval,eq,s.zm]
  exact (supp _ _ a).2

end
end Ising
