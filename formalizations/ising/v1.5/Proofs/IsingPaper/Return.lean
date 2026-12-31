import IsingPaper.Classes
/-! Detect a uniquely labelled excursion into another diagonal class.
The return must be deterministic. Other outgoing rates need no sign condition. -/
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {L : List (X n)} {s : Scalars K} {A : Mat n K → Prop}
    {Q : Mat n K} {x y z : X n}

theorem excursion (t : Laws s) (l : StateList L) (c : Closed s L A)
    (one : A (diagonal s (fun _ => s.u))) (q : A Q)
    (edges : ∀ i j, i ≠ j → (Q i j ≠ s.z ↔ Adj i j))
    (h : Agree s A x y) (e : Adj x z) (ne : ¬ Agree s A x z)
    (unique : ∀ w, Adj x w → Agree s A z w → w = z)
    (back : ∀ i j k, Agree s A x i → Agree s A x j → Agree s A z k →
      Adj i k → Adj j k → i=j) : ∃ w, Adj y w ∧ Agree s A z w := by
  let B : Mat n K := fun i j => if Agree s A x i ∧ Agree s A z j then Q i j else s.z
  let C : Mat n K := fun i j => if Agree s A z i ∧ Agree s A x j then Q i j else s.z
  have mx := classMask t.toCoordinates l c one x
  have mz := classMask t.toCoordinates l c one z
  have b : A B := cutClasses s l c q mx mz
  have d : A C := cutClasses s l c q mz mx
  have supp (i k) (v : B i k ≠ s.z) : Agree s A x i ∧ Agree s A z k ∧ Adj i k := by
    unfold B at v
    split at v
    · rename_i p
      refine ⟨p.1,p.2,(edges _ _ ?_).mp v⟩
      rintro rfl; exact ne (p.1.trans p.2.symm)
    contradiction
  have supp' (k j) (v : C k j ≠ s.z) : Agree s A x j ∧ Adj j k := by
    unfold C at v
    split at v
    · rename_i p
      refine ⟨p.2,((edges _ _ ?_).mp v).symm⟩
      rintro rfl; exact ne (p.2.trans p.1.symm)
    contradiction
  let f := fun i => product s L B C i i
  have a : A (diagonal s f) := by
    refine Eq.mpr (congrArg A ?_) (c.2.2.2 _ _ b d)
    funext i j
    by_cases ij : i=j
    · subst j; simp [diagonal,f]
    rw [diagonal,if_neg ij]
    symm; apply sum_zero
    intro k _
    by_cases p : B i k = s.z
    · rw [p,s.zm]
    by_cases u : C k j = s.z
    · rw [u,s.mz]
    obtain ⟨hi,hk,ik⟩ := supp _ _ p
    obtain ⟨hj,jk⟩ := supp' _ _ u
    exact (ij (back i j k hi hj hk ik jk)).elim
  have nonzero : f x ≠ s.z := by
    unfold f product
    rw [sum_one _ l.1 (l.2 z) (fun k _ kz => by
      by_cases p : B x k = s.z
      · rw [p,s.zm]
      obtain ⟨_,hk,ex⟩ := supp _ _ p
      exact (kz (unique _ ex hk)).elim)]
    simp only [B,C,agreeRefl,and_self,if_true]
    exact productNe t ((edges _ _ e.ne).mpr e) ((edges _ _ e.symm.ne).mpr e.symm)
  apply Classical.byContradiction
  intro no
  apply nonzero
  rw [h f a]
  apply sum_zero
  intro k _
  by_cases p : B y k = s.z
  · rw [p,s.zm]
  obtain ⟨_,hk,ey⟩ := supp _ _ p
  exact (no ⟨k,ey,hk⟩).elim

end
end Ising
