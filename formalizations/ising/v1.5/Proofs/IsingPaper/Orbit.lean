import IsingPaper.Definitions
namespace Ising
set_option autoImplicit false
variable {n : Nat} {x y : X n} {i j : Fin n}

@[simp] theorem rev_rev (a : Fin n) : rev (rev a) = a := by
  apply Fin.ext
  simp only [rev]
  split <;> split <;> omega
@[simp] theorem refl_refl (a : X n) : reflect (reflect a) = a := by
  funext i
  simp [reflect]

theorem rev_inj (h : rev i = rev j) : i = j := by
  simpa using congrArg rev h

theorem rev_classify (i : Fin n) : rev i = i ∨ Arm i ∨ Arm (rev i) := by
  by_cases h : rev i = i
  · exact .inl h
  have t : (rev i).val ≠ i.val := mt Fin.ext h
  right
  simp only [rev,Arm] at *
  split at t <;> split <;> omega

theorem pair_reflect (x : X n) (i : Fin n) : plus (reflect x) i = plus x i := by
  simp [plus,reflect,Int.add_comm]
theorem corr_reflect (x : X n) (i j : Fin n) :
    corr (reflect x) i j = corr x i j := by simp [corr,reflect,Int.add_comm]

private theorem orientation (a b c d : Bool) (h : sign a + sign b = sign c + sign d) :
    a = c ∧ b = d ∨ b = c ∧ a = d := by
  revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem anchored (h : SameData x y) (hi : Arm i) (mix : x i ≠ x (rev i))
    (eq : x i = y i) : y = x := by
  have anchor : x (rev i) = y (rev i) := by
    rcases orientation _ _ _ _ (h.2.1 i hi) with k|k
    · exact k.2
    exact (mix (eq.trans k.1.symm)).elim
  have onarm (j : Fin n) (hj : Arm j) : x j = y j ∧ x (rev j) = y (rev j) := by
    by_cases ij : i = j
    · subst j; exact ⟨eq,anchor⟩
    have q : corr x i j = corr y i j := by
      by_cases lt : i.val < j.val
      · exact h.2.2 i j hi hj lt
      have l := h.2.2 j i hj hi (by omega)
      simpa only [corr,Int.mul_comm] using l
    unfold corr at q
    rw [← eq,← anchor] at q
    have p := h.2.1 j hj
    unfold plus at p
    revert p q mix
    generalize x i = a; generalize x (rev i) = b; generalize x j = c
    generalize x (rev j) = d; generalize y j = e; generalize y (rev j) = f
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  funext k
  rcases rev_classify k with f|g|g
  · exact (h.1 k f).symm
  · exact (onarm k g).1.symm
  · simpa using (onarm (rev k) g).2.symm

theorem separation : Separation := by
  intro n x y
  constructor
  · intro h
    by_cases m : ∃ i, Arm i ∧ x i ≠ x (rev i)
    · obtain ⟨i,hi,mi⟩ := m
      rcases orientation _ _ _ _ (h.2.1 i hi) with k|k
      · exact .inl (anchored h hi mi k.1)
      right
      have t : SameData (reflect x) y :=
        ⟨fun j hj => by simpa [reflect,hj] using h.1 j hj,
         fun j hj => (pair_reflect x j).trans (h.2.1 j hj),
         fun a b ha hb lt => (corr_reflect x a b).trans (h.2.2 a b ha hb lt)⟩
      exact anchored t hi (by simpa [reflect] using Ne.symm mi) k.1
    have a (i) (hi : Arm i) : x i = y i ∧ x (rev i) = y (rev i) := by
      have e : x i = x (rev i) := Classical.byContradiction fun ne => m ⟨i,hi,ne⟩
      rcases orientation _ _ _ _ (h.2.1 i hi) with k|k
      · exact k
      exact ⟨e.trans k.1,e.symm.trans k.2⟩
    left
    funext j
    rcases rev_classify j with f|g|g
    · exact (h.1 j f).symm
    · exact (a j g).1.symm
    · simpa using (a (rev j) g).2.symm
  · rintro (rfl|rfl)
    · exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ _ => rfl⟩
    exact ⟨fun i e => by simp [reflect,e],fun i _ => (pair_reflect x i).symm,
      fun i j _ _ _ => (corr_reflect x i j).symm⟩
end Ising
