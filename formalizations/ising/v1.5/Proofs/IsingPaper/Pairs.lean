import IsingPaper.Return
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {L : List (X n)} {s : Scalars K} {A : Mat n K → Prop}
    {Q : Mat n K} {x y z : X n} {i j k : Fin n}

def Aligned (x y : X n) (i : Fin n) := x i = y i ∧ x (rev i) = y (rev i)
def Mix (x : X n) (i : Fin n) := x i ≠ x (rev i)
def NearEqual (x y : X n) := ∀ a : Datum n, Near a → readout a x = readout a y
theorem NearEqual.sum (e : NearEqual x y) (hi : Arm i) : plus x i = plus y i :=
  e (.pair i hi) trivial
theorem NearEqual.orient (e : NearEqual x y) (hi : Arm i) :
    Aligned x y i ∨ Aligned (reflect x) y i := by
  have h := e.sum hi
  simp only [plus] at h
  simp only [Aligned,reflect,rev_rev]
  revert h
  generalize x i = a; generalize x (rev i) = b
  generalize y i = c; generalize y (rev i) = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem NearEqual.homogeneous (e : NearEqual x y) (hi : Arm i) (m : ¬ Mix x i) :
    Aligned x y i := by
  have a : x i = x (rev i) := Classical.byContradiction m
  rcases e.orient hi with p|p
  · exact p
  simp only [Aligned,reflect,rev_rev] at p
  exact ⟨a.trans p.1,a.symm.trans p.2⟩

theorem NearEqual.next (e : NearEqual x y) (hi : Arm i) (hj : Arm j)
    (ij : i.val + 1 = j.val) (m : Mix x i) (a : Aligned x y i) : Aligned x y j := by
  have q : corr x i j = corr y i j := e (.cross i j hi hj (by omega)) ij
  have p := e.sum hj
  unfold corr at q
  rw [←a.1,←a.2] at q
  unfold plus at p
  unfold Mix at m
  unfold Aligned
  revert p q m
  generalize x i = u; generalize x (rev i) = v
  generalize x j = c; generalize x (rev j) = d
  generalize y j = g; generalize y (rev j) = h
  cases u <;> cases v <;> cases c <;> cases d <;> cases g <;> cases h <;> decide

theorem Arm.notFixed (hi : Arm i) : i ≠ rev i := by
  intro eq
  have t := congrArg Fin.val eq
  simp [rev] at t
  unfold Arm at hi
  split at t <;> omega
theorem Arm.disjoint (hi : Arm i) (hj : Arm j) : i ≠ rev j := by
  intro eq
  have t := congrArg Fin.val eq
  simp [rev] at t
  unfold Arm at hi hj
  split at t <;> omega
theorem Adj.outside (e : Adj x y) (d : plus x j ≠ plus y j)
    (ki : k ≠ j) (kr : k ≠ rev j) : x k = y k := by
  obtain ⟨u,_,h⟩ := e
  apply h
  intro eq
  subst u
  exact d (by simp [plus,h _ (Ne.symm ki), h _ (Ne.symm kr)])

theorem Adj.other (e : Adj x y) (d : plus x j ≠ plus y j)
    (hi : Arm i) (hj : Arm j) (ne : i ≠ j) : Aligned x y i :=
  ⟨e.outside d ne (hi.disjoint hj),e.outside d (Ne.symm (hj.disjoint hi)) (mt rev_inj ne)⟩

theorem Adj.uniqueTarget (e : Adj x y) (f : Adj x z)
    (d : plus x j ≠ plus y j) (a : Aligned y z j) : z = y := by
  have az : plus y j = plus z j := by simp [plus,a.1,a.2]
  have u : plus x j ≠ plus z j := by rwa [←az]
  funext k
  by_cases b : k=j
  · subst k; exact a.1.symm
  by_cases c : k=rev j
  · subst k; exact a.2.symm
  exact (f.outside u b c).symm.trans (e.outside d b c)

theorem Aligned.symm (a : Aligned x y i) : Aligned y x i := ⟨a.1.symm,a.2.symm⟩
theorem Aligned.trans (a : Aligned x y i) (b : Aligned y z i) : Aligned x z i :=
  ⟨a.1.trans b.1,a.2.trans b.2⟩
theorem Aligned.mixed (a : Aligned x y i) (m : Mix x i) : Mix y i := by
  unfold Mix; rwa [←a.1,←a.2]

theorem makeMixed (hj : Arm j) (m : ¬Mix x j) :
    ∃ z, Adj x z ∧ plus x j ≠ plus z j ∧ Mix z j := by
  let z := fun k => if k=j then !(x j) else x k
  have h : x j = x (rev j) := Classical.byContradiction m
  refine ⟨z,⟨j,by simp [z],fun k ne => by simp [z,ne]⟩,?_⟩
  simp [z,plus,Mix,Ne.symm hj.notFixed,←h]
  cases x j <;> decide

end
end Ising
