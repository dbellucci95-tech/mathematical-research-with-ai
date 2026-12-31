import IsingPaper.Transport
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {L : List (X n)} {s : Scalars K}
    {M Q T U P : Mat n K} {obs : X n → Int} {t : Laws s}

theorem generatedClosed : Closed s L (Generated s L obs T U) :=
  ⟨fun _ c _ _ _ _ => c.1,
   fun _ _ f g A c o b u p => c.2.1 _ _ (f A c o b u p) (g A c o b u p),
   fun a _ f A c o b u p => c.2.2.1 a _ (f A c o b u p),
   fun _ _ f g A c o b u p => c.2.2.2 _ _ (f A c o b u p) (g A c o b u p)⟩

theorem localTests (l : StateList L) (r : LocalInputs s t.toCoordinates L obs T U Q) :
    Tests s L Q (Generated s L obs T U) := by
  refine ⟨generatedClosed,fun _ _ o _ _ _ => o,r.generator,r.edges,?_,?_⟩
  · intro x y h a ha
    exact t.inject _ _ (h _ (r.localData a ha))
  intro x f h
  have eq : Equivariance (diagonal s f) := h Equivariance (equivariantClosed t.toCoordinates l)
    (diagEquivariant s _ (fun _ => rfl)) r.baseline r.tagged
    (fun a => diagEquivariant s _ (fun i => by simp [r.sensor i]))
  simpa [diagonal] using (eq x x).symm

theorem localCommutant (hn : 6 ≤ n) (l : StateList L)
    (r : LocalInputs s t.toCoordinates L obs T U Q) (M : Mat n K) (m : Equivariance M) :
    Generated s L obs T U M := by
  have a := localTests l r
  apply matrixGoal n hn K s L l Q _ r.symmetry r.edges generatedClosed r.generator _ M m
  intro x
  refine Eq.mpr (congrArg (Generated s L obs T U) ?_)
    (classMask t.toCoordinates l a.closed a.one x)
  funext i j
  simp only [project,mask,diagonal,localSeparation t l a x i]
  by_cases e : i=j <;> simp [e]

theorem nearestGoal : NearestGoal := by
  intro n hn K s t L l obs T U Q r
  refine ⟨r.sensor,r.baseline,r.tagged,r.symmetry,r.edges,r.generator,?_⟩
  intro a
  apply localCommutant hn l r
  apply diagEquivariant
  intro i
  exact congrArg t.value ((sameReadout (x:=i) (y:=reflect i)).mpr (.inr rfl) a).symm

theorem localLikelihood (hn : 6 ≤ n) (l : StateList L)
    (r : LocalInputs s t.toCoordinates L obs T U Q) (P : Mat n K) :
    (∀ M, Generated s L obs T U M ↔ Equivariance M) ∧
    (∀ f, Likelihood s L obs T U P false f ↔ Symmetric f) ∧
    (∀ f, Likelihood s L obs T U P true f ↔ Symmetric f ∨ ¬ Preserves s L P Symmetric) :=
  likelihoodGoal n hn K s t L l obs T U Q P (nearestGoal n hn K s t L l obs T U Q r)

end
end Ising
