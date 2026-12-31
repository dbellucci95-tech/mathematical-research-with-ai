import IsingPaper.Sensor
import IsingPaper.First
import IsingPaper.Quotient
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {L : List (X n)} {s : Scalars K}
    {M Q T U P : Mat n K} {obs : X n → Int} {t : Laws s}

theorem sensorGoal : SensorGoal := by
  intro n K s t L l obs T U M
  constructor
  · intro h A c o b u p
    apply h A c o b u
    exact classFunction t l c o _ (fun _ _ e => congrArg t.value (e.observed t p))
  intro h A c o b u p
  apply h A c o b u
  intro a
  apply classFunction t l c o
  intro x y e
  have v : obs x = obs y := t.inject _ _ (e _ p)
  simp [v]

theorem measuredCommutant (hn : 6 ≤ n) (l : StateList L)
    (r : LocalInputs s t.toCoordinates L obs T U Q) (M : Mat n K) :
    MagnetizationAlgebra s t.toCoordinates L obs T U M ↔
    product s L (permutation s) M = product s L M (permutation s) := by
  rw [sensorGoal n K s t L l obs T U M,commutesIff s l]
  exact (localLikelihood hn l r Q).1 M

/- Remaining data for the induction after s₀ and S₁.
   The far singleton, when present, occurs in the first field. -/
structure Further (s : Scalars K) (t : Coordinates s) (A : Mat n K → Prop)
    (i j : Fin n) : Prop where
  fixedSites : ∀ k, rev k = k → k ≠ i → A (diagonal s (fun x => t.value (sign (x k))))
  pairs : ∀ k, Arm k → k ≠ j → A (diagonal s (fun x => t.value (plus x k)))
  neighborCorr : ∀ k u, Arm k → Arm u → k.val + 1 = u.val →
    A (diagonal s (fun x => t.value (corr x k u)))

theorem fromFirstAndFurther (l : StateList L)
    (sensor : Symmetric obs) (base : Equivariance T) (tag : Equivariance U)
    (q : Equivariance Q) (edges : ∀ x y, x ≠ y → (Q x y ≠ s.z ↔ Adj x y))
    (g : Generated s L obs T U Q) {i j : Fin n} {D : Mat n K} {diagRate rate : Bool → Int → K}
    (a : Tagged s (Generated s L obs T U) obs i j D diagRate rate)
    (later : Generated s L obs T U (flipMatrix s i) →
      Generated s L obs T U (diagonal s fun x => t.value (sign (x i))) →
      Generated s L obs T U (diagonal s fun x => t.value (plus x j)) →
      Further s t.toCoordinates (Generated s L obs T U) i j) :
    LocalInputs s t.toCoordinates L obs T U Q := by
  obtain ⟨single,pair,flip⟩ :=
    taggedGoal n K s t L l _ generatedClosed (fun _ _ o _ _ _ => o) obs i j D diagRate rate a
  have d := later flip single pair
  refine ⟨sensor,base,tag,q,edges,g,?_⟩
  intro b near
  cases b with
  | single k f =>
    by_cases u : k=i
    · subst k; exact single
    exact d.fixedSites k f u
  | pair k p =>
    by_cases u : k=j
    · subst k; exact pair
    exact d.pairs k p u
  | cross k u h e _ => exact d.neighborCorr k u h e near

theorem isolateTag (t : Laws s) {A : Mat n K → Prop} (c : Closed s L A)
    {Q' D : Mat n K} {a : K} (ne : a ≠ s.z) (q : A Q) (q' : A Q')
    (change : ∀ i j, Q' i j = s.add (Q i j) (s.mul a (D i j))) : A D := by
  obtain ⟨neg,h⟩ := t.shift s.u
  obtain ⟨inv,e⟩ := s.inv a ne
  have undo (b : K) : s.add (s.mul neg b) b = s.z := by
    calc s.add (s.mul neg b) b = s.mul (s.add s.u neg) b := by rw [t.mdist,s.um,s.comm]
         _ = s.z := by rw [(h _).mpr rfl,s.zm]
  have z := c.2.2.1 inv _ (c.2.1 _ _ (c.2.2.1 neg _ q) q')
  refine Eq.mpr (congrArg A ?_) z
  funext i j
  rw [change,t.assoc,undo,s.za,t.mAssoc,e,s.um]

theorem secondSiteTomography (hn : 6 ≤ n) (l : StateList L)
    (r : LocalInputs s t.toCoordinates L obs T U Q) (i : Fin n) (ne : i ≠ rev i)
    (change : ∀ x, obs (toggle i x) = obs x - 2*sign (x i)) (D P : Mat n K)
    (active : ∀ x, D x (toggle i x) ≠ s.z)
    (support : ∀ x y, y ≠ x → y ≠ toggle i x → D x y = s.z)
    (single : InSingle s L P (fun x y => s.add (Q x y) (D x y))) (p q : Vec n K) :
    SameHistoryLaw s L obs T U P true p q ↔ p = q :=
  (tomographyGoal n hn K s t L l obs T U Q P r p q).2.2
    (additionalGoal n K s t L l obs r.sensor i ne change Q D P r.symmetry active support single)

theorem symmetricPulseTomography (hn : 6 ≤ n) (l : StateList L)
    (r : LocalInputs s t.toCoordinates L obs T U Q) (e : Equivariance P) (p q : Vec n K) :
    SameHistoryLaw s L obs T U P true p q ↔ mass s p = mass s q :=
  (tomographyGoal n hn K s t L l obs T U Q P r p q).2.1 (invariantClock t l P e)

end
end Ising
