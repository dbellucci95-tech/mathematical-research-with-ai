import IsingPaper.Action
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {L : List (X n)} {s : Scalars K} {M T U Q P : Mat n K}
    {obs : X n → Int} {d : Bool} {t : Laws s} {f : Vec n K}

theorem recoveredEquality (hn : 6 ≤ n) (l : StateList L)
    (r : Recovered s t.toCoordinates L obs T U Q) (M : Mat n K) :
    Generated s L obs T U M ↔ Equivariance M := by
  constructor
  · intro h
    apply h Equivariance (equivariantClosed t.toCoordinates l)
      (diagEquivariant s _ (fun _ => rfl)) r.baseline r.tagged
    exact fun a => diagEquivariant s _ (fun i => by simp [r.sensor i])
  intro h A c one e u v
  exact (algebraEquality n hn K s t.toCoordinates L l Q r.symmetry r.edges M).mpr h
    A c one (r.generator A c one e u v) (fun a => r.layers a A c one e u v)

theorem symmSpace (s : Scalars K) : linearSpace (n:=n) s Symmetric :=
  ⟨fun _ => rfl,fun _ _ h g i => by simp [h i,g i], fun _ _ h i => by simp [h i]⟩

theorem likeSpace (s : Scalars K) (L : List (X n)) (obs : X n → Int)
    (T U P : Mat n K) (d : Bool) : linearSpace s (Likelihood s L obs T U P d) :=
  ⟨fun _ b _ => b.1,fun _ _ h g B b i => b.2.1 _ _ (h B b i) (g B b i),
    fun _ _ h B b i => b.2.2 _ _ (h B b i)⟩

theorem historySymm (l : StateList L) (r : Recovered s t.toCoordinates L obs T U Q)
    (h : History s L obs T U P d f) (p : d = true → Preserves s L P Symmetric) :
    Symmetric f := by
  induction h with
  | start => exact fun _ => rfl
  | base _ ih => exact actSymmetric t.toCoordinates l r.baseline _ (ih p)
  | tag _ ih => exact actSymmetric t.toCoordinates l r.tagged _ (ih p)
  | insert _ ih => exact p rfl _ (ih (by simp))
  | observe a _ ih =>
    have e : Equivariance (level s obs a) :=
      diagEquivariant s _ (fun i => by simp [r.sensor i])
    exact actSymmetric t.toCoordinates l e _ (ih p)

theorem liftHistory (t : Laws s) {d e : Bool}
    (h : ∀ g, History s L obs T U P d g → History s L obs T U P e (act s L M g))
    (m : Likelihood s L obs T U P d f) : Likelihood s L obs T U P e (act s L M f) := by
  intro B b u
  refine m (fun g => B (act s L M g)) ?_ (fun g hg => u _ (h g hg))
  refine ⟨?_,?_,?_⟩
  · refine Eq.mpr (congrArg B ?_) b.1
    funext i
    exact sum_zero _ (fun j _ => s.mz _)
  · intro x y a q
    rw [actAdd t]
    exact b.2.1 _ _ a q
  intro a x q
  rw [actScalar t]
  exact b.2.2 _ _ q

theorem likeStable (hn : 6 ≤ n) (l : StateList L)
    (r : Recovered s t.toCoordinates L obs T U Q) (m : Equivariance M) :
    Preserves s L M (Likelihood s L obs T U P d) := by
  apply (recoveredEquality hn l r M).mpr m _ (presClosed t _ (likeSpace s L obs T U P d))
  · intro x h
    change Likelihood _ _ _ _ _ _ _ (act s L (diagonal s (fun _ => s.u)) x)
    simpa [actDiag s l,s.um] using h
  · exact fun _ h => liftHistory t (fun _ => History.base) h
  · exact fun _ h => liftHistory t (fun _ => History.tag) h
  exact fun a _ h => liftHistory t (fun _ => History.observe a) h

theorem reachEven (hn : 6 ≤ n) (l : StateList L)
    (r : Recovered s t.toCoordinates L obs T U Q) (h : Symmetric f) :
    Likelihood s L obs T U P d f := by
  have a : Likelihood s L obs T U P d (act s L (diagonal s f) (fun _ => s.u)) :=
    likeStable hn l r (diagEquivariant s f h) _ (fun _ _ inc => inc _ .start)
  simpa [actDiag s l,s.mu] using a

theorem originalLikelihood (hn : 6 ≤ n) (l : StateList L)
    (r : Recovered s t.toCoordinates L obs T U Q) (f : Vec n K) :
    Likelihood s L obs T U P false f ↔ Symmetric f :=
  ⟨fun v => v Symmetric (symmSpace s) (fun _ h => historySymm l r h (by simp)),
   reachEven hn l r⟩

end
end Ising
