import IsingPaper.Reach
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {L : List (X n)} {s : Scalars K} {M T U Q P : Mat n K}
    {obs : X n → Int} {d : Bool} {t : Laws s} {f : Vec n K}

theorem matchEquivariant (s : Scalars K) (x y : X n) : Equivariance (matchMat s x y) := by
  have flip (i j : X n) : reflect i = j ↔ i = reflect j :=
    ⟨fun h => by rw [← h,refl_refl],fun h => by rw [h,refl_refl]⟩
  intro i j
  simp only [matchMat,flip,refl_refl,or_comm]

def point (s : Scalars K) (x : X n) : Vec n K := fun i => if i=x then s.u else s.z

theorem hitPoint (l : StateList L) {x : X n} (a : f x = s.u) (b : f (reflect x) = s.z)
    (ne : reflect x ≠ x) (y : X n) : act s L (matchMat s y x) f = point s y := by
  funext i
  unfold act
  rw [sum_one _ l.1 (l.2 x) (fun j _ jx => by
    by_cases e : j = reflect x
    · simp [e,b,s.mz]
    simp [matchMat,jx,e,s.zm])]
  simp [a,matchMat,point,Ne.symm ne,s.mu]

theorem pointsSpan {B : Vec n K → Prop} (l : StateList L) (b : linearSpace s B)
    (a : ∀ i, B (point s i)) (f : Vec n K) : B f := by
  have aux (r : List (X n)) (f : Vec n K) (h : ∀ i, i ∉ r → f i = s.z) : B f := by
    induction r generalizing f with
    | nil =>
      refine Eq.mpr (congrArg B ?_) b.1
      funext i; exact h i (by simp)
    | cons i r ih =>
      let g := fun j => if j=i then s.z else f j
      have m : B g := ih g (by
        intro j ne
        by_cases e : j=i
        · simp [g,e]
        simp [g,e,h j (by simp [e,ne])])
      refine Eq.mpr (congrArg B ?_) (b.2.1 _ _ (b.2.2 (f i) _ (a i)) m)
      funext j
      by_cases e : j=i <;> simp [g,point,e,s.mu,s.mz,s.az,s.za]
  exact aux L f (fun i ne => (ne (l.2 i)).elim)

theorem pulseSpans (hn : 6 ≤ n) (l : StateList L)
    (r : Recovered s t.toCoordinates L obs T U Q) (p : ¬ Preserves s L P Symmetric)
    (f : Vec n K) : Likelihood s L obs T U P true f := by
  have ex : ∃ g, Symmetric g ∧ ∃ x, act s L P g (reflect x) ≠ act s L P g x := by
    apply Classical.byContradiction
    intro no
    apply p
    intro g hg x
    exact Classical.byContradiction fun ne => no ⟨g,hg,x,ne⟩
  obtain ⟨g,hg,x,diff⟩ := ex
  have h : Likelihood s L obs T U P true (act s L P g) :=
    liftHistory t (fun _ => History.insert) (reachEven hn l r hg)
  let v := act s L P g
  obtain ⟨b,hb⟩ := t.shift (v (reflect x))
  have ne : s.add (v x) b ≠ s.z := fun e => diff ((hb _).mp e).symm
  obtain ⟨a,ha⟩ := s.inv _ ne
  have m := likeSpace s L obs T U P true
  have k : Likelihood s L obs T U P true (fun _ => b) := reachEven hn l r (fun _ => rfl)
  let u := fun i => s.mul a (s.add (v i) b)
  have hu : Likelihood s L obs T U P true u := m.2.2 a _ (m.2.1 _ _ h k)
  have z : u (reflect x) = s.z := by simp [u,(hb _).mpr rfl,s.mz]
  refine pointsSpan l m ?_ f
  intro y
  rw [←hitPoint (f:=u) (x:=x) l ha z (fun e => diff (congrArg v e)) y]
  exact likeStable hn l r (matchEquivariant s _ _) u hu

theorem likelihoodGoal : LikelihoodGoal := by
  intro n hn K s t L l obs T U Q P r
  refine ⟨recoveredEquality hn l r, originalLikelihood hn l r,?_⟩
  intro f
  constructor
  · intro h
    by_cases p : Preserves s L P Symmetric
    · exact .inl (h Symmetric (symmSpace s) (fun _ m => historySymm l r m (fun _ => p)))
    exact .inr p
  rintro (h|p)
  · exact reachEven hn l r h
  exact pulseSpans hn l r p f

end
end Ising
