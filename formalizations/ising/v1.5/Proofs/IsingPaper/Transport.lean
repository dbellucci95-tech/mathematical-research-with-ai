import IsingPaper.Pairs
/-! An aligned mixed pair can be propagated to the next layer. If the next pair
is homogeneous, visit its mixed neighbor and then return along the forced edge. -/
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {L : List (X n)} {s : Scalars K} {A : Mat n K → Prop}
    {Q : Mat n K} {x y z : X n} {i j k : Fin n}

structure Tests (s : Scalars K) (L : List (X n)) (Q : Mat n K) (A : Mat n K → Prop) : Prop where
  closed : Closed s L A
  one : A (diagonal s (fun _ => s.u))
  q : A Q
  edges : ∀ i j, i ≠ j → (Q i j ≠ s.z ↔ Adj i j)
  near : ∀ {x y}, Agree s A x y → NearEqual x y
  sym : ∀ x, Agree s A x (reflect x)

theorem transportStep (t : Laws s) (l : StateList L) (r : Tests s L Q A)
    (hi : Arm i) (hj : Arm j) (ij : i.val + 1 = j.val)
    (h : Agree s A x y) (m : Mix x i) (a : Aligned x y i) (b : ¬ Mix x j) :
    ∃ z w, Agree s A z w ∧ Mix z j ∧ Aligned z w j ∧
      ∀ k, Arm k → k ≠ j → Aligned x z k ∧ Aligned y w k := by
  obtain ⟨z,e,d,p⟩ := makeMixed hj b
  have ne : i ≠ j := by intro eq; subst j; omega
  have anchor := e.other d hi hj ne
  have diff : ¬ Agree s A x z := fun eq => d ((r.near eq).sum hj)
  have unique : ∀ w, Adj x w → Agree s A z w → w = z := by
    intro w f q
    have d' : plus x j ≠ plus w j := by rwa [←(r.near q).sum hj]
    exact e.uniqueTarget f d ((r.near q).next hi hj ij (anchor.mixed m)
      (anchor.symm.trans (f.other d' hi hj ne)))
  have back : ∀ u v k, Agree s A x u → Agree s A x v → Agree s A z k →
      Adj u k → Adj v k → u=v := by
    intro u v k ux vx kz eu ev
    have f : plus k j ≠ plus v j := by
      rw [←(r.near kz).sum hj,←(r.near vx).sum hj]
      exact Ne.symm d
    exact ev.symm.uniqueTarget eu.symm f
      (((r.near vx).homogeneous hj b).symm.trans ((r.near ux).homogeneous hj b))
  obtain ⟨w,g,q⟩ := excursion t l r.closed r.one r.q r.edges h e diff unique back
  have d' : plus y j ≠ plus w j := by rw [←(r.near h).sum hj,←(r.near q).sum hj]; exact d
  refine ⟨z,w,q,p,(r.near q).next hi hj ij (anchor.mixed m)
    (anchor.symm.trans (a.trans (g.other d' hi hj ne))),?_⟩
  exact fun k hk kj => ⟨e.other d hk hj kj,g.other d' hk hj kj⟩

theorem transport (t : Laws s) (l : StateList L) (r : Tests s L Q A)
    (hi : Arm i) (hk : Arm k) (ik : i.val ≤ k.val)
    (h : Agree s A x y) (m : Mix x i) (a : Aligned x y i) : Aligned x y k := by
  generalize e : k.val - i.val = gap
  induction gap generalizing i x y with
  | zero =>
    have eq : i = k := Fin.ext (by omega)
    exact eq ▸ a
  | succ gap ih =>
    let j : Fin n := ⟨i.val + 1,by omega⟩
    have ij : i.val + 1 = j.val := rfl
    have hj : Arm j := by unfold Arm at hk ⊢; omega
    have next := (r.near h).next hi hj ij m a
    by_cases b : Mix x j
    · exact ih hj (by omega) h b next (by omega)
    by_cases jk : j = k
    · exact jk ▸ next
    obtain ⟨z,w,q,p,u,both⟩ := transportStep t l r hi hj ij h m a b
    have v := ih hj (by omega) q p u (by omega)
    obtain ⟨xz,yw⟩ := both k hk (Ne.symm jk)
    exact xz.trans (v.trans yw.symm)

theorem allCorrelations (t : Laws s) (l : StateList L) (r : Tests s L Q A)
    (hi : Arm i) (hk : Arm k) (ik : i.val < k.val) (h : Agree s A x y) :
    corr x i k = corr y i k := by
  have direct (x : X n) (u : Agree s A x y) (a : Aligned x y i) :
      corr x i k = corr y i k := by
    by_cases m : Mix x i
    · have b := transport t l r hi hk (by omega) u m a
      simp [corr,a.1,a.2,b.1,b.2]
    have eq : x i = x (rev i) := Classical.byContradiction m
    have e := (r.near u).sum hk
    unfold plus at e
    unfold corr
    rw [←a.1,←a.2,←eq,←Int.mul_add,←Int.mul_add,e]
  rcases (r.near h).orient hi with a|a
  · exact direct _ h a
  exact (corr_reflect x i k).symm.trans (direct _ ((r.sym x).symm.trans h) a)

theorem localSeparation (t : Laws s) (l : StateList L) (r : Tests s L Q A) (x y : X n) :
    Agree s A x y ↔ orbit x y := by
  constructor
  · intro h
    apply sameReadout.mp
    intro a
    cases a with
    | single i hi => exact r.near h (.single i hi) trivial
    | pair i hi => exact r.near h (.pair i hi) trivial
    | cross i j hi hj lt => exact allCorrelations t l r hi hj lt h
  rintro (rfl|rfl)
  · exact agreeRefl s A _
  exact r.sym x

end
end Ising
