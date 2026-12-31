import IsingPaper.Descent
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {L : List (X n)} {s : Scalars K}
    {M Q T U P : Mat n K} {obs : X n → Int} {t : Laws s} {p q : Vec n K} {d : Bool}

theorem massIffAverage (t : Laws s) (l : StateList L) (p q : Vec n K) :
    mass s p = mass s q ↔ act s L (average s) p = act s L (average s) q := by
  have two (a : K) : s.add (s.mul (half s) a) (s.mul (half s) a) = a := by
    rw [←t.dist,halving t]
  constructor
  · intro h
    funext i
    rw [avgAct t l,avgAct t l]
    have m := congrFun h i
    by_cases e : i = reflect i
    · simp only [mass,if_pos e] at m
      rw [←e,m]
    simp only [mass,if_neg e] at m
    rw [m]
  intro h; funext i
  have m := congrFun h i
  rw [avgAct t l,avgAct t l] at m
  by_cases e : i = reflect i
  · rw [←e,halving t,halving t] at m
    simpa only [mass,if_pos e] using m
  simp only [mass,if_neg e]
  exact (two _).symm.trans ((congrArg (fun a => s.add a a) m).trans (two _))

theorem massIffEven (t : Laws s) (l : StateList L) (p q : Vec n K) :
    mass s p = mass s q ↔ ∀ f, Symmetric f → expect s L p f = expect s L q f := by
  rw [massIffAverage t l]
  constructor
  · intro h f e
    rw [←(avgFixed t l f).mpr e,expectAverage t l,expectAverage t l,h]
  intro h
  funext i
  have m := h _ (avgEven t l (point s i))
  rwa [expectAverage t l,expectAverage t l,expectPoint s l,expectPoint s l] at m

theorem sameLawIffSpan (t : Laws s) :
    SameHistoryLaw s L obs T U P d p q ↔
      ∀ f, Likelihood s L obs T U P d f → expect s L p f = expect s L q f := by
  constructor
  · intro h f m
    refine m (fun g => expect s L p g = expect s L q g) ?_ h
    have eq (a : Vec n K) (g : Vec n K) :
        expect s L a g = act s L (fun _ _k => a _k) g (fun _ => false) := rfl
    refine ⟨?_,?_,?_⟩
    · have z (a : Vec n K) : expect s L a (fun _ => s.z) = s.z :=
        sum_zero _ (fun j _ => s.mz _)
      exact (z p).trans (z q).symm
    · intro u v e g
      simp only [eq,actAdd t] at *
      rw [e,g]
    intro a u e
    simp only [eq,actScalar t] at *
    rw [e]
  intro h f m
  exact h f (fun _ _ inc => inc _ m)

theorem tomographyGoal : TomographyGoal := by
  intro n hn K s t L l obs T U Q P r p q
  obtain ⟨_,base,pulse⟩ := localLikelihood hn l r P
  refine ⟨?_,?_,?_⟩
  · simp only [sameLawIffSpan t,base,massIffEven t l]
  · intro desc
    have h := (descentGoal n K s t L l P).mp desc
    simp only [sameLawIffSpan t,pulse,h,not_true_eq_false,or_false,massIffEven t l]
  intro fail
  have h := mt (descentGoal n K s t L l P).mpr fail
  rw [sameLawIffSpan t]
  constructor
  · intro e; funext i
    have u := e (point s i) ((pulse _).mpr (.inr h))
    rwa [expectPoint s l,expectPoint s l] at u
  rintro rfl; exact fun _ _ => rfl

theorem historyClasses (hn : 6 ≤ n) (l : StateList L)
    (r : LocalInputs s t.toCoordinates L obs T U Q) (P : Mat n K) (x y : X n) :
    (∀ f, History s L obs T U P false f → f x = f y) ↔ orbit x y := by
  have a := (localLikelihood hn l r P).2.1
  constructor
  · intro h
    apply sameReadout.mp
    intro b
    have he : Symmetric (fun i => t.value (readout b i)) :=
      fun i => congrArg t.value ((sameReadout (x:=i) (y:=reflect i)).mpr (.inr rfl) b).symm
    apply t.inject
    exact (a _).mpr he (fun g => g x = g y)
      ⟨rfl,fun _ _ e v => by simp [e,v],fun _ _ e => by simp [e]⟩ h
  rintro (rfl|rfl) f hf
  · rfl
  exact ((a _).mp (fun _ _ inc => inc f hf) x).symm

end
end Ising
