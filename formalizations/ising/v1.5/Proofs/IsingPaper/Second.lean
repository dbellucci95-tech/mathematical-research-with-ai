import IsingPaper.AdditionalClock
import IsingPaper.Tomography
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {L : List (X n)} {s : Scalars K}

theorem shiftCancel (t : Laws s) (a b : K) (h : a = s.add a b) : b = s.z := by
  obtain ⟨d,u⟩ := t.shift a
  have v := (u _).mpr h.symm
  rw [s.comm a b,←t.assoc,(u _).mpr rfl,s.az] at v
  exact v

theorem singleStable (t : Laws s) (l : StateList L) {P Q : Mat n K}
    (h : InSingle s L P Q) (p : Descends s L P) : Preserves s L Q Symmetric := by
  apply h _ (presClosed t _ (symmSpace s)) _ ((descentGoal n K s t L l P).mp p)
  intro f hf
  change Symmetric (act s L (diagonal s (fun _ => s.u)) f)
  simpa only [actDiag s l,s.um] using hf

theorem additionalGoal : AdditionalGoal := by
  intro n K s t L l obs sym i ne change Q D P equiv active support single p
  let x : X n := fun j => decide (j=i)
  let a := obs (toggle i x)
  let f : Vec n K := fun y => if obs y = a then s.u else s.z
  have odd : obs x ≠ a := by simp [a,change,x,sign]; omega
  have opposite : obs (toggle i (reflect x)) ≠ a := by
    simp [a,change,sym x,reflect,x,sign,Ne.symm ne]
    <;> omega
  have test : Symmetric f := fun y => by simp [f,sym y]
  have no : act s L D f (reflect x) = s.z := by
    apply sum_zero
    intro k _
    by_cases h : k = reflect x
    · simp [f,h,sym x,odd,s.mz]
    by_cases g : k = toggle i (reflect x)
    · simp [f,g,opposite,s.mz]
    rw [support _ _ h g,s.zm]
  have hit : act s L D f x ≠ s.z := by
    unfold act
    rw [sum_one _ l.1 (l.2 (toggle i x)) (fun k _ ne => by
      by_cases h : k=x
      · simp [f,h,odd,s.mz]
      rw [support _ _ h ne,s.zm])]
    have atFlip : f (toggle i x) = s.u := if_pos rfl
    rw [atFlip,s.mu]
    exact active x
  have eval (y : X n) :
      act s L (fun j k => s.add (Q j k) (D j k)) f y =
      s.add (act s L Q f y) (act s L D f y) := by
    simp only [act,t.mdist]
    exact sumAdd t L (fun k => s.mul (Q y k) (f k)) (fun k => s.mul (D y k) (f k))
  have g : act s L Q f (reflect x) = act s L Q f x :=
    actSymmetric t.toCoordinates l equiv f test x
  have v : Symmetric (act s L (fun u w => s.add (Q u w) (D u w)) f) :=
    singleStable t l single p f test
  have w := v x
  rw [eval,eval,g,no,s.az] at w
  exact hit (shiftCancel t _ _ w)

theorem invariantClock (t : Laws s) (l : StateList L) (P : Mat n K) (e : Equivariance P) :
    Descends s L P := (descentGoal n K s t L l P).mpr (actSymmetric t.toCoordinates l e)

end
end Ising
