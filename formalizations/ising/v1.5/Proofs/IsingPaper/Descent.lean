import IsingPaper.Observation
import IsingPaper.Nearest
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {L : List (X n)} {s : Scalars K}

theorem halving (t : Laws s) (a : K) : s.mul (half s) (s.add a a) = a := by
  have h : s.mul (half s) (s.add s.u s.u) = s.u := Classical.choose_spec s.half
  calc s.mul (half s) (s.add a a) =
      s.mul (half s) (s.mul (s.add s.u s.u) a) := by rw [t.mdist,s.um]
    _ = a := by rw [t.mAssoc,h,s.um]

theorem avgAct (t : Laws s) (l : StateList L) (f : Vec n K) (i : X n) :
    act s L (average s) f i = s.mul (half s) (s.add (f i) (f (reflect i))) := by
  let g := fun k j : X n => s.mul (if k=j then s.u else s.z) (f j)
  have aux (k : X n) : sum s L (g k) = f k := by
    rw [sum_one _ l.1 (l.2 k) (fun j _ ne => by simp [g,Ne.symm ne,s.zm])]
    simp [g,s.um]
  unfold act average
  simp only [←t.mAssoc,t.mdist]
  rw [sumScalar t L (half s) (fun j => s.add (g i j) (g (reflect i) j)),
      sumAdd t,aux,aux]

theorem avgEven (t : Laws s) (l : StateList L) (f : Vec n K) :
    Symmetric (act s L (average s) f) := by
  intro i
  rw [avgAct t l,avgAct t l,refl_refl,s.comm]

theorem avgFixed (t : Laws s) (l : StateList L) (f : Vec n K) :
    act s L (average s) f = f ↔ Symmetric f := by
  constructor
  · intro h
    exact h ▸ avgEven t l f
  intro h; funext i
  rw [avgAct t l,h i,halving t]

theorem descentGoal : DescentGoal := by
  intro n K s t L l P
  constructor
  · intro e f h
    change Symmetric (act s L P f)
    apply (avgFixed t l _).mp
    have d := congrArg (fun M => act s L M f) e
    simpa only [actProd t,(avgFixed t l _).mpr h] using d
  intro h
  funext i j
  have u : Symmetric (fun k => average s k j) := by
    intro k; simp only [average,refl_refl,s.comm]
  exact congrFun ((avgFixed t l _).mpr (h _ u)) i

theorem expectAverage (t : Laws s) (l : StateList L) (p f : Vec n K) :
    expect s L p (act s L (average s) f) = expect s L (act s L (average s) p) f := by
  have aux (u v : Vec n K) :
      expect s L u (act s L (average s) v) =
      s.mul (half s) (s.add (expect s L u v) (expect s L u (fun i => v (reflect i)))) := by
    have eq (a b : K) : s.mul a (s.mul (half s) b) = s.mul (half s) (s.mul a b) := by
      rw [t.mAssoc,t.mComm a (half s),←t.mAssoc]
    unfold expect
    simp only [avgAct t l,eq,t.dist]
    rw [sumAdd t]
    rw [sumScalar t, sumScalar t]
  have comm (u v : Vec n K) : expect s L u v = expect s L v u := by
    unfold expect
    exact congrArg _ (funext fun i => t.mComm (u i) (v i))
  rw [aux,comm (act s L (average s) p) f,aux,comm f p]
  refine congrArg _ (congrArg _ ?_)
  exact sumReindex t.toCoordinates L L l.1 l.1
    (fun i => ⟨fun _ => l.2 _,fun _ => l.2 _⟩) _ _ (fun i => by simp [t.mComm])

theorem expectPoint (s : Scalars K) (l : StateList L) (p : Vec n K) (i : X n) :
    expect s L p (point s i) = p i := by
  unfold expect
  rw [sum_one _ l.1 (l.2 i) (fun j _ ne => by simp [point,ne,s.mz])]
  simp [point,s.mu]

end
end Ising
