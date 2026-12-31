import LayerSwap
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} [NeZero n] {A : M n → Prop} {L : List (X n)} {i j : Fin n}

def rateVec (r : Rates) (i : Fin n) : F n := fun x => localRate r x i
def part (r : Rates) (i : Fin n) := Block i (rev i) (rateVec r i) (rateVec r (rev i))
theorem partEq (r : Rates) (a : Arm i) :
    ∑ k ∈ ({i,rev i} : Finset _),tf k (rateVec r k) = part r i :=
  Finset.sum_pair a.notFixed

theorem spinsSq (a : Arm i) (k : Fin n) (x : X n) :
    (spins i x - spins i (toggle k x))^2 = if k ∈ ({i,rev i} : Finset _) then 4 else 0 := by
  by_cases e : k=i
  · rw [e]; simp [spins,toggle,Ne.symm a.notFixed]; cases x i <;> norm_num [s]
  by_cases d : k=rev i
  · rw [d]; simp [spins,toggle,a.notFixed]
    cases x (rev i) <;> norm_num [s]
  simp [spins,toggle,e,d,Ne.symm e,Ne.symm d]

theorem edgeSq (h : Frame i j) (hj : Arm j) (k : Fin n) (x : X n) :
    (edge i j x - edge i j (toggle k x))^2 =
    if k ∈ (({i,rev i} : Finset _) ∪ {j,rev j}) then 4 else 0 := by
  have a := h.a.notFixed
  have b := hj.notFixed
  have c := h.diff
  have d := h.innerOuter
  have e := h.outerInner
  have f : rev i ≠ rev j := mt rev_inj c
  by_cases hi : k=i
  · rw [hi]; simp [edge,toggle,Ne.symm c,Ne.symm a,Ne.symm d]
    cases x i <;> cases x j <;> norm_num [s]
  by_cases hr : k=rev i
  · rw [hr]; simp [edge,toggle,a,e,Ne.symm f]
    cases x (rev i) <;> cases x (rev j) <;> norm_num [s]
  by_cases hj : k=j
  · rw [hj]; simp [edge,toggle,c,Ne.symm e,Ne.symm b]
    cases x i <;> cases x j <;> norm_num [s]
  by_cases hu : k=rev j
  · rw [hu]; simp [edge,toggle,d,b,f]
    cases x (rev i) <;> cases x (rev j) <;> norm_num [s]
  simp [edge,toggle,hi,hr,hj,hu,Ne.symm hi,Ne.symm hr,Ne.symm hj,Ne.symm hu]
theorem disjointPair (h : Frame i j) :
    Disjoint ({i,rev i} : Finset _) ({j,rev j} : Finset _) := by
  have a := h.diff
  have b := h.innerOuter
  have c := Ne.symm (h.outerInner)
  have f : rev i ≠ rev j := mt rev_inj a
  simp [a,b,c,f,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm f]
namespace Ops
variable (h : Ops A L)
include h
theorem allEdges (r : Rates) (m : A (D fun x => (sensor x : ℝ))) (q : A (Q r (fun _ => 1))) :
    A (∑ i,tf i (rateVec r i)) := by
  refine Eq.mpr (congrArg A ?_) (h.twice m q)
  funext x y
  simp only [Finset.sum_apply]
  by_cases e : x=y
  · rw [e]
    simp [tf,shift,Ne.symm (togSelfNe _ _)]
  rw [Q,if_neg e,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases d : y = toggle i x
  · simp only [d,changes_iff,tf,shift,↓reduceIte,changeSum,rateVec]
    push_cast
    rw [spin]; cases x i <;> norm_num [s]
  simp [changes_iff,d,tf,shift]
theorem firstPart (r : Rates) (hi : Arm i) (a : A (D (spins i))) (q : A (∑ k,tf k (rateVec r k))) :
    A (part r i) := by
  rw [← partEq r hi]
  exact h.extractRaw a _ _ q (spinsSq hi)
theorem nextPart (r : Rates) (k : Frame i j) (hj : Arm j) (a : A (D (edge i j))) (q : A (∑ k,tf k (rateVec r k)))
    (p : A (part r i)) : A (part r j) := by
  have g := h.extractRaw a _ _ q (edgeSq k hj)
  rw [Finset.sum_union (disjointPair k),partEq r k.a,partEq r hj] at g
  simpa only [add_sub_cancel_left] using h.sub g p
end Ops
end Kinetic.Layer
