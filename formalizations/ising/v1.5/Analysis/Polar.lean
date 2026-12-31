import Escape
import LayerSwap
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} {A : M n → Prop} {L : List (X n)}
abbrev Sites (n : ℕ) := Finset (Fin n)
def invert (U : Sites n) (x : X n) : X n := fun i => if i ∈ U then !x i else x i
def Can (A : M n → Prop) (U : Sites n) :=
  ∀ f, A (D f) → A (D (fun x => f (invert U x)))
def layer (i : Fin n) : Sites n := {i, rev i}
theorem layerEq (i : Fin n) : invert (layer i) = swap i := by
  funext x j
  by_cases e : rev i = i
  · simp [invert,layer,swap,e,toggle]; split <;> simp_all
  by_cases a : j=i
  · subst j; simp [invert,layer,atSwap]
  by_cases b : j=rev i
  · subst j; simp [invert,layer,swap,e,toggle]
  simp [invert,layer,a,b,awaySwap]
theorem Can.join {U V : Sites n} (a : Can A U) (b : Can A V) (d : Disjoint U V) : Can A (U ∪ V) := by
  intro f q
  have e (x : X n) : invert (U ∪ V) x = invert U (invert V x) := by
    funext j
    by_cases hj : j ∈ U
    · simp [invert,hj,Finset.disjoint_left.mp d hj]
    simp [invert,hj]
  simpa only [e] using b _ (a _ q)
theorem Can.opposite {U : Sites n} (a : Can A U) (h : Ops A L) (raw : A (rawAll n)) :
    Can A Uᶜ := by
  intro f q
  have e (x : X n) : invert Uᶜ x = negX (invert U x) := by
    funext j; by_cases hj : j ∈ U <;> simp [invert,negX,hj]
  simpa only [e] using a _ (h.twist (h.complement raw) (fun x => by funext i; simp [negX]) q)
theorem canLayer (h : Ops A L) (i : Fin n) (p : A (G i)) : Can A (layer i) := by
  intro f q
  rw [layerEq]
  exact h.twist p (involSwap i) q
variable [NeZero n]
def side (U : Sites n) (x : X n) (i : Fin n) := if i ∈ U then s (x i) else 0
def cut (P U : Sites n) (d : Fin n) (x : X n) :=
  ∑ i ∈ P, s (x i)*(side U x (i+d)+side U x (i-d))
theorem mixed (P U : Sites n) (dis : Disjoint P U) (d : Fin n) (x : X n) :
    bond d x - bond d (invert P x) - (bond d (invert U x) - bond d (invert P (invert U x))) =
    4 * cut P U d x := by
  have e (i j : Fin n) :
      s (x i)*s (x j) - s (invert P x i)*s (invert P x j) -
       (s (invert U x i)*s (invert U x j) - s (invert P (invert U x) i)*s (invert P (invert U x) j)) =
      4 * ((if i ∈ P then s (x i)*side U x j else 0) +
           (if j ∈ P then s (x j)*side U x i else 0)) := by
    by_cases a : i ∈ P <;> by_cases b : j ∈ P <;>
      by_cases c : i ∈ U <;> by_cases g : j ∈ U
    all_goals first | exact (Finset.disjoint_left.mp dis a c).elim | exact (Finset.disjoint_left.mp dis b g).elim | simp only [invert,side,a,b,c,g,↓reduceIte,spinNeg]; ring
  have re : (∑ i, if i+d ∈ P then s (x (i+d))*side U x i else 0) =
            ∑ i, if i ∈ P then s (x i)*side U x (i-d) else 0 := by
    simpa using Equiv.sum_comp (Equiv.addRight d) (fun i => if i ∈ P then s (x i)*side U x (i-d) else 0)
  unfold bond cut
  simp only [← Finset.sum_sub_distrib,e,← Finset.mul_sum,Finset.sum_add_distrib,re]
  simp [← Finset.sum_filter,mul_add,Finset.sum_add_distrib]
