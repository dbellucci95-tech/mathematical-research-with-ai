import RealRing
import Rates
import IsingPaper.Reduction

noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ}
abbrev M (n : ℕ) := Mat n ℝ
abbrev F (n : ℕ) := X n → ℝ
abbrev D (f : F n) := Ising.diagonal realOps f
def shift (g : X n → X n) (f : F n) : M n :=
  fun x y => if y = g x then f x else 0
def tf (i : Fin n) (f : F n) : M n := shift (toggle i) f
def swap (i : Fin n) (x : X n) := if rev i = i then toggle i x else toggle i (toggle (rev i) x)
def G (i : Fin n) : M n := shift (swap i) (fun _ => 1)
def spins (i : Fin n) : F n := fun x => s (x i) + s (x (rev i))
def edge (i j : Fin n) : F n := fun x => s (x i)*s (x j) + s (x (rev i))*s (x (rev j))
def along (i j : Fin n) (x : X n) : Pair := (x i,x j)
def gate (b : Bool) (x : Bool) := if x=b then (1:ℝ) else 0
def dir [NeZero n] (i j : Fin n) (b : Bool) (w : Pair → ℝ) (x : X n) :=
  gate b (x i) * w (x (i-1),x j)
def directed [NeZero n] (i j : Fin n) (b : Bool) (w : Pair → ℝ) :=
  tf i (dir i j b w) + tf (rev i) (fun x => dir i j b w (reflect x))
def diagPair [NeZero n] (i j : Fin n) (w : Pair → ℝ) :=
  D (fun x => s (x i)*w (x (i-1),x j) + s (x (rev i))*w (x (rev (i-1)),x (rev j)))
structure Ops (A : M n → Prop) (L : List (X n)) : Prop where
  l : StateList L
  c : Closed realOps L A
  one : A (D (fun _ => 1))
def Target (constant : Bool) := ∀ n : ℕ, ∀ [NeZero n], 6 ≤ n → ∀ r : Rates,
  (Constant r ↔ constant = true) → ∀ (A : M n → Prop) (L : List (X n)), Ops A L →
  A (Q r (fun _ => 1)) → A (D fun x => (sensor x : ℝ)) →
  A (G 0) → A (D fun x => s (x 0)) → A (D (spins 1)) →
  Further realOps laws.toCoordinates A 0 1
end Kinetic.Layer
