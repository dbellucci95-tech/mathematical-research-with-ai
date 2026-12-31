import IsingPaper.Local
/-! Preparation and insertion specifications. -/
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type}

def half (s : Scalars K) : K := Classical.choose s.half
def average (s : Scalars K) : Mat n K :=
  fun i j => s.mul (half s) (s.add (if i=j then s.u else s.z) (if reflect i=j then s.u else s.z))
def Descends (s : Scalars K) (L : List (X n)) (P : Mat n K) :=
  product s L (average s) (product s L P (average s)) = product s L P (average s)
def expect (s : Scalars K) (L : List (X n)) (p f : Vec n K) :=
  sum s L (fun i => s.mul (p i) (f i))
def mass (s : Scalars K) (p : Vec n K) (i : X n) :=
  if i = reflect i then p i else s.add (p i) (p (reflect i))
def SameHistoryLaw (s : Scalars K) (L : List (X n)) (obs : X n → Int)
    (T U P : Mat n K) (b : Bool) (p q : Vec n K) :=
  ∀ f, History s L obs T U P b f → expect s L p f = expect s L q f

def DescentGoal := ∀ n : Nat, ∀ (K : Type) (s : Scalars K), Laws s →
    ∀ L : List (X n), StateList L → ∀ P : Mat n K, Descends s L P ↔ Preserves s L P Symmetric
def TomographyGoal := ∀ (n : Nat), 6 ≤ n → ∀ (K : Type) (s : Scalars K) (t : Laws s)
    (L : List (X n)), StateList L → ∀ (obs : X n → Int) (T U Q P : Mat n K),
    LocalInputs s t.toCoordinates L obs T U Q → ∀ p q : Vec n K,
    (SameHistoryLaw s L obs T U P false p q ↔ mass s p = mass s q) ∧
    (Descends s L P → (SameHistoryLaw s L obs T U P true p q ↔ mass s p = mass s q)) ∧
    (¬ Descends s L P → (SameHistoryLaw s L obs T U P true p q ↔ p = q))
end
end Ising
