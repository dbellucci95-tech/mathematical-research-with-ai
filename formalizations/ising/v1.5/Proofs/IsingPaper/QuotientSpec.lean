import IsingPaper.Observation
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type}

def ConstOn (E : X n → X n → Prop) (f : Vec n K) := ∀ i j, E i j → f i = f j
def Strong (s : Scalars K) (L : List (X n)) (obs : X n → Int) (T U : Mat n K)
    (E : X n → X n → Prop) :=
  Equivalence E ∧ ConstOn E obs ∧ Preserves s L T (ConstOn E) ∧ Preserves s L U (ConstOn E)

def QuotientGoal := ∀ (n : Nat), 6 ≤ n → ∀ (K : Type) (s : Scalars K) (t : Laws s)
    (L : List (X n)), StateList L → ∀ (obs : X n → Int) (T U Q P : Mat n K),
    LocalInputs s t.toCoordinates L obs T U Q → ∀ E : X n → X n → Prop,
    (Strong s L obs T U E ↔ E = Eq ∨ E = orbit) ∧
    (Strong s L obs T U E ∧ Preserves s L P (ConstOn E) ↔ E = Eq ∨ E = orbit ∧ Descends s L P)
end
end Ising
