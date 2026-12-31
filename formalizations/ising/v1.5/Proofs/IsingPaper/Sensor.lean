import IsingPaper.Local
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type}

def MagnetizationAlgebra (s : Scalars K) (t : Coordinates s) (L : List (X n))
    (obs : X n → Int) (T U M : Mat n K) :=
  ∀ A : Mat n K → Prop, Closed s L A → A (diagonal s (fun _ => s.u)) →
  A T → A U → A (diagonal s (fun x => t.value (obs x))) → A M

def SensorGoal := ∀ n : Nat, ∀ (K : Type) (s : Scalars K) (t : Laws s)
    (L : List (X n)), StateList L → ∀ (obs : X n → Int) (T U M : Mat n K),
    MagnetizationAlgebra s t.toCoordinates L obs T U M ↔ Generated s L obs T U M
end
end Ising
