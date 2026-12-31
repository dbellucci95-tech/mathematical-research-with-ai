import IsingPaper.Histories
/-! Reduction to knowledge of nearest-layer data only. -/
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type}

def Near : Datum n → Prop
  | .single _ _ => True
  | .pair _ _ => True
  | .cross i j _ _ _ => i.val + 1 = j.val
structure LocalInputs (s : Scalars K) (t : Coordinates s) (L : List (X n))
    (obs : X n → Int) (T U Q : Mat n K) : Prop where
  sensor : Symmetric obs
  baseline : Equivariance T
  tagged : Equivariance U
  symmetry : Equivariance Q
  edges : ∀ x y, x ≠ y → (Q x y ≠ s.z ↔ Adj x y)
  generator : Generated s L obs T U Q
  localData : ∀ a : Datum n, Near a →
    Generated s L obs T U (diagonal s fun x => t.value (readout a x))

def NearestGoal := ∀ (n : Nat), 6 ≤ n → ∀ (K : Type) (s : Scalars K) (t : Laws s)
    (L : List (X n)), StateList L → ∀ (obs : X n → Int) (T U Q : Mat n K),
    LocalInputs s t.toCoordinates L obs T U Q → Recovered s t.toCoordinates L obs T U Q

end
end Ising
