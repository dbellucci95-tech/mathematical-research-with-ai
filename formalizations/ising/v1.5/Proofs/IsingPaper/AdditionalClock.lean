import IsingPaper.Observation
import IsingPaper.Tagged
/-! A generator in the unital algebra of a sampled matrix. -/
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type}

def InSingle (s : Scalars K) (L : List (X n)) (P Q : Mat n K) :=
  ∀ A : Mat n K → Prop, Closed s L A → A (diagonal s (fun _ => s.u)) → A P → A Q
def AdditionalGoal := ∀ (n : Nat) (K : Type) (s : Scalars K), Laws s →
    ∀ (L : List (X n)), StateList L → ∀ (obs : X n → Int), Symmetric obs →
    ∀ i, i ≠ rev i → (∀ x, obs (toggle i x) = obs x - 2*sign (x i)) →
    ∀ Q D P : Mat n K, Equivariance Q →
    (∀ x, D x (toggle i x) ≠ s.z) →
    (∀ x y, y ≠ x → y ≠ toggle i x → D x y = s.z) →
    InSingle s L P (fun x y => s.add (Q x y) (D x y)) → ¬ Descends s L P

end
end Ising
