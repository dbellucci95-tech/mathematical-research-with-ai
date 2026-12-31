import IsingPaper.Local
/-! Recovery target for a single rescaled site and its neighboring pair.
The diagonal and off-diagonal functions allow both sign conventions for D. -/
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type}

def toggle (i : Fin n) (x : X n) : X n := fun j => if j=i then !(x i) else x j
def flipMatrix (s : Scalars K) (i : Fin n) : Mat n K :=
  fun x y => if y = toggle i x then s.u else s.z

structure Tagged (s : Scalars K) (A : Mat n K → Prop) (obs : X n → Int)
    (i j : Fin n) (D : Mat n K) (diagRate rate : Bool → Int → K) : Prop where
  center : rev i = i
  neighbors : Arm j
  change : ∀ x, obs (toggle i x) = obs x - 2*sign (x i)
  diagonalEntry : ∀ x, D x x = diagRate (x i) (plus x j)
  flipEntry : ∀ x, D x (toggle i x) = rate (x i) (plus x j)
  active : ∀ x, D x (toggle i x) ≠ s.z
  support : ∀ x y, y ≠ x → y ≠ toggle i x → D x y = s.z
  identify : ∀ x y : X n, ∀ b : Bool, diagRate b (plus x j) = diagRate b (plus y j) →
    diagRate (!b) (plus x j) = diagRate (!b) (plus y j) → plus x j = plus y j
  generator : A D
  levels : ∀ a, A (level s obs a)

def TaggedGoal := ∀ (n : Nat) (K : Type) (s : Scalars K) (t : Laws s)
    (L : List (X n)), StateList L → ∀ A : Mat n K → Prop, Closed s L A →
    A (diagonal s (fun _ => s.u)) → ∀ obs i j D diagRate rate,
    Tagged s A obs i j D diagRate rate →
    A (diagonal s fun x => t.value (sign (x i))) ∧
    A (diagonal s fun x => t.value (plus x j)) ∧ A (flipMatrix s i)
end
end Ising
