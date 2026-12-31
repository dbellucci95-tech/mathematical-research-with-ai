import RealRing
import IsingPaper.Reduction
noncomputable section
namespace Kinetic
open Ising
variable {n : ℕ} [NeZero n]
def Dsite (r : Rates) (i : Fin n) : Mat n ℝ := fun x y =>
  if x = y then -localRate r x i else if y = toggle i x then localRate r x i else 0
def response (r : Rates) (b : Bool) (z : ℤ) := if b then r.c z else r.d z
def baseS (r : Rates) (τ : ℝ) : Mat n ℝ := sample r (fun _ => 1) τ
def menu (L : List (X n)) (r : Rates) (ε τ : ℝ) :=
  Generated realOps L sensor (baseS r τ) (sample r (clock 0 ε) τ)
def RecoverSample := ∀ n : ℕ, ∀ [NeZero n], 6 ≤ n → ∀ (r : Rates) (w : Fin n → ℝ)
  (τ : ℝ), 0 < τ → ∀ L : List (X n), StateList L →
  InSingle realOps L (sample r w τ) (Q r w)
def Pulses := ∀ n : ℕ, ∀ [NeZero n], 6 ≤ n → ∀ (r : Rates) (ε τ : ℝ),
  -1 < ε → ε ≠ 0 → 0 < τ → ∀ (L : List (X n)), StateList L →
  ∀ k, Descends realOps L (sample r (clock k ε) τ) ↔ rev k = k
def Propagation (r : Rates) (L : List (X n)) (ε τ : ℝ) :=
  let A := menu L r ε τ
  A (Q r (fun _ => 1)) → A (flipMatrix realOps 0) →
  A (diagonal realOps (fun x => laws.value (Ising.sign (x 0)))) →
  A (diagonal realOps (fun x => laws.value (plus x 1))) →
  Further realOps laws.toCoordinates A 0 1
def Case (p : Rates → Prop) := ∀ n : ℕ, ∀ [NeZero n], 6 ≤ n → ∀ (r : Rates), p r →
  ∀ ε τ : ℝ, -1 < ε → ε ≠ 0 → 0 < τ → ∀ L : List (X n), StateList L → Propagation r L ε τ
end Kinetic
