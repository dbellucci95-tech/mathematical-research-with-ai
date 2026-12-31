import RealRing
import Rates
import IsingPaper.AdditionalClock
noncomputable section
namespace Kinetic
open Ising
variable {n : Nat} [NeZero n]
/-- The logarithm of the unnormalised Gibbs mass, with each bond counted once. -/
def energyLog (r : Rates) (x : X n) :=
  ∑ i, (r.b * s (x i) + r.k * s (x i) * s (x (i+1)))
def gibbs (r : Rates) (x : X n) := Real.exp (energyLog r x)
def adjoint (r : Rates) (M : Mat n ℝ) : Mat n ℝ :=
  fun i j => gibbs r j * M j i / gibbs r i
def BalanceTarget := ∀ n : Nat, ∀ [NeZero n], 6 ≤ n → ∀ r (w : Fin n → ℝ) x y,
    gibbs r x * Q r w x y = gibbs r y * Q r w y x
def SingleTarget := ∀ n : Nat, ∀ [NeZero n], 6 ≤ n → ∀ r (w : Fin n → ℝ) τ, 0 < τ →
  ∀ L, StateList L → InSingle realOps L (sample r w τ) (Q r w)
def StarTarget := ∀ n : Nat, ∀ [NeZero n], 6 ≤ n → ∀ r (v w : Fin n → ℝ) σ τ L, StateList L →
    ∀ M, Generated realOps L sensor (sample r v σ) (sample r w τ) M →
      Generated realOps L sensor (sample r v σ) (sample r w τ) (adjoint r M)
end Kinetic
