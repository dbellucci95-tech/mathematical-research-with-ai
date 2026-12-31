import Model
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import IsingPaper.Pulse
import IsingPaper.Nearest
noncomputable section
namespace Kinetic
open Ising
def realOps : Scalars ℝ where
  z := 0
  u := 1
  add := (· + ·)
  mul := (· * ·)
  az := add_zero
  za := zero_add
  zm := zero_mul
  mz := mul_zero
  um := one_mul
  mu := mul_one
  comm := add_comm
  inv := fun a ha => ⟨a⁻¹, inv_mul_cancel₀ ha⟩
  half := ⟨2⁻¹, by norm_num⟩
def laws : Laws realOps where
  value := Int.cast
  inject := fun _ _ h => Int.cast_injective h
  shift := fun a => ⟨-a,fun b => by change b + -a = 0 ↔ b = a; rw [← sub_eq_add_neg, sub_eq_zero]⟩
  assoc := fun _ _ _ => (add_assoc _ _ _).symm
  dist := mul_add
  mdist := add_mul
  mAssoc := fun _ _ _ => (mul_assoc _ _ _).symm
  mComm := mul_comm
variable {n : Nat} [NeZero n]
def sensor (x : X n) := ∑ i, Ising.sign (x i)
def localRate (r : Rates) (x : X n) (i : Fin n) :=
  let v := t (x (i-1),x (i+1))
  if x i then r.c v else r.d v
def changes (x y : X n) (i : Fin n) := x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
open Classical in
def Q (r : Rates) (w : Fin n → ℝ) : Mat n ℝ := fun x y =>
  if x = y then -(∑ i, w i * localRate r x i)
  else ∑ i, if changes x y i then w i * localRate r x i else 0
def clock (i : Fin n) (ε : ℝ) (j : Fin n) := if j = i then 1+ε else 1
def sample (r : Rates) (w : Fin n → ℝ) (τ : ℝ) : Mat n ℝ :=
  (NormedSpace.exp ℝ (τ • Matrix.of (Q r w)) : Matrix (X n) (X n) ℝ)
def MainEquality := ∀ n : Nat, ∀ [NeZero n], 6 ≤ n → ∀ (r : Rates) (ε τ : ℝ),
    -1 < ε → ε ≠ 0 → 0 < τ → ∀ L : List (X n), StateList L →
    ∀ M, Generated realOps L sensor (sample r (fun _ => 1) τ) (sample r (clock 0 ε) τ) M ↔ Equivariance M
def LocalRecovery := ∀ n : Nat, ∀ [NeZero n], 6 ≤ n → ∀ (r : Rates) (ε τ : ℝ),
    -1 < ε → ε ≠ 0 → 0 < τ → ∀ L : List (X n), StateList L →
    LocalInputs realOps laws.toCoordinates L sensor (sample r (fun _ => 1) τ)
      (sample r (clock 0 ε) τ) (Q r (fun _ => 1))
end Kinetic
