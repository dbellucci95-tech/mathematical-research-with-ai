import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
noncomputable section
namespace Kinetic
def s (x : Bool) : ℝ := if x then 1 else -1
abbrev Pair := Bool × Bool
def t (x : Pair) : ℝ := s x.1 + s x.2
def flip (x : Pair) : Pair := (!x.1, x.2)
structure Rates where
  b : ℝ
  k : ℝ
  nk : k ≠ 0
  c : ℝ → ℝ
  d : ℝ → ℝ
  cp : ∀ x, 0 < c (t x)
  dp : ∀ x, 0 < d (t x)
  db : ∀ x, d (t x) = c (t x) * Real.exp (2*(b+k*t x))
variable (r : Rates)
def prod (v : ℝ) := r.c v * r.d v
def Constant := prod r (-2) = prod r 0 ∧ prod r 0 = prod r 2
def sig (x : Pair) : ℝ × ℝ × ℝ × ℝ :=
  (prod r (t x), r.c (t (flip x)) * r.d (t x),
   r.c (t x) * r.d (t (flip x)), prod r (t (flip x)))
def weight (x : Pair) :=
  Real.exp (2*(r.b+r.k*t x)) * (r.c (t x) - r.c (t (flip x)))^2 +
  Real.exp (-2*(r.b+r.k*t x)) * (r.d (t x) - r.d (t (flip x)))^2
def Signature := ∀ R, ¬ Constant R → Function.Injective (sig R)
def Positivity := ∀ R x, 0 < weight R x
def ConstantLaw := ∀ R, Constant R → ∃ a : ℝ, 0 < a ∧ ∀ x,
  R.c (t x) = a * Real.exp (-(R.b+R.k*t x)) ∧ R.d (t x) = a * Real.exp (R.b+R.k*t x)
def Coefficients := ∀ a b k : ℝ, 0 < a → k ≠ 0 →
  let C := (Real.exp k + Real.exp (-k))/2
  let S := (Real.exp k - Real.exp (-k))/2
  let A := a * ((Real.exp b + Real.exp (-b))/2)
  0 < A*S^2 ∧ -2*A*C*S ≠ 0 ∧ -2*A*C*S - A*S^2 ≠ 0
def Interpolation := ∀ (I J : Type) [Fintype I] (v : I → J → ℝ), Function.Injective v →
  ∀ (U : Submodule ℝ (I → ℝ)), (∀ f ∈ U, ∀ j, (fun i => v i j * f i) ∈ U) →
  ∀ (a : I → ℝ), a ∈ U → (∀ i, a i ≠ 0) → ∀ g, g ∈ U
end Kinetic
