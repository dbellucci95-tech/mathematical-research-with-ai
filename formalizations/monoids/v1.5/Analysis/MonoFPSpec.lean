import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! Ordinary left modules over an arbitrary, possibly noncommutative, ring.
    All finite stages use finitely generated projectives. -/
namespace FPH
open LinearMap Function
universe u
def FP (R : Type u) [Ring R] : ℕ → (M : Type u) → [AddCommGroup M] → [Module R M] → Prop
  | 0, M, _, _ => Module.Finite R M
  | n+1, M, _, _ => ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P),
    Module.Finite R P ∧ Module.Projective R P ∧ ∃ f : P →ₗ[R] M,
      Surjective f ∧ FP R n (ker f)
def All (R M : Type u) [Ring R] [AddCommGroup M] [Module R M] := ∀ n : ℕ, FP R n M
variable {R A B C : Type u} [Ring R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
structure Exact (i : A →ₗ[R] B) (p : B →ₗ[R] C) : Prop where
  inj : Injective i
  onto : Surjective p
  im : ∀ b, p b = 0 ↔ ∃ a, i a = b

/-- Concrete compatible infinite resolution. Each term is an actual finite free module. -/
def Resolution (R M : Type u) [Ring R] [AddCommGroup M] [Module R M] :=
  ∃ (P : ℕ → Type u) (_ : ∀ n, AddCommGroup (P n)) (_ : ∀ n, Module R (P n)),
    (∀ n, Module.Finite R (P n)) ∧ (∀ n, Module.Free R (P n)) ∧
    ∃ (e : P 0 →ₗ[R] M) (d : ∀ n : ℕ, P (n+1) →ₗ[R] P n),
      Surjective e ∧ (∀ x, e x = 0 ↔ ∃ y, d 0 y = x) ∧
      ∀ n x, d n x = 0 ↔ ∃ y, d (n+1) y = x

def DegreeShift (R : Type u) [Ring R] :=
  ∀ (P M : Type u) [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
    [Module.Finite R P] [Module.Projective R P] (p : P →ₗ[R] M),
    Surjective p → ∀ n : ℕ, FP R (n+1) M ↔ FP R n (ker p)

def Horseshoe (R : Type u) [Ring R] :=
  ∀ (L M N : Type u) [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (i : L →ₗ[R] M) (p : M →ₗ[R] N),
    Exact i p → ∀ n : ℕ, FP R n L → FP R n N → FP R n M
end FPH
