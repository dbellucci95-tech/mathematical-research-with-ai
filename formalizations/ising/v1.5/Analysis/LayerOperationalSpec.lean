import ClockSpec
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ}

def dplus (n : ℕ) := (2^n + 2^(n/2+1))/2

/-- An observation has no interval cost. Either ordinary transition and the
    single permitted extra kernel cost one each. -/
inductive Bounded (L : List (X n)) (T U K : Mat n ℝ) : Bool → ℕ → Vec n ℝ → Prop where
| start {b} : Bounded L T U K b 0 (fun _ => 1)
| more {b j f} : Bounded L T U K b j f → Bounded L T U K b (j+1) f
| observe {b j f} (a : ℤ) : Bounded L T U K b j f →
    Bounded L T U K b j (act realOps L (level realOps sensor a) f)
| base {b j f} : Bounded L T U K b j f →
    Bounded L T U K b (j+1) (act realOps L T f)
| tag {b j f} : Bounded L T U K b j f →
    Bounded L T U K b (j+1) (act realOps L U f)
| insert {j f} : Bounded L T U K false j f →
    Bounded L T U K true (j+1) (act realOps L K f)

def space (L : List (X n)) (T U K : Mat n ℝ) (b : Bool) (j : ℕ) :=
  Submodule.span ℝ { f | Bounded L T U K b j f }

def Operational := ∀ n : ℕ, ∀ [NeZero n], 6 ≤ n → ∀ (r : Rates) (ε τ : ℝ),
    -1 < ε → ε ≠ 0 → 0 < τ → ∀ L : List (X n), StateList L →
    let T := sample r (fun _ => 1) τ
    let U := sample r (clock 0 ε) τ
    (∀ M, MagnetizationAlgebra realOps laws.toCoordinates L sensor T U M ↔
      Equivariance M) ∧
    (∀ K : Mat n ℝ,
      (∀ f, Likelihood realOps L sensor T U K false f ↔ Symmetric f) ∧
      (∀ f, Likelihood realOps L sensor T U K true f ↔ Symmetric f ∨ ¬ Descends realOps L K) ∧
      (∀ p q, (SameHistoryLaw realOps L sensor T U K false p q ↔ mass realOps p = mass realOps q) ∧
      (Descends realOps L K → (SameHistoryLaw realOps L sensor T U K true p q ↔
        mass realOps p = mass realOps q)) ∧
      (¬ Descends realOps L K → (SameHistoryLaw realOps L sensor T U K true p q ↔ p = q))) ∧
      (∀ E, (Strong realOps L sensor T U E ↔ E = Eq ∨ E = orbit) ∧
        (Strong realOps L sensor T U E ∧ Preserves realOps L K (ConstOn E) ↔
          E = Eq ∨ E = orbit ∧ Descends realOps L K))) ∧
    (∀ δ σ : ℝ, -1 < δ → δ ≠ 0 → 0 < σ → ∀ k : Fin n, ∀ p q,
      let K := sample r (clock k δ) σ
      (SameHistoryLaw realOps L sensor T U K true p q ↔
        if rev k = k then mass realOps p = mass realOps q else p = q))

def Horizons := ∀ n : ℕ, ∀ [NeZero n], 6 ≤ n → ∀ (r : Rates) (ε τ : ℝ),
    -1 < ε → ε ≠ 0 → 0 < τ → ∀ L : List (X n), StateList L →
    let T := sample r (fun _ => 1) τ
    let U := sample r (clock 0 ε) τ
    ∀ K : Mat n ℝ, Module.finrank ℝ (space L T U K false 0) = n+1 ∧
      (∀ f, f ∈ space L T U K false (dplus n - n - 1) ↔ Symmetric f) ∧
      (¬ Descends realOps L K → space L T U K true (2^n - n - 1) = ⊤)
end Kinetic.Layer
