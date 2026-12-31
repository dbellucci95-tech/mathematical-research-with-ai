import LayerStep
import Spectral
noncomputable section
namespace Kinetic.Layer.Zero
open Ising
open scoped Classical
variable {n : ℕ}

abbrev Tags (n : ℕ) := Finset (Fin n)
abbrev Data (T : Tags n) := (↥T → Bool) × Fin (Tᶜ.card + 1)

def info (T : Tags n) (x : X n) : Data T :=
  (fun i => x i.val, ⟨(Tᶜ.filter fun i => x i = true).card,
    Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩)

def constSpace (T : Tags n) : Submodule ℝ (F n) where
  carrier := {f | ∀ x y, info T x = info T y → f x = f y}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun {_ _} a b x y e => congrArg₂ (· + ·) (a x y e) (b x y e)
  smul_mem' := fun a _ h x y e => congrArg (a * ·) (h x y e)

def c (b : ℝ) (u : Bool) := (1 + Real.exp (2*s u*b))⁻¹
def site (b : ℝ) (i : Fin n) : M n :=
  tf i (fun x => c b (x i)) - D (fun x => c b (x i))
def gen (b : ℝ) (w : Fin n → ℝ) : M n := ∑ i, w i • site b i
def step (b τ : ℝ) (w : Fin n → ℝ) : M n :=
  (NormedSpace.exp ℝ (τ • Matrix.of (gen b w)) : Matrix (X n) (X n) ℝ)

inductive Hist (T : Tags n) (L : List (X n)) (b ε τ : ℝ) : F n → Prop where
| start : Hist T L b ε τ (fun _ => 1)
| observe {f} (a : ℤ) : Hist T L b ε τ f →
    Hist T L b ε τ (act realOps L (level realOps sensor a) f)
| base {f} : Hist T L b ε τ f → Hist T L b ε τ (act realOps L (step b τ (fun _ => 1)) f)
| tag {f} (i : Fin n) (hi : i ∈ T) : Hist T L b ε τ f →
    Hist T L b ε τ (act realOps L (step b τ (clock i ε)) f)

def span (T : Tags n) (L : List (X n)) (b ε τ : ℝ) :=
  Submodule.span ℝ { f | Hist T L b ε τ f }

def Classification := ∀ n : ℕ, ∀ T : Tags n, ∀ L : List (X n), StateList L →
    ∀ b ε τ : ℝ, -1 < ε → ε ≠ 0 → 0 < τ →
      span T L b ε τ = constSpace T ∧
        Module.finrank ℝ (span T L b ε τ) = 2^T.card * (n - T.card + 1)

end Kinetic.Layer.Zero
