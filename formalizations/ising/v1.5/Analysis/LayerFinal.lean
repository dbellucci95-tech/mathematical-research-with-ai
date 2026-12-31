import LayerDimensionBlocks
import LayerWords
import Universality
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ}

theorem main_operational : Operational := operational main_equality
theorem main_horizons : Horizons := horizons main_equality

def P (n : ℕ) : Square n := (2 : ℝ)⁻¹ • (1 + Matrix.of (permutation realOps))

theorem average_matrix (n : ℕ) : Matrix.of (average (n:=n) realOps) = P n := by
  have t := halving laws 1
  change half realOps * (1+1) = 1 at t
  have p : half realOps = (2:ℝ)⁻¹ := by norm_num; linarith
  ext i j
  simp [average,p,P,realOps,permutation,Matrix.one_apply]
  exact Or.inl p

theorem descends_matrix {L : List (X n)} (l : StateList L) (K : Square n) :
    Descends realOps L K ↔ (1-P n)*K*P n = 0 := by
  unfold Descends
  rw [product_eq_matrix L l,product_eq_matrix L l]
  change Matrix.of (average realOps) * (K * Matrix.of (average realOps)) = K * Matrix.of (average realOps) ↔ _
  rw [average_matrix,sub_mul,one_mul,sub_mul,sub_eq_zero,mul_assoc,eq_comm]

section
variable [NeZero n] (hn : 6 ≤ n) (r : Rates) (ε τ : ℝ)
  (he : -1 < ε) (ne : ε ≠ 0) (ht : 0 < τ) (L : List (X n)) (l : StateList L)
include hn he ne ht l
local notation "T" => sample r (fun _ => 1) τ
local notation "U" => sample r (clock 0 ε) τ

theorem main_blocks (M : Square n) :
    MagnetizationAlgebra realOps laws.toCoordinates L sensor T U M ↔ M ∈ (blockMap n).range :=
  actual_blocks main_equality hn r ε τ he ne ht L l M

theorem insertion (K : Square n) (f : Vec n ℝ) :
    Likelihood realOps L sensor T U K true f ↔ Ising.Symmetric f ∨ (1-P n)*K*P n ≠ 0 := by
  rw [ne_eq,← not_congr (descends_matrix l K)]
  exact (history_span hn r ε τ he ne ht L l K).2 f

theorem bounded_identification (K : Mat n ℝ) (μ ν : Vec n ℝ) :
    (tests L T U K false (dplus n-n-1) μ ν ↔ mass realOps μ = mass realOps ν) ∧
    (¬ Descends realOps L K → (tests L T U K true (2^n-n-1) μ ν ↔ μ = ν)) := by
  have t := (main_horizons n hn r ε τ he ne ht L l K).2
  constructor
  · rw [tests_iff,massIffEven laws l]
    exact forall_congr' (fun f => imp_congr (t.1 f) Iff.rfl)
  intro h
  rw [tests_iff,t.2 h]
  constructor
  · intro a
    funext x
    have e := a (point realOps x) Submodule.mem_top
    rwa [expectPoint realOps l,expectPoint realOps l] at e
  rintro rfl _ _
  rfl
end
end Kinetic.Layer
