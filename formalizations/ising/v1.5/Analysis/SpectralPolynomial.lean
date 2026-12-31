import Spectral
noncomputable section
namespace Kinetic
open Ising
variable {α : Type} [Fintype α] [DecidableEq α]

theorem two_polynomials (S H : Matrix α α ℝ)
    (test : ∀ A : Subalgebra ℝ (Matrix α α ℝ), S ∈ A ↔ H ∈ A) :
    Algebra.adjoin ℝ {S} = Algebra.adjoin ℝ {H} ∧
    (∃ p : Polynomial ℝ, Polynomial.aeval S p = H) ∧
    (∃ q : Polynomial ℝ, Polynomial.aeval H q = S) := by
  have hs : S ∈ Algebra.adjoin ℝ {H} := (test _).mpr (Algebra.subset_adjoin (Set.mem_singleton _))
  have hh : H ∈ Algebra.adjoin ℝ {S} := (test _).mp (Algebra.subset_adjoin (Set.mem_singleton _))
  refine ⟨le_antisymm (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hs))
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hh)),?_,?_⟩
  · rwa [Algebra.adjoin_singleton_eq_range_aeval,AlgHom.mem_range] at hh
  · rwa [Algebra.adjoin_singleton_eq_range_aeval,AlgHom.mem_range] at hs

theorem selfadjoint_algebra (H : Matrix α α ℝ) (h : H.IsHermitian) (τ : ℝ) (t : 0 < τ) :
    Algebra.adjoin ℝ {NormedSpace.exp ℝ (τ • H)} = Algebra.adjoin ℝ {H} :=
  (two_polynomials _ _ (fun A => hermitian_recovery A H h τ t)).1

theorem similar_algebra (H : Matrix α α ℝ) (U : (Matrix α α ℝ)ˣ)
    (h : (rotate U H).IsHermitian) (τ : ℝ) (t : 0 < τ) :
    Algebra.adjoin ℝ {NormedSpace.exp ℝ (τ • H)} = Algebra.adjoin ℝ {H} :=
  (two_polynomials _ _ (fun A => similar_recovery A H U h τ t)).1

theorem sampled_polynomials {n : ℕ} [NeZero n] (hn : 6 ≤ n) (r : Rates) (w : Fin n → ℝ)
    (τ : ℝ) (t : 0 < τ) :
    (∃ p : Polynomial ℝ, Polynomial.aeval (Matrix.of (sample r w τ)) p = Matrix.of (Q r w)) ∧
    (∃ q : Polynomial ℝ, Polynomial.aeval (Matrix.of (Q r w)) q = Matrix.of (sample r w τ)) :=
  (two_polynomials _ _ (fun A => similar_recovery A _ (W r) (q_hermitian hn r w) τ t)).2
end Kinetic
