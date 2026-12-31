import SpectralProtocol
import SpectralDefect
import SpectralCount
import Universality
noncomputable section
namespace Kinetic
open Ising
variable {n : ℕ} [NeZero n] {L : List (X n)}

def ordinary (r : Rates) (ε τ : ℝ) (V : Mat n ℝ) : Protocol n :=
  ⟨sensor,sample r (fun _ => 1) τ,sample r (clock 0 ε) τ,V⟩

def calibrated (r : Rates) (ε τ : ℝ) (i : Fin n) (δ σ : ℝ) : Protocol n :=
  ordinary r ε τ (sample r (clock i δ) σ)

omit [NeZero n] in
theorem clock_nonneg (i : Fin n) (ε : ℝ) (he : -1 < ε) (j : Fin n) : 0 ≤ clock i ε j := by
  unfold clock
  split <;> linarith

theorem ordinary_markov (r : Rates) (ε τ : ℝ) (he : -1 < ε) (ht : 0 < τ)
    {V : Mat n ℝ} (h : Stochastic V) : (ordinary r ε τ V).Markov :=
  ⟨sample_stochastic r _ (fun _ => zero_le_one) τ ht.le,
    sample_stochastic r _ (clock_nonneg 0 ε he) τ ht.le,h⟩

theorem calibrated_markov (r : Rates) (ε τ : ℝ) (he : -1 < ε) (ht : 0 < τ)
    (i : Fin n) (δ σ : ℝ) (hd : -1 < δ) (hs : 0 < σ) :
    (calibrated r ε τ i δ σ).Markov :=
  ordinary_markov r ε τ he ht (sample_stochastic r _ (clock_nonneg i δ hd) σ hs.le)

theorem calibrated_reversible (hn : 6 ≤ n) (r : Rates) (ε τ : ℝ) (i : Fin n) (δ σ : ℝ) :
    (calibrated r ε τ i δ σ).Reversible r :=
  ⟨sample_selfadjoint hn r _ _,sample_selfadjoint hn r _ _,sample_selfadjoint hn r _ _⟩

theorem word_identification (hn : 6 ≤ n) (r : Rates) (ε τ : ℝ) (he : -1 < ε) (ne : ε ≠ 0)
    (ht : 0 < τ) (l : StateList L) (V : Mat n ℝ) (μ ν : Vec n ℝ) :
    let E := ordinary r ε τ V
    ((∀ p, Allowed false p → E.observation L μ p = E.observation L ν p) ↔
      mass realOps μ = mass realOps ν) ∧
    (Descends realOps L V → ((∀ p, Allowed true p → E.observation L μ p = E.observation L ν p) ↔
      mass realOps μ = mass realOps ν)) ∧
    (¬ Descends realOps L V → ((∀ p, Allowed true p → E.observation L μ p = E.observation L ν p) ↔
      μ = ν)) := by
  dsimp only
  simp only [Protocol.observations_iff]
  exact identification hn r ε τ he ne ht L l V μ ν

theorem controlled_equilibrium (hn : 6 ≤ n) (r : Rates) (ε τ : ℝ)
    (he : -1 < ε) (ne : ε ≠ 0) (ht : 0 < τ) (l : StateList L)
    (i : Fin n) (δ σ : ℝ) (hd : -1 < δ) (nd : δ ≠ 0) (hs : 0 < σ)
    (K H : Mat n ℝ) :
    let E := calibrated r ε τ i δ σ
    E.Markov ∧ E.Reversible r ∧
    (E.Indistinguishable r L false K H ↔ pkp L K = pkp L H) ∧
    (rev i ≠ i → (E.Indistinguishable r L true K H ↔ K = H)) := by
  let E := calibrated r ε τ i δ σ
  have a := calibrated_reversible hn r ε τ i δ σ
  have e := equilibrium_tests hn r l (local_recovery n hn r ε τ he ne ht L l) E.V K H
  refine ⟨calibrated_markov r ε τ he ht i δ σ hd hs,a,?_,?_⟩
  · exact (E.indistinguishable_iff r l a false K H).trans e.1
  · intro hnrev
    exact (E.indistinguishable_iff r l a true K H).trans
      (e.2 (mt (pulse_descent n hn r δ σ hd nd hs L l i).mp hnrev))

theorem reverse_stochastic (r : Rates) (K : Mat n ℝ) (h : Stochastic K) :
    Stochastic (adjoint r K) ↔ ∀ i, ∑ j, gibbs r j * K j i = gibbs r i := by
  have nn (i j : X n) : 0 ≤ adjoint r K i j :=
    div_nonneg (mul_nonneg (gibbs_pos r j).le (h.1 j i)) (gibbs_pos r i).le
  simp only [Stochastic,nn,implies_true,true_and]
  simp only [adjoint,← Finset.sum_div,
    div_eq_iff (gibbs_pos r _).ne',one_mul]

omit [NeZero n] in
theorem stochastic_product (l : StateList L) (K H : Mat n ℝ) (k : Stochastic K) (h : Stochastic H) :
    Stochastic (product realOps L K H) := by
  constructor
  · intro i j
    rw [product,sum_eq_Finset L l]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (k.1 _ _) (h.1 _ _)
  · intro i
    simp only [product,sum_eq_Finset L l]
    change ∑ j, ∑ x, K i x * H x j = 1
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,h.2,mul_one,k.2]

omit [NeZero n] in
theorem compression_defect (l : StateList L) (K H : Mat n ℝ) :
    pkp L (product realOps L K H) - product realOps L (pkp L K) (pkp L H) =
      product realOps L (product realOps L (average realOps) K) (residual L H) := by
  unfold residual pkp
  rw [mat_sub l]
  simp only [mat_assoc l]
  rw [← mat_assoc l (average realOps) (average realOps) _,avg_idem l]

theorem equilibrium_control_descent (hn : 6 ≤ n) (r : Rates) (ε τ : ℝ)
    (he : -1 < ε) (ne : ε ≠ 0) (ht : 0 < τ) (l : StateList L)
    (i : Fin n) (δ σ : ℝ) (hd : -1 < δ) (nd : δ ≠ 0) (hs : 0 < σ) (K H : Mat n ℝ) :
    let E := calibrated r ε τ i δ σ
    E.Indistinguishable r L false K H →
    E.Indistinguishable r L false (positiveSquare r L K) (positiveSquare r L H) →
      (Descends realOps L K ↔ Descends realOps L H) := by
  intro E a b
  have x := (controlled_equilibrium hn r ε τ he ne ht l i δ σ hd nd hs K H).2.2.1.mp a
  have y := (controlled_equilibrium hn r ε τ he ne ht l i δ σ hd nd hs _ _).2.2.1.mp b
  rw [equilibrium_descent r l,equilibrium_descent r l,x,y]
end Kinetic
