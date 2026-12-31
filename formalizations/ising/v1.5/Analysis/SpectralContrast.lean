import SpectralOperational
noncomputable section
namespace Kinetic
open Ising
variable {n : ℕ} {L : List (X n)}

theorem averaging_stochastic (n : ℕ) : Stochastic (average realOps : Mat n ℝ) := by
  have two : half realOps * ((1 : ℝ) + 1) = 1 := Classical.choose_spec realOps.half
  have pos : 0 ≤ half realOps := by linarith
  constructor
  · intro i j
    unfold average
    apply mul_nonneg pos
    apply add_nonneg <;> split <;> first | exact le_rfl | exact zero_le_one
  · intro i
    have eq (j : X n) : average realOps i j = half realOps * ((if i = j then (1:ℝ) else 0) +
      (if reflect i = j then 1 else 0)) := by unfold average; split_ifs <;> rfl
    simp only [eq]
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    simpa using two

theorem compressed_stochastic (l : StateList L) {K : Mat n ℝ} (k : Stochastic K) :
    Stochastic (pkp L K) :=
  stochastic_product l _ _ (averaging_stochastic n) (stochastic_product l _ _ k (averaging_stochastic n))

theorem compressed_right (l : StateList L) (K : Mat n ℝ) :
    product realOps L (pkp L K) (average realOps) = pkp L K := by
  unfold pkp
  rw [mat_assoc l,mat_assoc l,avg_idem l]

theorem compressed_idem (l : StateList L) (K : Mat n ℝ) :
    pkp L (pkp L K) = pkp L K := by
  change product realOps L (average realOps) (product realOps L (pkp L K) (average realOps)) = _
  rw [compressed_right l]
  unfold pkp
  rw [← mat_assoc l,avg_idem l]

theorem compressed_descends (l : StateList L) (K : Mat n ℝ) :
    Descends realOps L (pkp L K) :=
  (compressed_idem l K).trans (compressed_right l K).symm

variable [NeZero n]

theorem compressed_reversible (r : Rates) (l : StateList L) {K : Mat n ℝ} (rev : adjoint r K = K) :
    adjoint r (pkp L K) = pkp L K := by
  unfold pkp
  rw [adjoint_mul r L l,adjoint_mul r L l,adjoint_avg,rev,mat_assoc l]

theorem comparison (r : Rates) (l : StateList L) {K : Mat n ℝ} (k : Stochastic K)
    (rev : adjoint r K = K) (d : ¬ Descends realOps L K) :
    Stochastic (pkp L K) ∧ adjoint r (pkp L K) = pkp L K ∧ Descends realOps L (pkp L K) ∧
    pkp L K = pkp L (pkp L K) ∧
    pkp L (product realOps L K K) ≠ pkp L (product realOps L (pkp L K) (pkp L K)) := by
  have v := compressed_reversible r l rev
  have w := compressed_descends l K
  refine ⟨compressed_stochastic l k,v,w,(compressed_idem l K).symm,?_⟩
  intro eq
  apply d
  rw [reversible_repetition r l K rev,eq,(reversible_repetition r l _ v).mp w,compressed_idem l]

theorem two_interventions (hn : 6 ≤ n) (r : Rates) (ε τ : ℝ)
    (he : -1 < ε) (ne : ε ≠ 0) (ht : 0 < τ) (l : StateList L)
    (i : Fin n) (δ σ : ℝ) (hd : -1 < δ) (nd : δ ≠ 0) (hs : 0 < σ)
    (i' : rev i ≠ i) :
    let E := calibrated r ε τ i δ σ
    let K := sample r (clock i δ) σ
    let H := pkp L K
    Stochastic K ∧ Stochastic H ∧ adjoint r K = K ∧ adjoint r H = H ∧
      ¬ Descends realOps L K ∧ Descends realOps L H ∧ E.Indistinguishable r L false K H ∧
      ¬ E.Indistinguishable r L false (product realOps L K K) (product realOps L H H) := by
  intro E K H
  have d := mt (pulse_descent n hn r δ σ hd nd hs L l i).mp i'
  have k := sample_stochastic r _ (clock_nonneg i δ hd) σ hs.le
  have rev := sample_selfadjoint hn r (clock i δ) σ
  obtain ⟨s,a,b,c,e⟩ := comparison r l k rev d
  exact ⟨k,s,rev,a,d,b,(controlled_equilibrium hn r ε τ he ne ht l i δ σ hd nd hs K H).2.2.1.mpr c,
    mt (controlled_equilibrium hn r ε τ he ne ht l i δ σ hd nd hs _ _).2.2.1.mp e⟩
end Kinetic
