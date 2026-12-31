import IsingVIAuxRisk
noncomputable section
namespace SCVI.Risk
open Ising Finset
open scoped Classical
variable {D S : Type} [Fintype D] [Nonempty D] [Fintype S] {k : ℕ}

/-- The product data law is the pushforward of a uniform vector of pair indices. -/
theorem iid (b : D → Bool) (x : Fin k → D × Bool) :
    (∏ j, secret b (x j)) =
      ∑ t : Fin k → D, if data b t = x then (1:ℝ)/Fintype.card (Fin k → D) else 0 := by
  let f := fun j i => if (i,b i) = x j then (1:ℝ)/Fintype.card D else 0
  calc
    _ = ∏ j, ∑ i, f j i := prod_congr rfl fun j _ => (draw_law b (x j)).symm
    _ = _ := by
      rw [Fintype.prod_sum (κ:=fun _ => D) f]
      refine sum_congr rfl fun t _ => ?_
      by_cases e : data b t = x
      · subst x
        simp [f,data,Fintype.card_fun]
      · rw [if_neg e]
        obtain ⟨j,h⟩ : ∃ j, (t j, b (t j)) ≠ x j := by
          by_contra! h
          exact e (funext h)
        exact prod_eq_zero (mem_univ j) (if_neg h)

theorem product_risk (g : S → Estimator D k) (m : S → ℝ) (b : D → Bool) :
    risk g m b = ∑ x, (∏ j : Fin k, secret b (x j)) *
      ∑ s, m s * ((∑ z, |secret b z - g s x z|)/2) := by
  simp_rw [iid,Finset.sum_mul]
  rw [Finset.sum_comm (s:=univ) (t:=univ) (f:=fun (x : Fin k → D × Bool) (t : Fin k → D) =>
    (if data b t = x then (1:ℝ)/Fintype.card (Fin k → D) else 0) *
      ∑ s, m s * ((∑ z, |secret b z - g s x z|)/2))]
  unfold risk
  rw [Finset.sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_eq_single (data b t)]
  · rw [if_pos rfl,one_div,mul_comm,← div_eq_mul_inv]
    rfl
  · intro y _ h
    rw [if_neg (Ne.symm h),zero_mul]
  · simp

theorem exponential_iid {n : ℕ} (g : S → Estimator (X n) k) (m : S → ℝ)
    (nn : ∀ s, 0 ≤ m s) (norm : ∑ s, m s = 1) (budget : 2 * k ≤ 2 ^ n) :
    ∃ p : X n × Bool → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧
      1/4 ≤ ∑ x, (∏ j : Fin k, p (x j)) * ∑ s, m s * ((∑ z, |p z - g s x z|)/2) := by
  obtain ⟨b,h⟩ := exponential g m nn norm budget
  rw [product_risk] at h
  exact ⟨secret b,(secret_law b).1,(secret_law b).2,h⟩
end SCVI.Risk
