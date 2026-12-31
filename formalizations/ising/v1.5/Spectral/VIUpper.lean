import VIBound
noncomputable section
namespace AuxBound
open Finset SCV.Stat.Calibration
set_option maxHeartbeats 1500000
variable {W D Y K : Type} [Fintype W] [Fintype D] [Fintype Y] [Fintype K]

theorem entry_gain {x y r a b : ℝ} (h : |x - y| ≤ r) :
    x * (a*b) ≤ y * (a*b) + r / 2 * (a^2 + b^2) := by
  apply sub_le_iff_le_add.mp
  rw [abs_sub_comm] at h
  exact entry_loss h

/-- A unit input with small energy in the integer factor gives an upper
bound for the least singular value of the normalized real matrix. -/
theorem witness_estimate [DecidableEq D] [Nonempty W] (A : W → D → Y → ℝ)
    (F : D → K → ℝ) (g r s : ℝ)
    (close : ∀ i j, |(∑ w, ∑ y, A w i y * A w j y) -
      ((∑ k, F i k * F j k) + if i = j then g else 0)| ≤ r)
    (v : D → ℝ) (hv : (∑ i, v i^2) = 1) (pos : 0 < s)
    (budget : (∑ k, (∑ i, F i k * v i)^2) + g + Fintype.card D * r <
      s^2 * Fintype.card W) : output A v < s := by
  unfold output
  apply (Real.sqrt_lt' pos).mpr
  apply (div_lt_iff₀ (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card W : ℝ))).mpr
  rw [data_expansion]
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => entry_gain (a:=v i) (b:=v j) (close i j)))
  simp only [add_mul,sum_add_distrib] at h
  rw [← gram_expansion,identity_sum _ _ hv,total_loss _ _ hv] at h
  exact h.trans_lt budget

theorem integer_witness (f : D → K → ℤ) (z : D → ℤ) (c : ℤ)
    (small : (∑ k, (∑ i, f i k * z i)^2) < c * (∑ i, (z i)^2)) :
    ∃ v : D → ℝ, (∑ i, v i^2) = 1 ∧
      (∑ k, (∑ i, ((f i k : ℝ)/10^26)*v i)^2) < (c:ℝ) / 10^52 := by
  have E : (∑ k, (∑ i, (f i k : ℝ) * (z i : ℝ))^2) <
      (c:ℝ) * (∑ i, (z i:ℝ)^2) := by exact_mod_cast small
  have p : 0 < (∑ i, (z i:ℝ)^2) := by
    have le : 0 ≤ (∑ i, (z i:ℝ)^2) := sum_nonneg fun _ _ => sq_nonneg _
    apply lt_of_le_of_ne le
    intro eq
    rw [←eq,mul_zero] at E
    exact (not_lt.mpr (sum_nonneg fun _ _ => sq_nonneg _)) E
  let d := Real.sqrt (∑ i, (z i:ℝ)^2)
  have pd : 0 < d := Real.sqrt_pos.mpr p
  have ds : d^2 = (∑ i, (z i:ℝ)^2) := Real.sq_sqrt p.le
  refine ⟨fun i => (z i:ℝ)/d,?_,?_⟩
  · simp only [div_pow,←sum_div,ds,div_self p.ne']
  · simp only [div_mul_div_comm,←sum_div,div_pow,mul_pow,ds]
    rw [←pow_mul]
    apply (div_lt_iff₀ (mul_pos (by norm_num) p)).mpr
    rw [←mul_assoc,div_mul_cancel₀ _ (by norm_num)]
    exact E

theorem upper (A : Fin 79 → Fin 64 → (Fin 7 × Fin 7) → ℝ)
    (f : Fin 64 → Fin 64 → ℤ) (z : Fin 64 → ℤ)
    (h : ∀ i j, |(∑ w, ∑ y, A w i y * A w j y) -
      ((∑ k, ((f i k : ℝ)/10^26) * ((f j k : ℝ)/10^26)) +
        if i=j then (79*(20395/10000000:ℝ)^2 + 1/10^11) else 0)| ≤ 2/10^14)
    (small : (∑ k, (∑ i, f i k * z i)^2) < 7*10^44 * (∑ i, (z i)^2)) :
    ∃ v : Fin 64 → ℝ, (∑ i, v i^2) = 1 ∧ output A v < 203972/100000000 := by
  obtain ⟨v,hv,he⟩ := integer_witness f z _ small
  refine ⟨v,hv,witness_estimate A (fun i k => (f i k:ℝ)/10^26) _ _ _ h v hv
    (by norm_num) ?_⟩
  norm_num only [Fintype.card_fin,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Nat.cast_ofNat] at he ⊢
  linarith only [he]

end AuxBound
