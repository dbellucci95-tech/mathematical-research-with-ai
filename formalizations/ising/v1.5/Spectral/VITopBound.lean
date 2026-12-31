import VIBin
noncomputable section
namespace AuxBound
open Finset SCV.Stat.Calibration
set_option maxHeartbeats 1500000

/-- Two integer factors certify that their summed Gram matrices nearly
equal the indicated scalar matrix in the same grid units. -/
theorem cap_real (f u : Fin 64 → Fin 64 → ℤ)
    (cap : ∀ i j : Fin 64, |(∑ k, f i k * f j k) + (∑ k, u i k * u j k) -
      (if i=j then 31665897*10^47 else 0)| ≤ 10^38)
    (i j : Fin 64) :
    |(∑ k, ((f i k : ℝ)/10^26)*((f j k : ℝ)/10^26)) +
      (∑ k, ((u i k : ℝ)/10^26)*((u j k : ℝ)/10^26)) -
      (if i=j then 31665897/10^5 else 0)| ≤ 1/10^14 := by
  have hh : |(∑ k, (f i k : ℝ) * (f j k : ℝ)) + (∑ k, (u i k : ℝ) * (u j k : ℝ)) -
      (if i=j then 31665897*10^47 else 0)| ≤ 10^38 := by
    exact_mod_cast cap i j
  have grid : ∀ x y : ℝ, (x/10^26)*(y/10^26) = x*y/10^52 := by
    intro x y
    rw [div_mul_div_comm]
    norm_num
  have scalar : (if i=j then (31665897:ℝ)/10^5 else 0) =
      (if i=j then 31665897*10^47 else 0) / (10:ℝ)^52 := by
    split <;> norm_num
  simp_rw [grid]
  rw [← sum_div,← sum_div,scalar,← add_div,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<10^52)]
  exact (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ)≤10^52)).trans (by norm_num)

theorem top_energy {W D Y K : Type} [Fintype W] [Fintype D] [Fintype Y] [Fintype K]
    [DecidableEq D] (A : W → D → Y → ℝ) (U : D → K → ℝ) (g r : ℝ)
    (close : ∀ i j, |(∑ w, ∑ y, A w i y * A w j y) -
      ((if i = j then g else 0) - (∑ k, U i k * U j k))| ≤ r)
    (v : D → ℝ) (hv : (∑ i, v i^2) = 1) :
    (∑ w, ∑ y, (∑ i, A w i y * v i)^2) ≤ g + Fintype.card D * r := by
  rw [data_expansion]
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => entry_gain (a:=v i) (b:=v j) (close i j)))
  simp only [sub_mul,sum_sub_distrib,sum_add_distrib] at h
  rw [← gram_expansion,identity_sum _ _ hv,total_loss _ _ hv] at h
  have hn : 0 ≤ ∑ k, (∑ i, U i k * v i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [h,hn]

theorem top_bound (A : Fin 79 → Fin 64 → (Fin 7 × Fin 7) → ℝ)
    (f u : Fin 64 → Fin 64 → ℤ)
    (h : ∀ i j, |(∑ w, ∑ y, A w i y * A w j y) -
      ((∑ k, ((f i k : ℝ)/10^26) * ((f j k : ℝ)/10^26)) +
        if i=j then (79*(20395/10000000:ℝ)^2 + 1/10^11) else 0)| ≤ 2/10^14)
    (cap : ∀ i j : Fin 64, |(∑ k, f i k * f j k) + (∑ k, u i k * u j k) -
      (if i=j then 31665897*10^47 else 0)| ≤ 10^38) :
    ∀ v : Fin 64 → ℝ, (∑ i, v i^2) = 1 →
      Real.sqrt 79 * output A v < 177949235/10000000 := by
  intro v hv
  let g : ℝ := 31665897/10^5 + (79*(20395/10000000)^2 + 1/10^11)
  let U := fun i k => (u i k:ℝ)/10^26
  have close : ∀ i j, |(∑ w, ∑ y, A w i y * A w j y) -
      ((if i=j then g else 0) - (∑ k, U i k * U j k))| ≤ 3/10^14 := by
    intro i j
    have H := h i j
    have C := cap_real f u cap i j
    unfold U g
    by_cases eq : i = j
    · simp only [if_pos eq] at H C ⊢
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp H).1,(abs_le.mp H).2,(abs_le.mp C).1,(abs_le.mp C).2]
    · simp only [if_neg eq] at H C ⊢
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp H).1,(abs_le.mp H).2,(abs_le.mp C).1,(abs_le.mp C).2]
  have E := top_energy A U g _ close v hv
  unfold output
  rw [Fintype.card_fin,Nat.cast_ofNat,← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 79),
    mul_div_cancel₀ _ (by norm_num)]
  apply (Real.sqrt_lt' (by norm_num)).mpr
  exact E.trans_lt (by norm_num [g])

end AuxBound
