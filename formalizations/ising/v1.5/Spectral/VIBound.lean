import IsingRankStability
noncomputable section
namespace AuxBound
open Finset SCV.Stat.Calibration
set_option maxHeartbeats 1500000
variable {W D Y K : Type} [Fintype W] [Fintype D] [Fintype Y] [Fintype K]

/-- Pull the two tested input coordinates in front of the output sum. -/
theorem gram_expansion (B : D → K → ℝ) (v : D → ℝ) :
    (∑ k, (∑ i, B i k * v i)^2) =
    ∑ i, ∑ j, (∑ k, B i k * B j k) * (v i * v j) := by
  simp only [sq,sum_mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

theorem data_expansion (A : W → D → Y → ℝ) (v : D → ℝ) :
    (∑ w, ∑ y, (∑ i, A w i y * v i)^2) =
    ∑ i, ∑ j, (∑ w, ∑ y, A w i y * A w j y) * (v i * v j) := by
  simpa only [Fintype.sum_prod_type] using
    gram_expansion (fun (i : D) (p : W × Y) => A p.1 i p.2) v

theorem entry_loss {x y r a b : ℝ} (h : |x - y| ≤ r) :
    y * (a*b) - r / 2 * (a^2 + b^2) ≤ x * (a*b) := by
  have K : |a*b| ≤ (a^2 + b^2) / 2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|a| - |b|),sq_abs a,sq_abs b]
  have H := mul_le_mul h K (abs_nonneg _) ((abs_nonneg _).trans h)
  rw [← abs_mul] at H
  linarith only [(neg_le_abs _).trans H]

theorem total_loss (r : ℝ) (v : D → ℝ) (hv : (∑ i, v i^2) = 1) :
    (∑ i, ∑ j, r / 2 * (v i^2 + v j^2)) = Fintype.card D * r := by
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,hv]
  ring

theorem identity_sum [DecidableEq D] (g : ℝ) (v : D → ℝ) (hv : (∑ i, v i^2) = 1) :
    (∑ i, ∑ j, (if i = j then g else 0) * (v i * v j)) = g := by
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,← sq,← mul_sum,hv,mul_one]

/-- An approximate square-root factor certificate, with entrywise error r.
The normalization is per protocol, before the square root. -/
theorem lower [DecidableEq D] [Nonempty W] (A : W → D → Y → ℝ) (B : D → K → ℝ)
    (g r s : ℝ)
    (close : ∀ i j, |(∑ w, ∑ y, A w i y * A w j y) -
      ((∑ k, B i k * B j k) + if i = j then g else 0)| ≤ r)
    (budget : s^2 * Fintype.card W ≤ g - Fintype.card D * r)
    (v : D → ℝ) (hv : (∑ i, v i^2) = 1) :
    s ≤ output A v := by
  unfold output
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card W : ℝ))).mpr
  rw [data_expansion]
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => entry_loss (a:=v i) (b:=v j) (close i j)))
  simp only [add_mul,sum_sub_distrib,sum_add_distrib] at h
  rw [← gram_expansion,identity_sum _ _ hv,total_loss _ _ hv] at h
  have hn : 0 ≤ ∑ k, (∑ i, B i k * v i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [h,hn,budget]

theorem margin (A : Fin 79 → Fin 64 → (Fin 7 × Fin 7) → ℝ)
    (F : Fin 64 → Fin 64 → ℝ)
    (h : ∀ i j, |(∑ w, ∑ y, A w i y * A w j y) -
      ((∑ k, F i k * F j k) + if i=j then (79*(20395/10000000:ℝ)^2 + 1/10^11) else 0)| ≤ 2/10^14) :
    ∀ v : Fin 64 → ℝ, (∑ i, v i ^ 2) = 1 → 20395/10000000 ≤ output A v := by
  apply lower A F _ _ _ h
  norm_num

theorem stable (A : Fin 79 → Fin 64 → (Fin 7 × Fin 7) → ℝ)
    (F : Fin 64 → Fin 64 → ℝ)
    (h : ∀ i j, |(∑ w, ∑ y, A w i y * A w j y) -
      ((∑ k, F i k * F j k) + if i=j then (79*(20395/10000000:ℝ)^2 + 1/10^11) else 0)| ≤ 2/10^14)
    (B : Fin 79 → Fin 64 → (Fin 7 × Fin 7) → ℝ) (δ : ℝ)
    (p : 0 ≤ δ) (k : δ ≤ 424/1000000)
    (b : ∀ w d, ∑ y, |A w d y - B w d y| ≤ 4*(3/20)*δ)
    (v : Fin 64 → ℝ) (kernel : ∀ w y, ∑ d, B w d y * v d = 0) : v = 0 :=
  rank_stability A B _ (margin A F h)
    (revised_margin (Fintype.card_fin 64) (A-B) δ p k b) v kernel

/-- Integer factors are expressed in the same 10^26 units as the evaluated vectors. -/
theorem convertInt (g : ℕ) (u v : Fin 64 → ℤ) (i j : Fin 64)
    (h : |(g : ℤ) - ((∑ k, u k * v k) + if i=j then 79*20395^2*10^38+10^41 else 0)| ≤ 10^38) :
    |(g : ℝ)/10^52 - ((∑ k, ((u k : ℝ)/10^26)*((v k : ℝ)/10^26)) +
      if i=j then 79*(20395/10000000:ℝ)^2 + 1/10^11 else 0)| ≤ 1/10^14 := by
  have hh : |(g : ℝ) - ((∑ k, (u k : ℝ) * (v k : ℝ)) +
      if i=j then 79*20395^2*10^38+10^41 else 0)| ≤ 10^38 := by
    exact_mod_cast h
  have grid : ∀ k, ((u k : ℝ)/10^26)*((v k : ℝ)/10^26) =
      (u k : ℝ) * (v k : ℝ) / 10^52 := by
    intro k
    rw [div_mul_div_comm]
    norm_num
  have shift : (if i=j then 79*(20395/10000000:ℝ)^2 + 1/10^11 else 0) =
      (if i=j then 79*20395^2*10^38+10^41 else 0) / (10:ℝ)^52 := by
    split <;> norm_num
  simp_rw [grid]
  rw [← sum_div,shift,← add_div,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<10^52)]
  exact (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ)≤10^52)).trans (by norm_num)

end AuxBound
