import VIBin
noncomputable section
namespace AuxBound
open Finset SCV.Stat.Calibration
set_option maxHeartbeats 1500000

theorem max_exists {D W Y : Type} [Fintype W] [Fintype D] [Fintype Y]
    (A : W → D → Y → ℝ) (u : D → ℝ) (hu : (∑ i, u i^2) = 1) :
    ∃ v : D → ℝ, (∑ i, v i^2) = 1 ∧ ∀ x : D → ℝ, (∑ i, x i^2) = 1 →
      output A x ≤ output A v := by
  let S := {v : D → ℝ | (∑ i, v i^2) = 1}
  have H : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  have B : S ⊆ Set.Icc (fun _ => -1) (fun _ => 1) := by
    intro x hx
    have Hx : ∀ i, |x i| ≤ 1 := by
      intro i
      have l : x i ^ 2 ≤ 1 := (single_le_sum (f:=fun i => x i^2)
        (fun i _ => sq_nonneg _) (mem_univ i)).trans_eq hx
      nlinarith only [sq_abs (x i),l,sq_nonneg (|x i| - 1)]
    exact ⟨fun i => (abs_le.mp (Hx i)).1,fun i => (abs_le.mp (Hx i)).2⟩
  have K : IsCompact S := isCompact_Icc.of_isClosed_subset H B
  have L : Continuous (output A) := by
    unfold output
    fun_prop
  obtain ⟨v,hv,m⟩ := K.exists_isMaxOn ⟨u,hu⟩ L.continuousOn
  exact ⟨v,hv,fun _ e => m e⟩

variable {W D Y K : Type} [Fintype W] [Fintype D] [Fintype Y] [Fintype K]

theorem raw_output [Nonempty W] (A : W → D → Y → ℝ) (v : D → ℝ) :
    Real.sqrt (Fintype.card W) * output A v =
      Real.sqrt (∑ w, ∑ y, (∑ i, A w i y * v i)^2) := by
  have hw : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  rw [output,←Real.sqrt_mul hw.le,mul_div_cancel₀ _ hw.ne']

theorem raw_top_estimate [DecidableEq D] [Nonempty W] (A : W → D → Y → ℝ)
    (F : D → K → ℝ) (g r s : ℝ)
    (close : ∀ i j, |(∑ w, ∑ y, A w i y * A w j y) -
      ((∑ k, F i k * F j k) + if i = j then g else 0)| ≤ r)
    (v : D → ℝ) (hv : (∑ i, v i^2) = 1)
    (budget : s^2 < (∑ k, (∑ i, F i k * v i)^2) + g - Fintype.card D * r) :
    s < Real.sqrt (Fintype.card W) * output A v := by
  rw [raw_output, data_expansion]
  apply Real.lt_sqrt_of_sq_lt
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => entry_loss (a:=v i) (b:=v j) (close i j)))
  simp only [add_mul,sum_sub_distrib,sum_add_distrib] at h
  rw [←gram_expansion,identity_sum _ _ hv,total_loss _ _ hv] at h
  exact budget.trans_le h

theorem integer_top (f : D → K → ℤ) (z : D → ℤ) (c : ℤ)
    (large : c * (∑ i, (z i)^2) < (∑ k, (∑ i, f i k * z i)^2)) :
    ∃ v : D → ℝ, (∑ i, v i^2) = 1 ∧
      (c:ℝ) / 10^52 < (∑ k, (∑ i, ((f i k : ℝ)/10^26)*v i)^2) := by
  have E : (c:ℝ) * (∑ i, (z i:ℝ)^2) <
      (∑ k, (∑ i, (f i k : ℝ) * (z i : ℝ))^2) := by exact_mod_cast large
  have p : 0 < (∑ i, (z i:ℝ)^2) := by
    have le : 0 ≤ (∑ i, (z i:ℝ)^2) := sum_nonneg fun _ _ => sq_nonneg _
    apply lt_of_le_of_ne le
    intro eq
    have zz : ∀ i, (z i : ℝ) = 0 := by
      intro i
      have l : (z i:ℝ)^2 ≤ 0 := (single_le_sum (f:=fun i => (z i:ℝ)^2)
        (fun i _ => sq_nonneg _) (mem_univ i)).trans_eq eq.symm
      nlinarith only [l]
    simp [zz] at E
  let d := Real.sqrt (∑ i, (z i:ℝ)^2)
  have ds : d^2 = (∑ i, (z i:ℝ)^2) := Real.sq_sqrt p.le
  refine ⟨fun i => (z i:ℝ)/d,?_,?_⟩
  · simp only [div_pow,←sum_div,ds,div_self p.ne']
  · simp only [div_mul_div_comm,←sum_div,div_pow,mul_pow,ds]
    rw [←pow_mul]
    apply (lt_div_iff₀ (mul_pos (by norm_num) p)).mpr
    rw [←mul_assoc,div_mul_cancel₀ _ (by norm_num)]
    exact E

theorem top_witness (A : Fin 79 → Fin 64 → (Fin 7 × Fin 7) → ℝ)
    (f : Fin 64 → Fin 64 → ℤ) (z : Fin 64 → ℤ)
    (h : ∀ i j, |(∑ w, ∑ y, A w i y * A w j y) -
      ((∑ k, ((f i k : ℝ)/10^26) * ((f j k : ℝ)/10^26)) +
        if i=j then (79*(20395/10000000:ℝ)^2 + 1/10^11) else 0)| ≤ 2/10^14)
    (large : 31665895 * 10^47 * (∑ i, (z i)^2) < (∑ k, (∑ i, f i k * z i)^2)) :
    ∃ v : Fin 64 → ℝ, (∑ i, v i^2) = 1 ∧
      (∀ x : Fin 64 → ℝ, (∑ i, x i^2) = 1 → output A x ≤ output A v) ∧
      177949225/10000000 < Real.sqrt 79 * output A v := by
  obtain ⟨u,hu,he⟩ := integer_top f z _ large
  obtain ⟨v,hv,m⟩ := max_exists A u hu
  refine ⟨v,hv,m,lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (m u hu) (Real.sqrt_nonneg _))⟩
  have q : 177949225/10000000 < Real.sqrt (Fintype.card (Fin 79)) * output A u := by
    apply raw_top_estimate A (fun i k => (f i k:ℝ)/10^26) _ _ _ h u hu
    norm_num only [Fintype.card_fin,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Nat.cast_ofNat] at he ⊢
    linarith only [he]
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using q

end AuxBound
