import IsingStructured

/-! A one-tag expected-risk obstruction and an exponential direct-sampling
lower bound. Unrestricted estimators and any independent finite random seed
are allowed. -/
noncomputable section
namespace SCVI.Risk
open Ising SCV.Structured Finset
open scoped Classical

variable {S : Type} [Fintype S]

/-- Joint finite law of data and estimator randomization. -/
theorem expected_one_tag (m : S → ℝ) (nn : ∀ s, 0 ≤ m s) (norm : ∑ s, m s = 1)
    (est : S → X 6 → ℝ) :
    3/10 ≤ max (∑ s, m s * tv truth (est s)) (∑ s, m s * tv mirrorLaw (est s)) := by
  have triangle (s : S) : tv truth mirrorLaw ≤ tv truth (est s) + tv mirrorLaw (est s) := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun x _ =>
      abs_sub_le (truth x) (est s x) (mirrorLaw x))
    simp_rw [abs_sub_comm (est s _) (mirrorLaw _)] at h
    rw [Finset.sum_add_distrib] at h
    unfold tv
    linarith
  have bound := sum_le_sum (s:=univ) (fun s _ => mul_le_mul_of_nonneg_left (triangle s) (nn s))
  simp only [← sum_mul,norm,one_mul,mul_add,sum_add_distrib,structured_law.2.2.1] at bound
  generalize (∑ s, m s * tv truth (est s)) = a at *
  generalize (∑ s, m s * tv mirrorLaw (est s)) = b at *
  linarith [le_max_left a b,le_max_right a b]

variable {D : Type} [Fintype D] [Nonempty D] {k : ℕ}

def secret (b : D → Bool) (x : D × Bool) : ℝ :=
  if b x.1 = x.2 then 1 / (Fintype.card D : ℝ) else 0

theorem secret_law (b : D → Bool) :
    (∀ x, 0 ≤ secret b x) ∧ (∑ x, secret b x) = 1 := by
  constructor
  · intro x
    unfold secret
    split <;> positivity
  · rw [Fintype.sum_prod_type]
    have row (i : D) : (∑ v, secret b (i,v)) = 1/(Fintype.card D:ℝ) := by
      cases h : b i <;> simp [Fintype.sum_bool,secret,h]
    simp only [row,sum_const,card_univ,nsmul_eq_mul]
    field_simp

def data (b : D → Bool) (t : Fin k → D) (j : Fin k) := (t j,b (t j))

/-- Uniform iid sampling of pair indices realizes the law of k observed states. -/
theorem draw_law (b : D → Bool) (x : D × Bool) :
    (∑ i : D, if (i,b i) = x then (1:ℝ)/Fintype.card D else 0) = secret b x := by
  obtain ⟨i,y⟩ := x
  rw [sum_eq_single i]
  · simp [secret]
  · intro j _ e
    simp [e]
  · simp

def bitSwap (i : D) (b : D → Bool) : D → Bool :=
  fun j => if j = i then !(b i) else b j

def flipAt (i : D) : (D → Bool) ≃ (D → Bool) where
  toFun := bitSwap i
  invFun := bitSwap i
  left_inv b := by funext j; by_cases e : j = i <;> simp [bitSwap,e]
  right_inv b := by funext j; by_cases e : j = i <;> simp [bitSwap,e]

abbrev Estimator (D : Type) (k : ℕ) := (Fin k → D × Bool) → D × Bool → ℝ

def err (g : Estimator D k) (t : Fin k → D) (b : D → Bool) (i : D) :=
  ∑ v, |secret b (i,v) - g (data b t) (i,v)|

theorem unseen (g : Estimator D k) (t : Fin k → D) (i : D) (h : i ∉ univ.image t) :
    (Fintype.card (D → Bool) : ℝ) * (1/Fintype.card D : ℝ) ≤
      ∑ b, err g t b i := by
  have same (b : D → Bool) : data (flipAt i b) t = data b t := by
    funext j
    have e : t j ≠ i := fun E => h (mem_image.mpr ⟨j,mem_univ _,E⟩)
    simp [data,flipAt,bitSwap,e]
  have dis (b : D → Bool) (v : Bool) :
      |secret b (i,v) - secret (flipAt i b) (i,v)| = (1/Fintype.card D:ℝ) := by
    have pos : 0 ≤ 1/(Fintype.card D:ℝ) := by positivity
    cases e : b i <;> cases v <;> simp [secret,flipAt,bitSwap,e,abs_of_nonneg pos]
  have pair (b : D → Bool) :
      2 * (1/Fintype.card D:ℝ) ≤ err g t b i + err g t (flipAt i b) i := by
    simp only [err,same,← sum_add_distrib]
    have h' (v : Bool) := abs_sub_le (secret b (i,v)) (g (data b t) (i,v))
        (secret (flipAt i b) (i,v))
    simp_rw [dis, abs_sub_comm (g (data b t) _) (secret (flipAt i b) _)] at h'
    simpa [Fintype.sum_bool,two_mul] using sum_le_sum (s:=univ) (fun v _ => h' v)
  have f := (flipAt i).sum_comp (fun b => err g t b i)
  have agg := sum_le_sum (s:=univ) (fun b _ => pair b)
  rw [sum_add_distrib,f,sum_const,card_univ,nsmul_eq_mul] at agg
  linarith

def loss (g : Estimator D k) (t : Fin k → D) (b : D → Bool) :=
  (∑ z, |secret b z - g (data b t) z|)/2

def floorRisk (D : Type) [Fintype D] (k : ℕ) : ℝ :=
  ((Fintype.card D : ℝ)-k)/(2*(Fintype.card D : ℝ))

theorem bayes (g : Estimator D k) (t : Fin k → D) :
    (Fintype.card (D → Bool) : ℝ) * floorRisk D k ≤ ∑ b, loss g t b := by
  let U := univ \ univ.image t
  have count : (Fintype.card D : ℝ) - k ≤ U.card := by
    have a : (univ.image t).card ≤ k := by simpa using card_image_le (s:=univ) (f:=t)
    have h : Fintype.card D ≤ U.card + k := by
      have u : U.card = Fintype.card D - (univ.image t).card :=
        by rw [show U = univ \ univ.image t from rfl,card_sdiff (subset_univ _),card_univ]
      omega
    rw [sub_le_iff_le_add]
    exact_mod_cast h
  have sumU := sum_le_sum (s:=U) fun i hi => unseen g t i (mem_sdiff.mp hi).2
  have total : ∑ i ∈ U, ∑ b, err g t b i ≤ ∑ i, ∑ b, err g t b i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
      sum_nonneg fun b _ => sum_nonneg fun v _ => abs_nonneg _)
  have h := sumU.trans total
  rw [sum_const,nsmul_eq_mul,Finset.sum_comm] at h
  simp only [loss,Fintype.sum_prod_type,← Finset.sum_div]
  change _ ≤ (∑ b, ∑ i, err g t b i) / 2
  refine le_trans ?_ (div_le_div_of_nonneg_right h (by norm_num))
  calc
    _ = ((Fintype.card D:ℝ)-k) * ((Fintype.card (D → Bool):ℝ) * (1/Fintype.card D:ℝ))/2 := by
      unfold floorRisk
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right count (by positivity)) (by norm_num)

def risk (g : S → Estimator D k) (m : S → ℝ) (b : D → Bool) :=
  (∑ t, ∑ s, m s * loss (g s) t b) / Fintype.card (Fin k → D)

theorem direct_sampling (g : S → Estimator D k) (m : S → ℝ)
    (nn : ∀ s, 0 ≤ m s) (norm : ∑ s, m s = 1) :
    ∃ b, floorRisk D k ≤ risk g m b := by
  have ht (t : Fin k → D) :
      (Fintype.card (D → Bool) : ℝ) * floorRisk D k ≤
      ∑ b, ∑ s, m s * loss (g s) t b := by
    have h := sum_le_sum (s:=univ) fun s _ => mul_le_mul_of_nonneg_left (bayes (g s) t) (nn s)
    rw [Finset.sum_comm]
    simp only [← sum_mul,norm,one_mul,mul_sum] at h
    exact h
  have avg := sum_le_sum (s:=univ) fun t _ => ht t
  rw [sum_const,card_univ,nsmul_eq_mul,Finset.sum_comm] at avg
  by_contra! h
  have u := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty fun b _ =>
    (div_lt_iff₀ (by positivity : 0 < (Fintype.card (Fin k → D) : ℝ))).mp (h b)
  rw [sum_const,card_univ,nsmul_eq_mul] at u
  linarith

/-- N = n+1 spins can be indexed by their first n bits and a final bit.
Even observing full states does not reduce worst-case expected total
variation below 1/4 with at most 2^(N-2) direct samples. -/
theorem exponential {n : ℕ} (g : S → Estimator (X n) k) (m : S → ℝ)
    (nn : ∀ s, 0 ≤ m s) (norm : ∑ s, m s = 1) (budget : 2 * k ≤ 2 ^ n) :
    ∃ b, 1/4 ≤ risk g m b := by
  obtain ⟨b,h⟩ := direct_sampling g m nn norm
  refine ⟨b, le_trans ?_ h⟩
  have c : Fintype.card (X n) = 2 ^ n := by simp [X,Fintype.card_fun]
  unfold floorRisk
  rw [le_div_iff₀ (by positivity)]
  have u : (2:ℝ) * k ≤ (Fintype.card (X n):ℝ) := by rw [c]; exact_mod_cast budget
  linarith

def spinEquiv (n : ℕ) : (X n × Bool) ≃ X (n+1) :=
  (Equiv.prodComm _ _).trans (Fin.consEquiv (n:=n) fun _ => Bool)

end SCVI.Risk
