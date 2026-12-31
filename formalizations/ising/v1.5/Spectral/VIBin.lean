import VIUpper
noncomputable section
namespace AuxBound
open Finset SCV.Stat.Calibration
set_option maxHeartbeats 1500000

theorem min_exists {D W Y : Type} [Fintype W] [Fintype D] [Fintype Y]
    (A : W → D → Y → ℝ) (u : D → ℝ) (hu : (∑ i, u i^2) = 1) :
    ∃ v : D → ℝ, (∑ i, v i^2) = 1 ∧ ∀ x : D → ℝ, (∑ i, x i^2) = 1 →
      output A v ≤ output A x := by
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
  obtain ⟨v,hv,m⟩ := K.exists_isMinOn ⟨u,hu⟩ L.continuousOn
  exact ⟨v,hv,fun _ e => m e⟩

theorem bin (A : Fin 79 → Fin 64 → (Fin 7 × Fin 7) → ℝ)
    (f : Fin 64 → Fin 64 → ℤ) (z : Fin 64 → ℤ)
    (h : ∀ i j, |(∑ w, ∑ y, A w i y * A w j y) -
      ((∑ k, ((f i k : ℝ)/10^26) * ((f j k : ℝ)/10^26)) +
        if i=j then (79*(20395/10000000:ℝ)^2 + 1/10^11) else 0)| ≤ 2/10^14)
    (small : (∑ k, (∑ i, f i k * z i)^2) < 7*10^44 * (∑ i, (z i)^2)) :
    ∃ v : Fin 64 → ℝ, (∑ i, v i^2) = 1 ∧
      (∀ x : Fin 64 → ℝ, (∑ i, x i^2) = 1 → output A v ≤ output A x) ∧
      |1000000 * output A v - 2040| < 1/2 ∧
      Real.sqrt 79 * output A v < 181295/10000000 := by
  obtain ⟨u,hu,U⟩ := upper A f z h small
  obtain ⟨v,hv,M⟩ := min_exists A u hu
  have lo : 203950001/100000000000 ≤ output A v :=
    lower A (fun i k => (f i k:ℝ)/10^26) _ _ _ h (by norm_num) _ hv
  have hi := (M u hu).trans_lt U
  refine ⟨v,hv,M,abs_lt.mpr ⟨?_,?_⟩,?_⟩
  · linarith only [lo]
  · linarith only [hi]
  · have l : Real.sqrt 79 < 88882/10000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    exact (mul_lt_mul' l.le hi (by linarith only [lo]) (by norm_num)).trans_le (by norm_num)

end AuxBound
