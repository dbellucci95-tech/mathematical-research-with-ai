import IsingVIAuxRace
/-! An exact attempt mechanism with accepted self-resets and optional thinning. -/
noncomputable section
namespace SCVI.Clock
open Kinetic Kinetic.Uniform Kinetic.Layer Kinetic.Layer.TV Ising Finset
open scoped Classical
variable {n : ℕ} [NeZero n]

def dominates (r : Rates) (n : ℕ) [NeZero n] (c : ℝ) :=
  0 < c ∧ ∀ (x : X n) (i : Fin n), localRate r x i ≤ c

theorem bounded (r : Rates) : ∃ c, dominates r n c := by
  obtain ⟨p,_,h⟩ := Finset.exists_max_image (univ : Finset (X n × Fin n))
    (fun z => localRate r z.1 z.2) univ_nonempty
  exact ⟨_,local_pos r p.1 p.2,fun x i => h (x,i) (mem_univ _)⟩

theorem heat_bound (b k : ℝ) (nk : k ≠ 0) : dominates (Kinetics.heat b k nk) n 1 := by
  refine ⟨one_pos,fun x i => ?_⟩
  simp only [localRate,Kinetics.heat]
  split <;> exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.exp_pos _).le)

def proposed (r : Rates) (c : ℝ) (i : Fin n) (x y : X n) :=
  if y = x then 1-localRate r x i/c else if y = toggle i x then localRate r x i/c else 0

theorem heat_attempt (r : Rates) (i : Fin n) : proposed r 1 i = attempt r i := by
  funext x y
  simp [proposed,attempt]

theorem heat_reset (b k : ℝ) (nk : k ≠ 0) (i : Fin n) (x : X n) :
    let r := Kinetics.heat b k nk
    (if x i then proposed r 1 i x x else proposed r 1 i x (toggle i x)) =
      (1+Real.exp (-2*(b+k*t (x (i-1),x (i+1)))))⁻¹ := by
  simpa only [heat_attempt] using heat_resets b k nk i x

theorem proposed_law (r : Rates) (c : ℝ) (d : dominates r n c) (i : Fin n) (x : X n) :
    (∀ y, 0 ≤ proposed r c i x y) ∧ (∑ y, proposed r c i x y) = 1 := by
  have p := div_pos (local_pos r x i) d.1
  have u := sub_nonneg.mpr ((div_le_one d.1).mpr (d.2 x i))
  refine ⟨fun y => ?_,?_⟩
  · unfold proposed
    split_ifs <;> first | exact le_rfl | exact u | exact p.le
  · have E (y : X n) : proposed r c i x y =
        (if y = x then 1-localRate r x i/c else 0) +
        (if y = toggle i x then localRate r x i/c else 0) := by
      by_cases h : y = x
      · subst y
        simp [proposed,Ne.symm (togSelfNe i x)]
      · simp [proposed,h]
    simp [E,sum_add_distrib]

/-- At scale c each attempt samples the site independently with weight w/sum w. -/
def oneStep (r : Rates) (w : Fin n → ℝ) (c : ℝ) : MatR n :=
  Matrix.of fun x y => ∑ i, mark w i * proposed r c i x y

theorem step_law (r : Rates) (w : Fin n → ℝ) (h : ∀ i, 0 < w i) (c : ℝ) (d : dominates r n c) :
    Markov (oneStep r w c) := by
  obtain ⟨p,b⟩ := mark_law w h
  constructor
  · intro x y
    simp only [oneStep,Matrix.of_apply]
    exact sum_nonneg fun i _ => mul_nonneg (p i).le ((proposed_law r c d i x).1 y)
  intro x
  simp only [oneStep,Matrix.of_apply]
  rw [sum_comm]
  simp only [← mul_sum,(fun i => (proposed_law r c d i x).2),mul_one,b]

theorem scaled_attempt (r : Rates) (c : ℝ) (hc : 0 < c) (i : Fin n) (x y : X n) :
    c * (proposed r c i x y - (if x=y then 1 else 0)) =
      attempt r i x y - (if x=y then 1 else 0) := by
  by_cases e : x=y
  · subst y
    simp [proposed,attempt]
    field_simp
  simp only [proposed,attempt,if_neg e,if_neg (Ne.symm e),sub_zero]
  split <;> field_simp

theorem generates (r : Rates) (w : Fin n → ℝ) (h : ∀ i, 0 < w i) (c : ℝ) (hc : 0 < c) :
    (c * totalRate w) • (oneStep r w c - 1) = Matrix.of (Q r w) := by
  apply Matrix.ext
  intro x y
  rw [Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply,smul_eq_mul,Matrix.of_apply,
    ← attempt_generator]
  let J : ℝ := if x=y then 1 else 0
  have wsum : ∑ i, mark w i * J = J := by rw [← sum_mul,(mark_law w h).2,one_mul]
  change c * totalRate w * ((∑ i, mark w i * proposed r c i x y) - J) = _
  rw [← wsum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub]
  have E := scaled_attempt r c hc i x y
  change _ = w i * (attempt r i x y - J)
  rw [← E]
  unfold mark
  field_simp [(total_pos h).ne']
  ring

/-- Uniformization with the actual total clock rate for arbitrary durations. -/
theorem scheduled (r : Rates) (w : Fin n → ℝ) (h : ∀ i, 0 < w i) (c : ℝ) (hc : 0 < c)
    (t : ℝ) (x y : X n) :
    HasSum (fun j => events (c*totalRate w) t j * (oneStep r w c ^ j) x y)
      (sample r w t x y) := by
  let u := c * totalRate w * t
  let P := oneStep r w c
  let A := Matrix.of (Q r w)
  have D : u • P = t • A + u • (1 : MatR n) := by
    have H := generates r w h c hc
    change (c * totalRate w) • (P - 1) = A at H
    rw [← H,smul_smul,smul_sub]
    unfold u
    rw [mul_comm t,sub_add_cancel]
  have E := (exp_entry (u • P) x y).mul_left (Real.exp (-u))
  have C : Commute (t • A) (u • (1 : MatR n)) := (Commute.one_right _).smul_right _
  have K : NormedSpace.exp ℝ (u • P) x y =
      NormedSpace.exp ℝ (t • A) x y * Real.exp u := by
    rw [D, Matrix.exp_add_of_commute ℝ _ _ C]
    rw [show (1 : MatR n) = Matrix.diagonal (fun _ => 1) from Matrix.diagonal_one.symm,
      diag_exp,Matrix.mul_diagonal,mul_one]
  rw [K,mul_left_comm,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] at E
  have eq (j : ℕ) : Real.exp (-u) * ((j.factorial:ℝ)⁻¹ * ((u • P)^j) x y) =
      events (c*totalRate w) t j * (P ^ j) x y := by
    simp only [smul_pow,Matrix.smul_apply,smul_eq_mul,events,tail,u,coeff,div_eq_mul_inv]
    ring
  simp only [eq] at E
  exact E
end SCVI.Clock
