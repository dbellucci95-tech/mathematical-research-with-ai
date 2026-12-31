import Attempts
import IsingPositive
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Density calculus for a finite independent exponential race.
The integral certificate uses the primitive evaluated at the endpoints.
The analytic expressions are extended to real inputs. Only nonnegative
times are assigned probabilistic meaning. -/
noncomputable section
namespace SCVI.Clock
open Kinetic Kinetic.Uniform Kinetic.Layer.TV Ising Finset Filter Topology
open scoped Classical

/-- F is any primitive of the explicit integrand on the time line.
Equality of the endpoint differences follows from the mean value theorem. -/
def Accumulates (f : ℝ → ℝ) (t mass : ℝ) :=
  ∃ F : ℝ → ℝ, (∀ s, HasDerivAt F (f s) s) ∧ F t - F 0 = mass

theorem Accumulates.unique {f : ℝ → ℝ} {t a b : ℝ}
    (ha : Accumulates f t a) (hb : Accumulates f t b) : a = b := by
  obtain ⟨F,u,rfl⟩ := ha
  obtain ⟨G,v,rfl⟩ := hb
  have H (s : ℝ) : HasDerivAt (fun x => F x - G x) 0 s := by
    simpa using (u s).sub (v s)
  have E := is_const_of_deriv_eq_zero (fun s => (H s).differentiableAt) (fun s => (H s).deriv) t 0
  linarith

def tail (u t : ℝ) := Real.exp (-(u*t))
def density (u t : ℝ) := u * tail u t

theorem tail_deriv (u t : ℝ) : HasDerivAt (tail u) (-density u t) t := by
  have a := (((hasDerivAt_id' (𝕜:=ℝ) t).const_mul u).neg).exp
  simpa [tail,density,mul_comm] using a

theorem waiting (u t : ℝ) : Accumulates (density u) t (1-tail u t) := by
  refine ⟨fun s => -tail u s,fun s => ?_,?_⟩
  · simpa only [neg_neg] using (tail_deriv u s).neg
  · simp [tail,sub_eq_add_neg,add_comm]

theorem tail_zero (u : ℝ) (pos : 0 < u) : Tendsto (tail u) atTop (𝓝 0) := by
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop pos))

theorem restart (u t s : ℝ) : tail u (t+s) / tail u t = tail u s := by
  unfold tail
  rw [← Real.exp_sub]
  congr 1
  ring

variable {n : ℕ} [NeZero n]

def totalRate (w : Fin n → ℝ) := ∑ i, w i
def mark (w : Fin n → ℝ) (i : Fin n) := w i / totalRate w
def joint (w : Fin n → ℝ) (i : Fin n) (s : ℝ) :=
  density (w i) s * ∏ j ∈ univ.erase i, tail (w j) s

theorem total_pos {w : Fin n → ℝ} (h : ∀ i, 0 < w i) : 0 < totalRate w :=
  sum_pos (fun i _ => h i) univ_nonempty

omit [NeZero n] in
theorem superpose (w : Fin n → ℝ) (s : ℝ) :
    (∏ i, tail (w i) s) = tail (totalRate w) s := by
  simp only [tail,← Real.exp_sum,sum_neg_distrib,← sum_mul,totalRate]

theorem mark_law (w : Fin n → ℝ) (h : ∀ i, 0 < w i) :
    (∀ i, 0 < mark w i) ∧ (∑ i, mark w i) = 1 := by
  refine ⟨fun i => div_pos (h i) (total_pos h),?_⟩
  simp only [mark,← sum_div]
  exact div_self (total_pos h).ne'

/-- The factorisation of the joint density of first jump time and site. -/
theorem first_mark (w : Fin n → ℝ) (h : ∀ i, 0 < w i) (i : Fin n) (s : ℝ) :
    joint w i s = mark w i * density (totalRate w) s := by
  have e := (mul_prod_erase univ (fun j => tail (w j) s) (mem_univ i)).trans (superpose w s)
  unfold joint density mark
  rw [mul_assoc,e]
  field_simp [(total_pos h).ne']
  ring

theorem mark_mass (w : Fin n → ℝ) (h : ∀ i, 0 < w i) (i : Fin n) (t : ℝ) :
    Accumulates (joint w i) t (mark w i * (1-tail (totalRate w) t)) := by
  obtain ⟨F,d,e⟩ := waiting (totalRate w) t
  refine ⟨fun s => mark w i * F s,fun s => ?_,?_⟩
  · rw [first_mark w h]
    exact (d s).const_mul _
  · rw [← mul_sub,e]

def events (u t : ℝ) (j : ℕ) := tail u t * coeff (u*t) j

theorem events_law (u t : ℝ) (p : 0 ≤ u) (h : 0 ≤ t) :
    (∀ j, 0 ≤ events u t j) ∧ HasSum (events u t) 1 := by
  refine ⟨fun j => mul_nonneg (Real.exp_pos _).le (coeff_nonneg (mul_nonneg p h) j),?_⟩
  have E := (coeff_sum (u*t)).mul_left (tail u t)
  rw [tail,← Real.exp_add,neg_add_cancel,Real.exp_zero] at E
  exact E

theorem none (u t : ℝ) : events u t 0 = tail u t := by simp [events,coeff]

/-- First-arrival renewal. The waiting-time density is integrated against
the residual count law. -/
theorem renewal (u t : ℝ) (j : ℕ) :
    Accumulates (fun s => density u s * events u (t-s) j) t (events u t (j+1)) := by
  let F (s : ℝ) := -(tail u t * ((u * (t-s))^(j+1)/(Nat.factorial (j+1):ℝ)))
  refine ⟨F,fun s => ?_,?_⟩
  · have H := ((((((hasDerivAt_id' (𝕜:=ℝ) s).const_sub t).const_mul u).pow (j+1)).div_const
        (Nat.factorial (j+1):ℝ)).const_mul (tail u t)).neg
    convert H using 1
    have e : tail u s * tail u (t-s) = tail u t := by
      unfold tail
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [density,events,coeff,Nat.add_sub_cancel,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [← e]
    field_simp
    ring
  · simp [F,events,coeff]
end SCVI.Clock
