import IsingRobust
import LayerTVFinal
import Clock
noncomputable section
namespace Kinetic.Layer.TV
open Ising
open scoped Classical
variable {n : ℕ} [NeZero n]

theorem genQ (r : Rates) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Gen (Matrix.of (Q r w)) := by
  refine ⟨?_,q_row_zero r w⟩
  intro x y ne
  simp only [Matrix.of_apply,Q, if_neg ne]
  refine Finset.sum_nonneg fun i _ => ?_
  split
  · exact mul_nonneg (hw i) (local_pos r x i).le
  · exact le_rfl

def boundTag (r : Rates) (n : ℕ) [NeZero n] :=
  ∑ x : X n, ∑ y, |Dsite r 0 x y|

/-- All finite-path readouts, as the clock contrast vanishes. -/
theorem contrast_bound {Y : Type} [Fintype Y] (r : Rates) (ε τ : ℝ)
    (he : -1 < ε) (ht : 0 ≤ τ) (w : List Bool) (x : X n) (f : (Fin w.length → X n) → Y) :
    (∑ y, |SCV.Path.readout f (SCV.Path.mass (fun a => sample r (freq n ε a) τ) w x) y -
        SCV.Path.readout f (SCV.Path.mass (fun _ => sample r (fun _ => 1) τ) w x) y|) ≤
      w.length * (τ * (|ε| * boundTag r n)) := by
  have pos (a : Bool) (i : Fin n) : 0 ≤ freq n ε a i := by
    unfold freq clock
    cases a <;> simp only [Bool.false_eq_true, if_false, if_true] <;> (try split_ifs) <;> linarith
  have st (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (i : X n) :
      (∀ j, 0 ≤ sample r w τ i j) ∧ (∑ j, sample r w τ i j) = 1 :=
    ⟨(sample_stochastic r w hw τ ht).1 i,(sample_stochastic r w hw τ ht).2 i⟩
  refine SCV.Path.history (fun a => st _ (pos a)) (fun _ => st _ (fun _ => le_of_lt one_pos)) _ _ ?_ _ _ _
  intro a i
  apply generator_stability (genQ r _ (pos a)) (genQ r _ (fun _ => le_of_lt one_pos)) _ _ ht
  intro z
  cases a
  · simp [freq]
    unfold boundTag
    positivity
  · simp only [Matrix.of_apply,freq, if_true,clock_delta,add_sub_cancel_left,abs_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=fun i => ∑ j, |Dsite r 0 i j|)
      (fun i _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _)) (abs_nonneg _)

def attempt (r : Rates) (i : Fin n) (x y : X n) :=
  if y = x then 1-localRate r x i else if y = toggle i x then localRate r x i else 0

theorem attempt_generator (r : Rates) (w : Fin n → ℝ) (x y : X n) :
    (∑ i, w i * (attempt r i x y - (if x=y then 1 else 0))) = Q r w x y := by
  by_cases e : x=y
  · subst y
    simp [Q,attempt,← Finset.sum_neg_distrib]
  simp [Q,attempt,e,Ne.symm e,changes_iff,mul_ite]

theorem reset_complement (u : ℝ) :
    1 - (1+Real.exp (2*u))⁻¹ = (1+Real.exp (-2*u))⁻¹ := by
  rw [Kinetics.heat_ratio]
  have h := Real.exp_pos (2*u)
  field_simp

theorem heat_resets (b k : ℝ) (nk : k ≠ 0) (i : Fin n) (x : X n) :
    let r := Kinetics.heat b k nk
    (if x i then attempt r i x x else attempt r i x (toggle i x)) =
      (1+Real.exp (-2*(b+k*t (x (i-1),x (i+1)))))⁻¹ := by
  dsimp only
  cases h : x i <;> simp [attempt,localRate,Kinetics.heat,togSelfNe i x,h,reset_complement]
end Kinetic.Layer.TV
