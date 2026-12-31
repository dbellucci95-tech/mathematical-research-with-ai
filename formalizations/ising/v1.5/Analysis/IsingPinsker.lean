import IsingMGF
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
noncomputable section
namespace SCV.Stat
open Finset
open scoped Classical
variable {X : Type} [Fintype X]

theorem bernoulli_mgf (p t : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (ht : 0 ≤ t) :
    (1-p + p * Real.exp t) * Real.exp (-(p*t+t^2/8)) ≤ 1 := by
  let F (u : ℝ) := (1-p+p*Real.exp u) * Real.exp (-(p*u+u^2/8))
  let D (u : ℝ) := (p*Real.exp u - (p + u/4)*(1-p+p*Real.exp u)) * Real.exp (-(p*u+u^2/8))
  have hd (u : ℝ) : HasDerivAt F (D u) u := by
    have d := hasDerivAt_id' (𝕜:=ℝ) u
    have a := ((Real.hasDerivAt_exp u).const_mul p).const_add (1-p)
    have b := (((d.const_mul p).add ((d.pow 2).div_const 8)).neg).exp
    convert a.mul b using 1
    dsimp [D]
    ring
  have hf : Differentiable ℝ F := fun u => (hd u).differentiableAt
  have ha : AntitoneOn F (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hf.continuous.continuousOn hf.differentiableOn
    intro u hu
    rw [(hd u).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (tilted_bound p u hp hq (interior_subset hu))) (Real.exp_pos _).le
  have z : F t ≤ F 0 := ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simpa [F] using z

theorem between (q : Law X) (A : Set X) : 0 ≤ prob q A ∧ prob q A ≤ 1 := by
  constructor
  · exact sum_nonneg fun x _ => by split; exact (q.pos _).le; exact le_rfl
  · rw [← q.norm]
    exact sum_le_sum fun x _ => by split; exact le_rfl; exact (q.pos _).le

theorem tilt_sum (q : Law X) (A : Set X) (c t : ℝ) :
    (∑ x, q.p x * Real.exp ((if x ∈ A then t else 0) - c)) =
      (1 - prob q A + prob q A * Real.exp t) * Real.exp (-c) := by
  have eq (x : X) : q.p x * Real.exp ((if x ∈ A then t else 0) - c) =
      (q.p x - (if x ∈ A then q.p x else 0) + (if x ∈ A then q.p x else 0)*Real.exp t)
       * Real.exp (-c) := by
    by_cases h : x ∈ A <;> simp [h,sub_eq_add_neg,Real.exp_add,mul_assoc]
  simp_rw [eq]
  rw [← sum_mul,sum_add_distrib,sum_sub_distrib,q.norm,← sum_mul]
  rfl

theorem event_pinsker (p q : Law X) (A : Set X) (h : prob q A ≤ prob p A) :
    2*(prob p A-prob q A)^2 ≤ kl p q := by
  let t := 4*(prob p A-prob q A)
  let c := prob q A*t+t^2/8
  have d := dual p q (fun x => (if x ∈ A then t else 0) - c)
  have f : (∑ x, p.p x * ((if x ∈ A then t else 0) - c)) = prob p A*t - c := by
    simp only [mul_sub,sum_sub_distrib,prob,sum_mul,ite_mul,mul_ite,
      zero_mul,mul_zero]
    rw [← sum_mul,p.norm,one_mul]
  rw [tilt_sum,f] at d
  have a := bernoulli_mgf _ t (between q A).1 (between q A).2 (by unfold t; linarith)
  change (1-prob q A+prob q A*Real.exp t)*Real.exp (-c) ≤ 1 at a
  apply le_trans _ d
  have g : prob p A*t - c = 2*(prob p A-prob q A)^2 := by unfold c t; ring
  linarith

theorem test_threshold (p q : Law X) (A : Set X) (miss : 1 - prob p A ≤ 1/20)
    (false_alarm : prob q A ≤ 1/20) : 1.62 ≤ kl p q := by
  apply le_trans _ (event_pinsker p q A (by linarith))
  nlinarith [show 9/10 ≤ prob p A - prob q A by linarith]
end SCV.Stat
