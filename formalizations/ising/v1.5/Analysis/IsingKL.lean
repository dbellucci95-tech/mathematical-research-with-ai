import Model
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! KL chain rule for finite adaptive designs on the common positive support. -/
noncomputable section
namespace SCV.Stat
open Finset
open scoped Classical
variable {X Y : Type} [Fintype X] [Fintype Y]

structure Law (X : Type) [Fintype X] where
  p : X → ℝ
  pos : ∀ i, 0 < p i
  norm : ∑ i, p i = 1

def kl (p q : Law X) := ∑ x, p.p x * Real.log (p.p x / q.p x)
def prob (p : Law X) (A : Set X) := ∑ x, if x ∈ A then p.p x else 0

def extend (p : Law X) (k : X → Law Y) : Law (X × Y) where
  p := fun z => p.p z.1 * (k z.1).p z.2
  pos := fun z => mul_pos (p.pos _) ((k _).pos _)
  norm := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,Law.norm,mul_one]

theorem chain (p q : Law X) (k h : X → Law Y) :
    kl (extend p k) (extend q h) = kl p q + ∑ x, p.p x * kl (k x) (h x) := by
  unfold kl
  rw [Fintype.sum_prod_type,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [extend,← div_mul_div_comm]
  have e (y : Y) : Real.log (p.p x / q.p x * ((k x).p y / (h x).p y)) =
      Real.log (p.p x / q.p x) + Real.log ((k x).p y / (h x).p y) :=
    Real.log_mul (div_pos (p.pos _) (q.pos _)).ne' (div_pos ((k x).pos _) ((h x).pos _)).ne'
  simp_rw [e,mul_add]
  rw [sum_add_distrib,← sum_mul,← mul_sum,Law.norm,mul_one]
  simp only [mul_assoc,← mul_sum]

theorem step_bound (p q : Law X) (k h : X → Law Y) (d : ℝ)
    (bound : ∀ x, kl (k x) (h x) ≤ d) :
    kl (extend p k) (extend q h) ≤ kl p q + d := by
  rw [chain]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ x, p.p x * d := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (bound x) (p.pos x).le)
    _ = d := by rw [← sum_mul,p.norm,one_mul]

theorem independent (p q : Law X) (a b : Law Y) :
    kl (extend p (fun _ => a)) (extend q (fun _ => b)) = kl p q + kl a b := by
  rw [chain,← sum_mul,p.norm,one_mul]

theorem randomized (q : Law X) (k h : X → Law Y) :
    kl (extend q k) (extend q h) = ∑ x, q.p x * kl (k x) (h x) := by
  have t : kl q q = 0 := by simp [kl,fun x => (q.pos x).ne']
  rw [chain,t,zero_add]

theorem dual (p q : Law X) (f : X → ℝ) :
    (∑ x, p.p x * f x) + 1 - (∑ x, q.p x * Real.exp (f x)) ≤ kl p q := by
  have w (x : X) : p.p x * f x + p.p x - q.p x * Real.exp (f x) ≤
      p.p x * Real.log (p.p x / q.p x) := by
    have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f x - Real.log (p.p x / q.p x))) (p.pos x).le
    rw [Real.exp_sub,Real.exp_log (div_pos (p.pos _) (q.pos _)),div_div_eq_mul_div,
      ← mul_div_assoc,mul_div_cancel_left₀ _ (p.pos x).ne'] at e
    linarith
  have s := sum_le_sum (s:=univ) (fun x _ => w x)
  rw [sum_sub_distrib,sum_add_distrib,p.norm] at s
  exact s

theorem hard_pair (v : X → ℝ) (N m : ℝ) (hn : 0 < N) (hm : 0 < m)
    (hc : (Fintype.card X : ℝ) = N) (hv : ∑ x, v x = 0) (h : ∀ x, |v x| ≤ m) :
    let a := (4/5:ℝ)/(N*m)
    (∀ x, 0 < 1/N + a*v x ∧ 0 < 1/N - a*v x) ∧
      (∑ x, (1/N + a*v x)) = 1 ∧ (∑ x, (1/N - a*v x)) = 1 := by
  intro a
  constructor
  · intro x
    have pa : 0 < a := by unfold a; positivity
    have b : a*m < 1/N := by
      unfold a
      rw [div_mul_eq_div_div,div_mul_cancel₀ _ hm.ne']
      exact div_lt_div_of_pos_right (by norm_num) hn
    obtain ⟨l,u⟩ := abs_le.mp (h x)
    constructor <;> nlinarith
  · rw [sum_add_distrib,sum_sub_distrib,← mul_sum,hv,sum_const,card_univ,nsmul_eq_mul,hc]
    simp [hn.ne']
end SCV.Stat
