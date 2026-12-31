import IsingKL
import Mathlib.Data.Real.Sqrt

/-! Finite calibration experiment for the Ising paper, v1.3, line 438.
The support of the experiment is finite. Within each word and preparation
we only need the pairwise law of different shots on each diagonal event.
Outcomes of zero marginal probability are allowed. -/
noncomputable section
namespace SCV.Stat.Calibration
open Finset
open scoped Classical
variable {X Y W D : Type} [Fintype X] [Fintype Y] [Fintype W] [Fintype D]
  {S : ℕ}

def mean (q : Law X) (f : X → ℝ) := ∑ x, q.p x * f x

theorem mean_sum (q : Law X) (f : X → Y → ℝ) :
    mean q (fun x => ∑ y, f x y) = ∑ y, mean q (fun x => f x y) := by
  simp only [mean,mul_sum]
  exact sum_comm

theorem mean_div (q : Law X) (f : X → ℝ) (r : ℝ) :
    mean q (fun x => f x / r) = mean q f / r := by
  simp only [mean,div_eq_mul_inv,← mul_assoc,← sum_mul]

def hit (a : X → Y) (y : Y) (x : X) : ℝ := if a x = y then 1 else 0

/-- Shots for one word and one preparation. The pair condition is weaker
than independent draws from p, and suffices for the second moment. -/
structure Shots (q : Law X) (a : Fin S → X → Y) (p : Y → ℝ) : Prop where
  marginal : ∀ i y, prob q {x | a i x = y} = p y
  pair : ∀ i j, i ≠ j → ∀ y, prob q {x | a i x = y ∧ a j x = y} = p y ^ 2

variable {q : Law X} {a : Fin S → X → Y} {p : Y → ℝ}

omit [Fintype Y] in
theorem Shots.one (h : Shots q a p) (i : Fin S) (y : Y) :
    mean q (hit (a i) y) = p y := by
  rw [← h.marginal i y]
  simp [mean,prob,hit]

omit [Fintype Y] in
/-- Full independence in the product-test formulation implies the
pair condition used here. -/
theorem Shots.of_independent
    (hm : ∀ i y, prob q {x | a i x = y} = p y)
    (hi : ∀ f : Fin S → Y → ℝ,
      mean q (fun x => ∏ i, f i (a i x)) = ∏ i, mean q (fun x => f i (a i x))) :
    Shots q a p := by
  refine ⟨hm,?_⟩
  intro i j hn y
  let f (k : Fin S) (z : Y) : ℝ :=
    (if i = k then (if z = y then 1 else 0) else 1) *
    (if j = k then (if z = y then 1 else 0) else 1)
  have L (x : X) : (∏ k, f k (a k x)) = hit (a i) y x * hit (a j) y x := by
    simp only [f,prod_mul_distrib,prod_ite_eq,mem_univ,if_true,hit]
  have R (k : Fin S) : mean q (fun x => f k (a k x)) =
      (if i = k then p y else 1) * (if j = k then p y else 1) := by
    by_cases u : i = k
    · subst k
      simp [mean,f,hn.symm,← hm i y,prob]
    by_cases v : j = k
    · subst k
      simp [mean,f,hn,← hm j y,prob]
    simp [mean,f,u,v,q.norm]
  have t := hi f
  simp_rw [L,R] at t
  rw [prod_mul_distrib] at t
  simp only [prod_ite_eq,mem_univ,if_true] at t
  rw [sq,← t]
  apply sum_congr rfl
  intro x _
  by_cases u : a i x = y <;> by_cases v : a j x = y <;> simp [hit,u,v]

theorem Shots.mass (h : Shots q a p) (hs : 0 < S) : ∑ y, p y = 1 := by
  let i : Fin S := ⟨0,hs⟩
  simp_rw [← h.one i]
  rw [← mean_sum q (fun x y => hit (a i) y x)]
  simp [mean,hit,q.norm]

omit [Fintype Y] in
theorem Shots.two (h : Shots q a p) (i j : Fin S) (y : Y) :
    mean q (fun x => hit (a i) y x * hit (a j) y x) =
    if i = j then p y else p y ^ 2 := by
  split
  · subst j
    rw [← h.one i y]
    apply congrArg (mean q)
    funext x
    unfold hit
    split <;> simp
  · rename_i e
    rw [← h.pair i j e y]
    apply sum_congr rfl
    intro x _
    by_cases u : a i x = y <;> by_cases v : a j x = y <;> simp [hit,u,v]

omit [Fintype Y] in
theorem Shots.centered (h : Shots q a p) (i j : Fin S) (y : Y) :
    mean q (fun x => (hit (a i) y x - p y) * (hit (a j) y x - p y)) =
    if i = j then p y - p y ^ 2 else 0 := by
  have e (x : X) :
      q.p x * ((hit (a i) y x - p y) * (hit (a j) y x - p y)) =
      q.p x * (hit (a i) y x * hit (a j) y x) -
      q.p x * hit (a i) y x * p y - q.p x * hit (a j) y x * p y + q.p x * p y ^ 2 := by ring
  unfold mean
  simp_rw [e]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,← sum_mul,q.norm]
  change mean q (fun x => hit (a i) y x * hit (a j) y x) -
    mean q (hit (a i) y) * p y - mean q (hit (a j) y) * p y + _ = _
  rw [h.two,h.one,h.one]
  split <;> ring

def frequency (a : Fin S → X → Y) (x : X) (y : Y) : ℝ := (∑ i, hit (a i) y x) / S

omit [Fintype Y] in
theorem Shots.variance (h : Shots q a p) (hs : 0 < S) (y : Y) :
    mean q (fun x => (frequency a x y - p y)^2) = (p y - p y ^ 2) / S := by
  have ps : (0:ℝ) < S := by exact_mod_cast hs
  have e (x : X) : (frequency a x y - p y)^2 =
      (∑ i, ∑ j, (hit (a i) y x - p y) * (hit (a j) y x - p y)) / (S:ℝ)^2 := by
    simp only [← mul_sum,← sum_mul,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,frequency]
    field_simp
    ring
  simp_rw [e]
  rw [mean_div,mean_sum]
  simp_rw [mean_sum,h.centered]
  simp only [sum_ite_eq,mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

theorem Shots.multinomial (h : Shots q a p) (hs : 0 < S) :
    mean q (fun x => ∑ y, (frequency a x y - p y)^2) = (1 - ∑ y, p y ^ 2) / S := by
  rw [mean_sum]
  simp_rw [h.variance hs]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_sub_distrib,h.mass hs]

/-- The row of the calibration matrix is indexed by (word, outcome),
the column by the preparation. Normalization by 1/√(#words) is applied
after squaring inside the norm formulas. -/
def frobSq (A : W → D → Y → ℝ) :=
  (∑ w, ∑ d, ∑ y, A w d y ^ 2) / Fintype.card W

def error (sample : W → D → Fin S → X → Y) (target : W → D → Y → ℝ)
    (x : X) (w : W) (d : D) (y : Y) :=
  frequency (sample w d) x y - target w d y

variable {sample : W → D → Fin S → X → Y} {target : W → D → Y → ℝ}

theorem frobenius_exact (hs : 0 < S)
    (h : ∀ w d, Shots q (sample w d) (target w d)) :
    mean q (fun x => frobSq (error sample target x)) =
    (∑ w, ∑ d, (1 - ∑ y, target w d y ^ 2) / S) / Fintype.card W := by
  unfold frobSq error
  rw [mean_div,mean_sum]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [mean_sum]
  exact sum_congr rfl (fun d _ => (h w d).multinomial hs)

theorem frobenius_bound [Nonempty W] (hs : 0 < S)
    (h : ∀ w d, Shots q (sample w d) (target w d)) :
    mean q (fun x => frobSq (error sample target x)) ≤ (Fintype.card D : ℝ) / S := by
  rw [frobenius_exact hs h]
  have hw : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ (∑ _w : W, ∑ _d : D, (1 : ℝ) / S) / Fintype.card W := by
      apply div_le_div_of_nonneg_right _ hw.le
      apply sum_le_sum
      intro w _
      apply sum_le_sum
      intro d _
      exact div_le_div_of_nonneg_right (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _))
        (Nat.cast_nonneg _)
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      rw [mul_div_cancel_left₀ _ hw.ne',← mul_div_assoc,mul_one]

/-- Euclidean norm of the normalized matrix applied to v. -/
def output (A : W → D → Y → ℝ) (v : D → ℝ) :=
  Real.sqrt ((∑ w, ∑ y, (∑ d, A w d y * v d)^2) / Fintype.card W)

/-- Euclidean operator norm of the normalized calibration matrix, via its
variational definition on the closed unit ball. -/
def op (A : W → D → Y → ℝ) :=
  sSup {r : ℝ | ∃ v : D → ℝ, (∑ d, v d ^ 2) ≤ 1 ∧ output A v = r}

theorem frob_nonneg (A : W → D → Y → ℝ) : 0 ≤ frobSq A :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem output_le (A : W → D → Y → ℝ) (v : D → ℝ) (hv : (∑ d, v d ^ 2) ≤ 1) :
    output A v ≤ Real.sqrt (frobSq A) := by
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro w _
  rw [sum_comm (f := fun d y => A w d y ^ 2)]
  apply sum_le_sum
  intro y _
  exact (sum_mul_sq_le_sq_mul_sq univ (fun d => A w d y) v).trans
    (mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _) hv)

theorem operator_le_frobenius (A : W → D → Y → ℝ) :
    op A ≤ Real.sqrt (frobSq A) := by
  apply csSup_le
  · exact ⟨output A (fun _ => 0),fun _ => 0,by simp,rfl⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact output_le A v hv

theorem output_le_operator (A : W → D → Y → ℝ) (v : D → ℝ) (hv : (∑ d, v d ^ 2) ≤ 1) :
    output A v ≤ op A := by
  apply le_csSup _ (show output A v ∈ {r : ℝ | ∃ u : D → ℝ,
    (∑ d, u d ^ 2) ≤ 1 ∧ output A u = r} from ⟨v,hv,rfl⟩)
  refine ⟨Real.sqrt (frobSq A),?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact output_le A u hu

theorem markov (q : Law X) (A : X → W → D → Y → ℝ) (η : ℝ) (hη : 0 < η) :
    prob q {x | η ≤ op (A x)} ≤ mean q (fun x => frobSq (A x)) / η ^ 2 := by
  apply (le_div_iff₀ (pow_pos hη 2)).mpr
  unfold prob mean
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  split
  · rename_i h
    change η ≤ op (A x) at h
    have t := h.trans (operator_le_frobenius _)
    have l := pow_le_pow_left₀ hη.le t 2
    rw [Real.sq_sqrt (frob_nonneg _)] at l
    exact mul_le_mul_of_nonneg_left l (q.pos _).le
  · rw [zero_mul]
    exact mul_nonneg (q.pos _).le (frob_nonneg _)

theorem operator_tail [Nonempty W] (hs : 0 < S)
    (h : ∀ w d, Shots q (sample w d) (target w d)) (η : ℝ) (hη : 0 < η) :
    prob q {x | η ≤ op (error sample target x)} ≤
      (Fintype.card D : ℝ) / (S * η ^ 2) := by
  apply (markov _ _ η hη).trans
  rw [div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right (frobenius_bound hs h) (sq_nonneg _)

theorem sufficient [Nonempty W] (hs : 0 < S)
    (h : ∀ w d, Shots q (sample w d) (target w d))
    (η ρ : ℝ) (hη : 0 < η) (hρ : 0 < ρ)
    (n : (Fintype.card D : ℝ) / (ρ * η ^ 2) ≤ S) :
    prob q {x | η ≤ op (error sample target x)} ≤ ρ := by
  have ps : (0:ℝ) < S := by exact_mod_cast hs
  apply (operator_tail hs h η hη).trans
  apply (div_le_iff₀ (mul_pos ps (pow_pos hη 2))).mpr
  rw [mul_left_comm]
  exact (div_le_iff₀ (mul_pos hρ (pow_pos hη 2))).mp n

/-- This is the least integer satisfying the displayed Markov sufficient
condition for the illustrative parameters, not a necessity result. -/
theorem numerical :
    10 ^ 9 < 64 / ((0.05:ℝ) * (0.002040 / 2)^2) ∧
    1230296039 < 64 / ((0.05:ℝ) * (0.002040 / 2)^2) ∧
    64 / ((0.05:ℝ) * (0.002040 / 2)^2) ≤ 1230296040 := by
  norm_num

theorem numerical_bound [Nonempty W] (card : Fintype.card D = 64)
    (h : ∀ w d, Shots q (sample w d) (target w d)) (n : 1230296040 ≤ S) :
    prob q {x | 0.002040 / 2 ≤ op (error sample target x)} ≤ 0.05 := by
  have hs : 0 < S := lt_of_lt_of_le (by norm_num) n
  apply sufficient hs h _ _ (by norm_num) (by norm_num)
  rw [card]
  have hn : (1230296040 : ℝ) ≤ S := by exact_mod_cast n
  exact numerical.2.2.trans hn

/- Direct estimation in a fixed local context, line 433. -/

omit [Fintype Y] in
theorem Shots.unbiased (h : Shots q a p) (hs : 0 < S) (y : Y) :
    mean q (fun x => frequency a x y) = p y := by
  have ps : (0:ℝ) < S := by exact_mod_cast hs
  unfold frequency
  rw [mean_div,mean_sum]
  simp only [h.one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ ps.ne'

omit [Fintype Y] in
theorem Shots.relative_se (h : Shots q a p) (hs : 0 < S) (y : Y) (hp : 0 < p y) :
    Real.sqrt (mean q (fun x => ((frequency a x y - p y) / p y)^2)) =
    Real.sqrt ((1 - p y) / (S * p y)) := by
  have ps : (0:ℝ) < S := by exact_mod_cast hs
  simp_rw [div_pow]
  rw [mean_div,h.variance hs]
  congr 1
  field_simp
  ring

/-- Flip from down to up with both neighbors down, at the revised parameter. -/
theorem rare_reset (κ : ℝ) (hk : Real.exp (4 * κ) = 1340) :
    (1 + Real.exp (-2 * (0 + κ * ((-1) + (-1)))))⁻¹ = 1 / 1341 := by
  rw [show -2 * (0 + κ * ((-1) + (-1))) = 4 * κ by ring,hk]
  norm_num

theorem rare_threshold (hs : 0 < S) :
    Real.sqrt ((1 - (1:ℝ)/1341) / (S * ((1:ℝ)/1341))) ≤ 0.01 ↔
    13400000 ≤ S := by
  have ps : (0:ℝ) < S := by exact_mod_cast hs
  rw [Real.sqrt_le_iff,and_iff_right (by norm_num),
    div_le_iff₀ (mul_pos ps (by norm_num))]
  have e : (13400000:ℝ) ≤ S ↔ 13400000 ≤ S := by exact_mod_cast Iff.rfl
  rw [← e]
  constructor <;> intro H <;> linarith

omit [Fintype Y] in
theorem Shots.rare_se (h : Shots q a p) (hs : 0 < S) (y : Y) (hp : p y = 1/1341) :
    Real.sqrt (mean q (fun x => ((frequency a x y - p y) / p y)^2)) ≤ 0.01 ↔
    13400000 ≤ S := by
  rw [h.relative_se hs y (by rw [hp]; norm_num),hp,rare_threshold hs]

theorem four_targets_two_menus : 4 * 2 * 200000 = (1600000 : ℕ) := by norm_num

end SCV.Stat.Calibration
