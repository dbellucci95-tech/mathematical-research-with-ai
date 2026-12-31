import IsingPinsker
/-! Concentration for the four-cell Ising calibration experiment. Finite
outcomes are taken on their actual positive support. No independence
between different cells is required. -/
noncomputable section
namespace SCV.Stat
open Finset
open scoped Classical
variable {X : Type} [Fintype X] {n : ℕ}

def bit (A : Set X) (x : X) : ℝ := if x ∈ A then 1 else 0

def countHits (A : Fin n → Set X) (x : X) : ℝ := ∑ i, bit (A i) x

/-- Independence in the product-expectation formulation, for arbitrary
test functions of the individual binary indicators. -/
def independentBits (q : Law X) (A : Fin n → Set X) :=
  ∀ f : Fin n → ℝ → ℝ,
    (∑ x, q.p x * ∏ i, f i (bit (A i) x)) =
    ∏ i, ∑ x, q.p x * f i (bit (A i) x)

omit [Fintype X] in
theorem bit_complement (A : Set X) (x : X) : bit Aᶜ x = 1 - bit A x := by
  by_cases h : x ∈ A <;> simp [bit,h]

theorem prob_complement (q : Law X) (A : Set X) : prob q Aᶜ = 1 - prob q A := by
  unfold prob
  rw [← q.norm,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ A <;> simp [h]

theorem complement_independent {q : Law X} {A : Fin n → Set X} (h : independentBits q A) :
    independentBits q (fun i => (A i)ᶜ) := by
  intro f
  simp_rw [bit_complement]
  exact h (fun i t => f i (1-t))

omit [Fintype X] in
theorem count_complement (A : Fin n → Set X) (x : X) :
    countHits (fun i => (A i)ᶜ) x = n - countHits A x := by
  simp [countHits,bit_complement,sum_sub_distrib]

theorem mgf_runs (q : Law X) (A : Fin n → Set X) (p t : ℝ)
    (hi : independentBits q A) (hp : ∀ i, prob q (A i) = p) (ht : 0 ≤ t) :
    (∑ x, q.p x * Real.exp (countHits A x*t - n*(p*t+t^2/8))) ≤ 1 := by
  let c := p*t+t^2/8
  let f := fun (i : Fin n) (y : ℝ) => Real.exp (y*t-c)
  have e (x : X) :
      Real.exp (countHits A x*t - n*(p*t+t^2/8)) = ∏ i, f i (bit (A i) x) := by
    unfold f
    rw [← Real.exp_sum,sum_sub_distrib,← sum_mul]
    simp [countHits,c,mul_add]
  simp_rw [e]
  rw [hi f]
  apply Finset.prod_le_one
  · intro i _
    exact sum_nonneg fun x _ => mul_nonneg (q.pos _).le (Real.exp_pos _).le
  intro i _
  have s (x : X) : f i (bit (A i) x) =
      Real.exp ((if x ∈ A i then t else 0) - c) := by
    by_cases h : x ∈ A i <;> simp [f,bit,h]
  simp_rw [s]
  rw [tilt_sum,hp i]
  obtain ⟨l,u⟩ := between q (A i)
  rw [hp i] at l u
  exact bernoulli_mgf p t l u ht

theorem upper_runs (q : Law X) (A : Fin n → Set X) (p r : ℝ)
    (hi : independentBits q A) (hp : ∀ i, prob q (A i) = p) (hr : 0 ≤ r) :
    prob q {x | n*(p+r) ≤ countHits A x} ≤ Real.exp (-2*n*r^2) := by
  let c := (-2:ℝ)*n*r^2
  let a := fun x => countHits A x*(4*r) - n*(p*(4*r)+(4*r)^2/8)
  have mg : (∑ x, q.p x * Real.exp (a x)) ≤ 1 :=
    mgf_runs q A p (4*r) hi hp (by linarith)
  have h (x : X) :
      (if x ∈ {x | n*(p+r) ≤ countHits A x} then q.p x else 0) ≤
      q.p x * Real.exp (a x) * Real.exp c := by
    split
    · rename_i u
      change (n:ℝ)*(p+r) ≤ countHits A x at u
      have z : 0 ≤ a x + c := by
        unfold a c
        linarith only [mul_le_mul_of_nonneg_right u hr]
      rw [mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right (q.pos _).le (Real.one_le_exp_iff.mpr z)
    · exact mul_nonneg (mul_nonneg (q.pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le
  apply le_trans (sum_le_sum (s:=univ) (fun x _ => h x))
  rw [← sum_mul]
  exact mul_le_of_le_one_left (Real.exp_pos _).le mg

theorem prob_union (q : Law X) (A B : Set X) :
    prob q (A ∪ B) ≤ prob q A + prob q B := by
  unfold prob
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases h : x ∈ A <;> by_cases k : x ∈ B <;> simp [h,k,(q.pos x).le]

theorem prob_mono (q : Law X) {A B : Set X} (h : A ⊆ B) : prob q A ≤ prob q B := by
  apply sum_le_sum
  intro x _
  by_cases e : x ∈ A
  · simp [e,h e]
  simp [e]
  split <;> simp [(q.pos x).le]

theorem two_sided_runs (q : Law X) (A : Fin n → Set X) (p r : ℝ)
    (hi : independentBits q A) (hp : ∀ i, prob q (A i) = p) (hr : 0 ≤ r) (hn : 0 < n) :
    prob q {x | r ≤ |countHits A x / n - p|} ≤ 2*Real.exp (-2*n*r^2) := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  let B := fun i => (A i)ᶜ
  have b (i : Fin n) : prob q (B i) = 1-p := by rw [show B i = _ from rfl,prob_complement,hp i]
  have u := upper_runs q A p r hi hp hr
  have l := upper_runs q B (1-p) r (complement_independent hi) b hr
  rw [two_mul]
  apply le_trans _ (le_trans (prob_union q _ _) (add_le_add u l))
  apply prob_mono
  intro x hx
  change r ≤ |countHits A x / n - p| at hx
  rcases le_abs.mp hx with g|g
  · left
    change (n:ℝ)*(p+r) ≤ countHits A x
    rw [mul_comm]
    exact (le_div_iff₀ pos).mp (by linarith)
  · right
    change (n:ℝ)*(1-p+r) ≤ countHits (fun i => (A i)ᶜ) x
    rw [count_complement]
    have w := (div_le_iff₀ pos).mp (show countHits A x/n ≤ p-r by linarith)
    linarith

theorem finite_union_bound (q : Law X) {I : Type} [Fintype I] (B : I → Set X) :
    prob q {x | ∃ i, x ∈ B i} ≤ ∑ i, prob q (B i) := by
  unfold prob
  rw [sum_comm (s:= (univ : Finset I))]
  apply sum_le_sum
  intro x _
  have f (i : I) (_ : i ∈ (univ : Finset I)) :
      0 ≤ (if x ∈ B i then q.p x else 0) := by split; exact (q.pos _).le; exact le_rfl
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    simpa only [if_pos hi] using (single_le_sum f (mem_univ i))
  exact sum_nonneg f

theorem simultaneous (q : Law X) {I : Type} [Fintype I]
    (A : I → Fin n → Set X) (p : I → ℝ) (r : ℝ)
    (hi : ∀ i, independentBits q (A i)) (hp : ∀ i j, prob q (A i j) = p i)
    (hr : 0 ≤ r) (hn : 0 < n) :
    1 - (Fintype.card I : ℝ) * (2 * Real.exp (-2*n*r^2)) ≤
      prob q {x | ∀ i, |countHits (A i) x/n - p i| < r} := by
  let B (i : I) := {x | r ≤ |countHits (A i) x/n - p i|}
  have e : {x | ∀ i, |countHits (A i) x/n - p i| < r} =
      {x | ∃ i, x ∈ B i}ᶜ := by
    ext x
    simp [B]
  rw [e,prob_complement]
  apply sub_le_sub_left
  apply le_trans (finite_union_bound q B)
  have z := sum_le_sum (s:=(univ : Finset I)) (fun i _ =>
    two_sided_runs q (A i) (p i) r (hi i) (hp i) hr hn)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using z

theorem four_cells (q : Law X) (A : Fin 4 → Fin 260 → Set X) (p : Fin 4 → ℝ)
    (hi : ∀ i, independentBits q (A i)) (hp : ∀ i j, prob q (A i j) = p i) :
    (0.95 : ℝ) < 1 - 8*Real.exp (-2*260*0.1^2) ∧
    1 - 8*Real.exp (-2*260*0.1^2) ≤
      prob q {x | ∀ i, |countHits (A i) x/260 - p i| < 0.1} := by
  refine ⟨numerical,?_⟩
  have t := simultaneous q A p 0.1 hi hp (by norm_num) (by decide)
  rw [Fintype.card_fin,← mul_assoc] at t
  norm_num only [Nat.cast_ofNat] at t ⊢
  exact t

/-- This derives product-expectation independence from the literal product
formula for the probabilities of every possible string of binary outcomes. -/
theorem atom_decomposition (q : Law X) {Y : Type} [Fintype Y] (b : X → Y) (g : Y → ℝ) :
    (∑ x, q.p x * g (b x)) = ∑ y, prob q {x | b x = y} * g y := by
  simp only [prob,sum_mul,ite_mul,zero_mul,Set.mem_setOf_eq]
  rw [sum_comm (s:=(univ : Finset Y))]
  simp

def flag (A : Set X) (x : X) : Bool := decide (x ∈ A)
def value (b : Bool) : ℝ := if b then 1 else 0

def productBits (q : Law X) (A : Fin n → Set X) :=
  ∀ y : Fin n → Bool,
    prob q {x | (fun i => flag (A i) x) = y} =
    ∏ i, prob q {x | flag (A i) x = y i}

theorem independent_of_product (q : Law X) (A : Fin n → Set X)
    (h : productBits q A) : independentBits q A := by
  intro f
  have e (i : Fin n) (x : X) : bit (A i) x = value (flag (A i) x) := by
    simp [bit,value,flag]
  have r (i : Fin n) :
      (∑ x, q.p x * f i (bit (A i) x)) =
      ∑ y, prob q {x | flag (A i) x = y} * f i (value y) := by
    simp_rw [e]
    exact atom_decomposition q (flag (A i)) (fun y => f i (value y))
  simp_rw [r]
  rw [Fintype.prod_sum (κ:=fun _ : Fin n => Bool)]
  simp_rw [e]
  have a := atom_decomposition q (fun x i => flag (A i) x)
    (fun y => ∏ i, f i (value (y i)))
  rw [a]
  apply sum_congr rfl
  intro y _
  rw [h,prod_mul_distrib]

theorem four_cells_product (q : Law X) (A : Fin 4 → Fin 260 → Set X) (p : Fin 4 → ℝ)
    (hi : ∀ i, productBits q (A i)) (hp : ∀ i j, prob q (A i j) = p i) :
    (0.95 : ℝ) < 1 - 8*Real.exp (-2*260*0.1^2) ∧
    1 - 8*Real.exp (-2*260*0.1^2) ≤
      prob q {x | ∀ i, |countHits (A i) x/260 - p i| < 0.1} :=
  four_cells q A p (fun i => independent_of_product q _ (hi i)) hp
#print axioms four_cells_product
end SCV.Stat
