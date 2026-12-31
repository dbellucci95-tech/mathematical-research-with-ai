import IsingPinsker
/-! Adaptive choice of a full protocol between measurements. The finite
support can depend on the protocol and the private randomization history.
Only the complete word incurs information cost. -/
noncomputable section
namespace SCV.Stat
open Finset
open scoped Classical
variable {X W : Type} [Fintype X] [Fintype W]

def extendTree (p : Law X) {Z : X → Type} [∀ x, Fintype (Z x)]
    (k : ∀ x, Law (Z x)) : Law (Sigma Z) where
  p := fun z => p.p z.1 * (k z.1).p z.2
  pos := fun z => mul_pos (p.pos _) ((k _).pos _)
  norm := by
    rw [Fintype.sum_sigma]
    simp only [← mul_sum,Law.norm,mul_one]

theorem chain_tree (p q : Law X) {Z : X → Type} [∀ x, Fintype (Z x)]
    (k h : ∀ x, Law (Z x)) :
    kl (extendTree p k) (extendTree q h) = kl p q + ∑ x, p.p x * kl (k x) (h x) := by
  unfold kl
  rw [Fintype.sum_sigma,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [extendTree,← div_mul_div_comm]
  have e (y : Z x) : Real.log (p.p x / q.p x * ((k x).p y / (h x).p y)) =
      Real.log (p.p x / q.p x) + Real.log ((k x).p y / (h x).p y) :=
    Real.log_mul (div_pos (p.pos _) (q.pos _)).ne' (div_pos ((k x).pos _) ((h x).pos _)).ne'
  simp_rw [e,mul_add]
  rw [sum_add_distrib,← sum_mul,← mul_sum,Law.norm,mul_one]
  simp only [mul_assoc,← mul_sum]

theorem kl_self (p : Law X) : kl p p = 0 := by
  simp [kl,fun x => (p.pos x).ne']

def selected (p : Law X) (f : X → W) (w : W) := prob p {x | f x = w}

theorem selected_sum (p : Law X) (f : X → W) (g : W → ℝ) :
    (∑ w, selected p f w * g w) = ∑ x, p.p x * g (f x) := by
  simp only [selected,prob,sum_mul,ite_mul,zero_mul,Set.mem_setOf_eq]
  rw [sum_comm]
  simp

theorem selected_mass (p : Law X) (f : X → W) : (∑ w, selected p f w) = 1 := by
  simpa only [mul_one,p.norm] using selected_sum p f (fun _ => 1)

variable {Y : W → Type} [∀ w, Fintype (Y w)]

/-- An entire transcript. The index c counts selections in expectation
under the first hypothesis. A coin can encode any policy randomization,
including an independent randomized choice or a randomized terminal test. -/
inductive Protocol (P Q : ∀ w, Law (Y w)) :
    {H : Type} → [Fintype H] → Law H → Law H → ℕ → (W → ℝ) → Prop where
| start {H : Type} [Fintype H] (p : Law H) : Protocol P Q p p 0 (fun _ => 0)
| coin {H : Type} [Fintype H] {p q : Law H} {n c}
    (prev : Protocol P Q p q n c) {Z : H → Type} [∀ x, Fintype (Z x)]
    (r : ∀ x, Law (Z x)) :
    Protocol P Q (extendTree p r) (extendTree q r) n c
| run {H : Type} [Fintype H] {p q : Law H} {n c}
    (prev : Protocol P Q p q n c) (f : H → W) :
    Protocol P Q (extendTree p (Z:=fun x => Y (f x)) (fun x => P (f x)))
      (extendTree q (Z:=fun x => Y (f x)) (fun x => Q (f x)))
      (n+1) (fun w => c w + selected p f w)

variable {P Q : ∀ w, Law (Y w)} {p q : Law X} {n : ℕ} {c : W → ℝ}

theorem Protocol.accounts (h : Protocol P Q p q n c) :
    (∀ w, 0 ≤ c w) ∧ (∑ w, c w) = n ∧ kl p q = ∑ w, c w * kl (P w) (Q w) := by
  induction h with
  | start p => simp [kl_self]
  | coin prev r ih =>
    rw [chain_tree]
    simpa [kl_self] using ih
  | @run H inst p q n c prev f ih =>
    obtain ⟨pos,total,cost⟩ := ih
    refine ⟨fun w => add_nonneg (pos w) (between p _).1,?_,?_⟩
    · rw [sum_add_distrib,total,selected_mass,Nat.cast_succ]
    · rw [chain_tree,cost]
      simp_rw [add_mul]
      rw [sum_add_distrib,selected_sum]

theorem Protocol.upper (h : Protocol P Q p q n c) (d : ℝ)
    (bound : ∀ w, kl (P w) (Q w) ≤ d) :
    kl p q ≤ n*d := by
  obtain ⟨a,b,t⟩ := h.accounts
  rw [t]
  calc
    _ ≤ ∑ w, c w * d := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (bound w) (a w)
    _ = _ := by rw [← sum_mul,b]

theorem adaptive_test [Nonempty W] (h : Protocol P Q p q n c)
    (A : Set X) (miss : 1 - prob p A ≤ 1/20) (fa : prob q A ≤ 1/20) :
    0.9 ≤ prob p A - prob q A ∧
    1.62 ≤ n * univ.sup' univ_nonempty (fun w => kl (P w) (Q w)) := by
  refine ⟨by linarith, (test_threshold p q A miss fa).trans (h.upper _ ?_)⟩
  intro w
  exact Finset.le_sup' (fun w => kl (P w) (Q w)) (mem_univ w)

theorem allocated_test (h : Protocol P Q p q n c) (a : W → ℝ)
    (allocation : ∀ w, c w = n*a w)
    (A : Set X) (miss : 1 - prob p A ≤ 1/20) (fa : prob q A ≤ 1/20) :
    1.62 ≤ n * ∑ w, a w * kl (P w) (Q w) := by
  have t := test_threshold p q A miss fa
  rw [h.accounts.2.2] at t
  simp_rw [allocation,mul_assoc] at t
  rw [mul_sum]
  exact t

theorem test_variation (p q : Law X) (A : Set X)
    (miss : 1 - prob p A ≤ 1/20) (fa : prob q A ≤ 1/20) :
    0.9 ≤ (∑ x, |p.p x - q.p x|)/2 := by
  have b (x : X) : 2*((if x ∈ A then p.p x else 0) - (if x ∈ A then q.p x else 0))
      - (p.p x - q.p x) ≤ |p.p x - q.p x| := by
    by_cases h : x ∈ A
    · simp only [if_pos h]
      linarith [le_abs_self (p.p x - q.p x)]
    simp only [if_neg h]
    linarith [neg_le_abs (p.p x - q.p x)]
  have g := sum_le_sum (s:=univ) (fun x _ => b x)
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_sub_distrib,p.norm,q.norm] at g
  unfold prob at miss fa
  linarith

omit [Fintype W] in
/-- Distribution of the word drawn using an independent fresh private
seed. A constant function includes a deterministic choice. -/
theorem selected_seed {U : Type} [Fintype U] (p : Law X) (a : Law U) (g : U → W) :
    selected (extendTree p (Z:=fun _ => U) (fun _ => a)) (fun z => g z.2)
      = selected a g := by
  funext w
  unfold selected prob
  rw [Fintype.sum_sigma]
  simp only [Set.mem_setOf_eq,extendTree]
  have e (x : X) (u : U) : (if g u = w then p.p x * a.p u else 0) =
      p.p x * (if g u = w then a.p u else 0) := by simp [mul_ite]
  simp_rw [e,← mul_sum]
  rw [← sum_mul,p.norm,one_mul]

/-- At each step a fresh random seed is read. The map to a protocol and
the law of the seed are fixed before the experiment. This covers both
fixed balanced schedules and independent random reallocations. -/
inductive Planned (P Q : ∀ w, Law (Y w)) :
    {H : Type} → [Fintype H] → Law H → Law H → ℕ → (W → ℝ) → Prop where
| start {H : Type} [Fintype H] (p : Law H) : Planned P Q p p 0 (fun _ => 0)
| fixed {H : Type} [Fintype H] {p q : Law H} {n c}
    (prev : Planned P Q p q n c) (v : W) :
    Planned P Q (extendTree p (Z:=fun _ => Y v) (fun _ => P v))
      (extendTree q (Z:=fun _ => Y v) (fun _ => Q v))
      (n+1) (fun w => c w + if v = w then 1 else 0)
| draw {H : Type} [Fintype H] {p q : Law H} {n c}
    (prev : Planned P Q p q n c) {U : Type} [Fintype U] (a : Law U) (g : U → W) :
    Planned P Q
      (extendTree (extendTree p (Z:=fun _ => U) (fun _ => a))
        (Z:=fun z => Y (g z.2)) (fun z => P (g z.2)))
      (extendTree (extendTree q (Z:=fun _ => U) (fun _ => a))
        (Z:=fun z => Y (g z.2)) (fun z => Q (g z.2)))
      (n+1) (fun w => c w + selected a g w)

omit [Fintype W] in
theorem Planned.protocol (h : Planned P Q p q n c) : Protocol P Q p q n c := by
  induction h with
  | start s => exact .start s
  | @fixed H inst p q n c prev v ih =>
    have e : selected p (fun _ => v) = (fun w => if v = w then 1 else 0) := by
      funext w
      by_cases hw : v = w <;> simp [selected,prob,hw,p.norm]
    have r := ih.run (fun _ => v)
    rw [e] at r
    exact r
  | @draw H inst p q n c prev U instU a g ih =>
    have r := (ih.coin (Z:=fun _ => U) (fun _ => a)).run (fun z => g z.2)
    rw [selected_seed] at r
    exact r

theorem planned_test (h : Planned P Q p q n c) (a : W → ℝ)
    (allocation : ∀ w, c w = n*a w)
    (A : Set X) (miss : 1 - prob p A ≤ 1/20) (fa : prob q A ≤ 1/20) :
    0.9 ≤ (∑ x, |p.p x - q.p x|)/2 ∧
    1.62 ≤ n * ∑ w, a w * kl (P w) (Q w) :=
  ⟨test_variation p q A miss fa,allocated_test h.protocol a allocation A miss fa⟩

/-- Independent repetitions at fixed allocation a. -/
inductive Repeated (P Q : ∀ w, Law (Y w)) (a : Law W) :
    {H : Type} → [Fintype H] → Law H → Law H → ℕ → Prop where
| start {H : Type} [Fintype H] (p : Law H) : Repeated P Q a p p 0
| draw {H : Type} [Fintype H] {p q : Law H} {n}
    (prev : Repeated P Q a p q n) :
    Repeated P Q a
      (extendTree (extendTree p (Z:=fun _ => W) (fun _ => a))
        (Z:=fun z => Y z.2) (fun z => P z.2))
      (extendTree (extendTree q (Z:=fun _ => W) (fun _ => a))
        (Z:=fun z => Y z.2) (fun z => Q z.2)) (n+1)

theorem Repeated.planned {a : Law W} (h : Repeated P Q a p q n) :
    Planned P Q p q n (fun w => n*a.p w) := by
  induction h with
  | start s => simpa only [Nat.cast_zero,zero_mul] using (Planned.start (P:=P) (Q:=Q) s)
  | @draw H inst p q n prev ih =>
    have e : selected a id = a.p := by
      funext w
      simp [selected,prob]
    have t := ih.draw a id
    rw [e] at t
    simpa only [id,Nat.cast_succ,add_mul,one_mul] using t

theorem repeated_test (a : Law W) (h : Repeated P Q a p q n)
    (A : Set X) (miss : 1 - prob p A ≤ 1/20) (fa : prob q A ≤ 1/20) :
    0.9 ≤ (∑ x, |p.p x - q.p x|)/2 ∧
    1.62 ≤ n * ∑ w, a.p w * kl (P w) (Q w) :=
  planned_test h.planned a.p (fun _ => rfl) A miss fa

theorem adaptive_tv_test [Nonempty W] (h : Protocol P Q p q n c)
    (A : Set X) (miss : 1 - prob p A ≤ 1/20) (fa : prob q A ≤ 1/20) :
    0.9 ≤ (∑ x, |p.p x - q.p x|)/2 ∧
    1.62 ≤ n * univ.sup' univ_nonempty (fun w => kl (P w) (Q w)) :=
  ⟨test_variation p q A miss fa,(adaptive_test h A miss fa).2⟩

#print axioms adaptive_test
#print axioms allocated_test
#print axioms planned_test
#print axioms repeated_test
#print axioms adaptive_tv_test
end SCV.Stat
