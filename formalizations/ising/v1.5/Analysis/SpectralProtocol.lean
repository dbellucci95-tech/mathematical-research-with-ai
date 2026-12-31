import SpectralEquilibrium
import SpectralMarkov
noncomputable section
namespace Kinetic
open Ising

/-- A reading acts at the current state. Consecutive transitions omit observations. -/
inductive Instruction
| read (m : Int)
| base
| tag
| extra
deriving DecidableEq

def Allowed (b : Bool) (p : List Instruction) :=
  p.count .extra ≤ if b then 1 else 0

theorem reverse_allowed (b : Bool) (p : List Instruction) : Allowed b p.reverse ↔ Allowed b p := by
  simp [Allowed]

structure Protocol (n : ℕ) where
  obs : X n → Int
  T : Mat n ℝ
  U : Mat n ℝ
  V : Mat n ℝ

namespace Protocol
variable {n : ℕ} (E : Protocol n) {L : List (X n)}

def op : Instruction → Mat n ℝ
| .read m => level realOps E.obs m
| .base => E.T
| .tag => E.U
| .extra => E.V

def run (L : List (X n)) : List Instruction → Vec n ℝ → Vec n ℝ
| [], f => f
| a :: p, f => act realOps L (E.op a) (run L p f)

def future (L : List (X n)) (p : List Instruction) := E.run L p (fun _ => 1)

theorem run_append (L : List (X n)) (p q : List Instruction) (f : Vec n ℝ) :
    E.run L (p ++ q) f = E.run L p (E.run L q f) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [List.cons_append,run,ih]

theorem history_word (L : List (X n)) (b : Bool) (f : Vec n ℝ) :
    History realOps L E.obs E.T E.U E.V b f ↔ ∃ p, Allowed b p ∧ E.future L p = f := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨[],by simp [Allowed],rfl⟩
    | observe m _ ih =>
      obtain ⟨p,h,rfl⟩ := ih
      exact ⟨.read m :: p, by simpa [Allowed,List.count_cons] using h, rfl⟩
    | base _ ih =>
      obtain ⟨p,h,rfl⟩ := ih
      exact ⟨.base :: p, by simpa [Allowed,List.count_cons] using h, rfl⟩
    | tag _ ih =>
      obtain ⟨p,h,rfl⟩ := ih
      exact ⟨.tag :: p, by simpa [Allowed,List.count_cons] using h, rfl⟩
    | insert _ ih =>
      obtain ⟨p,h,rfl⟩ := ih
      exact ⟨.extra :: p, by simp [Allowed,List.count_cons] at h ⊢; omega, rfl⟩
  · rintro ⟨p,h,rfl⟩
    induction p generalizing b with
    | nil => exact History.start
    | cons a p ih =>
      cases a with
      | read m => exact .observe m (ih b (by simpa [Allowed,List.count_cons] using h))
      | base => exact .base (ih b (by simpa [Allowed,List.count_cons] using h))
      | tag => exact .tag (ih b (by simpa [Allowed,List.count_cons] using h))
      | extra =>
        cases b
        · simp [Allowed,List.count_cons] at h
        · exact .insert (ih false (by simp [Allowed,List.count_cons] at h ⊢; omega))

theorem reading (l : StateList L) (m : Int) (p : List Instruction) (f : Vec n ℝ) (x : X n) :
    E.run L (.read m :: p) f x = if E.obs x = m then E.run L p f x else 0 := by
  rw [run,op,level,actDiag realOps l]
  split <;> simp [realOps, *]

theorem transition (l : StateList L) (a : Instruction) (p : List Instruction) (f : Vec n ℝ) (x : X n) :
    E.run L (a :: p) f x = ∑ y, E.op a x y * E.run L p f y := by
  rw [run,act,sum_eq_Finset L l]
  rfl

def Markov := Stochastic E.T ∧ Stochastic E.U ∧ Stochastic E.V
def Bounds (f : Vec n ℝ) := ∀ i, 0 ≤ f i ∧ f i ≤ 1

theorem stochastic_step (l : StateList L) {K : Mat n ℝ} (h : Stochastic K)
    {f : Vec n ℝ} (b : Bounds f) : Bounds (act realOps L K f) := by
  intro i
  rw [act,sum_eq_Finset L l]
  change 0 ≤ ∑ j, K i j * f j ∧ ∑ j, K i j * f j ≤ 1
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (h.1 i j) (b j).1
  · rw [← h.2 i]
    exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (h.1 i j) (b j).2

theorem run_bounds (l : StateList L) (markov : E.Markov) (p : List Instruction) {f : Vec n ℝ}
    (b : Bounds f) : Bounds (E.run L p f) := by
  induction p with
  | nil => exact b
  | cons a p ih =>
    cases a with
    | read m =>
      intro x
      rw [E.reading l]
      split
      · exact ih x
      · simp
    | base => exact stochastic_step l markov.1 ih
    | tag => exact stochastic_step l markov.2.1 ih
    | extra => exact stochastic_step l markov.2.2 ih

def Distribution (μ : Vec n ℝ) := (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

def observation (L : List (X n)) (μ : Vec n ℝ) (p : List Instruction) :=
  expect realOps L μ (E.future L p)

theorem history_probability (l : StateList L) (markov : E.Markov) (μ : Vec n ℝ)
    (hμ : Distribution μ) (p : List Instruction) :
    0 ≤ E.observation L μ p ∧ E.observation L μ p ≤ 1 := by
  have b : Bounds (E.future L p) := E.run_bounds l markov p (fun _ => ⟨zero_le_one,le_rfl⟩)
  unfold observation expect
  rw [sum_eq_Finset L l]
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hμ.1 j) (b j).1
  · rw [← hμ.2]
    exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hμ.1 j) (b j).2

theorem observations_iff (L : List (X n)) (b : Bool) (μ ν : Vec n ℝ) :
    (∀ p, Allowed b p → E.observation L μ p = E.observation L ν p) ↔
      SameHistoryLaw realOps L E.obs E.T E.U E.V b μ ν := by
  constructor
  · intro h f hf
    obtain ⟨p,hp,rfl⟩ := (E.history_word L b f).mp hf
    exact h p hp
  · intro h p hp
    exact h _ ((E.history_word L b _).mpr ⟨p,hp,rfl⟩)

variable [NeZero n]

def partition (r : Rates) := ∑ x : X n, gibbs r x
def equilibrium (r : Rates) (x : X n) := gibbs r x / partition (n:=n) r

theorem partition_pos (r : Rates) : 0 < partition (n:=n) r :=
  Finset.sum_pos (fun x _ => gibbs_pos r x) Finset.univ_nonempty

theorem equilibrium_law (r : Rates) : Distribution (equilibrium (n:=n) r) := by
  refine ⟨fun x => (div_pos (gibbs_pos r x) (partition_pos r)).le,?_⟩
  unfold equilibrium
  rw [← Finset.sum_div]
  exact div_self (partition_pos r).ne'

def Reversible (r : Rates) :=
  adjoint r E.T = E.T ∧ adjoint r E.U = E.U ∧ adjoint r E.V = E.V

theorem op_reversible (r : Rates) (h : E.Reversible r) (a : Instruction) :
    adjoint r (E.op a) = E.op a := by
  cases a with
  | read m => exact adjoint_diag r _
  | base => exact h.1
  | tag => exact h.2.1
  | extra => exact h.2.2

theorem reverse_run (r : Rates) (l : StateList L) (h : E.Reversible r) (p : List Instruction)
    (f g : Vec n ℝ) : innerG r f (E.run L p g) = innerG r (E.run L p.reverse f) g := by
  induction p generalizing f with
  | nil => rfl
  | cons a p ih =>
    rw [run,innerG_move r l,E.op_reversible r h,ih,List.reverse_cons,E.run_append]
    rfl

/-- The equilibrium weight of a past word ending at a fixed state. -/
theorem past_given_state (r : Rates) (l : StateList L) (h : E.Reversible r) (p : List Instruction)
    (x : X n) :
    expect realOps L (equilibrium r) (E.run L p (point realOps x)) =
    equilibrium r x * E.future L p.reverse x := by
  unfold expect
  rw [sum_eq_Finset L l]
  have z (f : Vec n ℝ) : ∑ i, equilibrium r i * f i =
      innerG r (fun _ => 1) f / partition (n:=n) r := by
    simp only [innerG,mul_one,equilibrium,Finset.sum_div, div_mul_eq_mul_div]
  change ∑ i, equilibrium r i * E.run L p (point realOps x) i = _
  rw [z,E.reverse_run r l h]
  simp [innerG,point,realOps,equilibrium,future,div_mul_eq_mul_div]

/-- Word p precedes a general intervention K. Word q follows it. -/
def probability (r : Rates) (L : List (X n)) (p q : List Instruction) (K : Mat n ℝ) :=
  expect realOps L (equilibrium r) (E.run L p (act realOps L K (E.future L q)))

theorem probability_joint (r : Rates) (l : StateList L) (h : E.Reversible r)
    (p q : List Instruction) (K : Mat n ℝ) :
    E.probability r L p q K =
    joint r L K (E.future L p.reverse) (E.future L q) / partition (n:=n) r := by
  let g := act realOps L K (E.future L q)
  have z : E.probability r L p q K = innerG r (fun _ => 1) (E.run L p g) / partition (n:=n) r := by
    unfold probability expect
    rw [sum_eq_Finset L l]
    simp only [g,realOps,innerG,mul_one,equilibrium,Finset.sum_div, div_mul_eq_mul_div]
  rw [z,E.reverse_run r l h]
  rfl

def Indistinguishable (r : Rates) (L : List (X n)) (b : Bool) (K H : Mat n ℝ) :=
  ∀ p q, Allowed b p → Allowed b q → E.probability r L p q K = E.probability r L p q H

theorem indistinguishable_iff (r : Rates) (l : StateList L) (h : E.Reversible r)
    (b : Bool) (K H : Mat n ℝ) :
    E.Indistinguishable r L b K H ↔ equalTests r L E.obs E.T E.U E.V b K H := by
  constructor
  · intro a f g hf hg
    obtain ⟨p,hp,rfl⟩ := (E.history_word L b f).mp hf
    obtain ⟨q,hq,rfl⟩ := (E.history_word L b g).mp hg
    have e := a p.reverse q ((reverse_allowed b p).mpr hp) hq
    rw [E.probability_joint r l h,E.probability_joint r l h,List.reverse_reverse] at e
    exact (div_left_inj' (partition_pos r).ne').mp e
  · intro a p q hp hq
    rw [E.probability_joint r l h,E.probability_joint r l h]
    exact congrArg (· / partition (n:=n) r) (a _ _
      ((E.history_word L b _).mpr ⟨p.reverse,(reverse_allowed b p).mpr hp,rfl⟩)
      ((E.history_word L b _).mpr ⟨q,hq,rfl⟩))
end Protocol
end Kinetic
