import SpectralProtocol
noncomputable section
namespace Kinetic.Protocol
open Ising
open scoped Classical
variable {n : ℕ} (E : Protocol n) {L : List (X n)}

def kernel : Instruction → Mat n ℝ
| .read _ => fun x y => if x = y then 1 else 0
| .base => E.T
| .tag => E.U
| .extra => E.V

def matchesAt : Instruction → X n → Prop
| .read m, x => E.obs x = m
| _, _ => True

theorem kernel_law (h : E.Markov) (a : Instruction) : Stochastic (E.kernel a) := by
  cases a with
  | read _ =>
    constructor
    · intro x y
      simp only [kernel]
      split <;> simp
    · intro x
      simp [kernel]
  | base => exact h.1
  | tag => exact h.2.1
  | extra => exact h.2.2

theorem op_eq (a : Instruction) (x y : X n) :
    E.op a x y = if E.matchesAt a x then E.kernel a x y else 0 := by
  cases a with
  | read m =>
    simp only [op,level,diagonal,kernel,matchesAt]
    split_ifs <;> rfl
  | base | tag | extra => simp [op,matchesAt,kernel]

def Path (n : ℕ) : List Instruction → Type
| [] => Unit
| _ :: p => X n × Path n p

instance empty_path : Unique (Path n []) := inferInstanceAs (Unique Unit)

instance paths (n : ℕ) : (p : List Instruction) → Fintype (Path n p)
| [] => inferInstanceAs (Fintype Unit)
| _ :: p => by
  letI : Fintype (Path n p) := paths n p
  exact inferInstanceAs (Fintype (X n × Path n p))

def weight : (p : List Instruction) → X n → Path n p → ℝ
| [], _, _ => 1
| a :: p, x, z => E.kernel a x z.1 * weight p z.1 z.2

def event : (p : List Instruction) → X n → Path n p → Prop
| [], _, _ => True
| a :: p, x, z => E.matchesAt a x ∧ event p z.1 z.2

def endpoint : (p : List Instruction) → X n → Path n p → X n
| [], x, _ => x
| _ :: p, _, z => endpoint p z.1 z.2

theorem split_path (a : Instruction) (p : List Instruction) (f : Path n (a::p) → ℝ) :
    ∑ z, f z = ∑ y : X n, ∑ z : Path n p, f (y,z) :=
  Fintype.sum_prod_type (α₁:=X n) (α₂:=Path n p) f

theorem path_law (h : E.Markov) (p : List Instruction) (x : X n) :
    (∀ z, 0 ≤ E.weight p x z) ∧ ∑ z, E.weight p x z = 1 := by
  induction p generalizing x with
  | nil =>
    constructor
    · intro z
      simp [weight]
    rw [Fintype.sum_unique]
    rfl
  | cons a p ih =>
    constructor
    · intro z
      rw [weight]
      exact mul_nonneg ((E.kernel_law h a).1 _ _) ((ih _).1 _)
    · rw [split_path a p]
      simp only [weight,← Finset.mul_sum,fun y => (ih y).2,mul_one]
      exact (E.kernel_law h a).2 x

theorem path_formula (l : StateList L) (p : List Instruction) (x : X n) (f : Vec n ℝ) :
    E.run L p f x = ∑ z : Path n p,
      if E.event p x z then E.weight p x z * f (endpoint p x z) else 0 := by
  induction p generalizing x with
  | nil =>
    rw [Fintype.sum_unique]
    simp [event,weight,endpoint,run]
  | cons a p ih =>
    rw [E.transition l,split_path a p]
    apply Finset.sum_congr rfl
    intro y _
    rw [ih,E.op_eq,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    simp only [event,endpoint,weight]
    by_cases u : E.matchesAt a x <;> by_cases v : E.event p y z <;> simp [u,v,mul_assoc]

theorem observation_formula (l : StateList L) (p : List Instruction) (μ : Vec n ℝ) :
    E.observation L μ p = ∑ x, μ x * ∑ z : Path n p,
      if E.event p x z then E.weight p x z else 0 := by
  unfold observation expect future
  rw [sum_eq_Finset L l]
  simp only [E.path_formula l,mul_one]
  rfl

theorem joint_formula [NeZero n] (l : StateList L) (r : Rates) (p q : List Instruction) (K : Mat n ℝ) :
    E.probability r L p q K = ∑ x, equilibrium r x * ∑ z : Path n p,
      if E.event p x z then E.weight p x z *
        ∑ y, K (endpoint p x z) y * ∑ w : Path n q,
          if E.event q y w then E.weight q y w else 0
      else 0 := by
  unfold probability expect future
  simp only [sum_eq_Finset L l,E.path_formula l,act,mul_one]
  rfl

theorem joint_probability [NeZero n] (l : StateList L) (r : Rates) (p q : List Instruction)
    {K : Mat n ℝ} (k : Stochastic K) (h : E.Markov) :
    0 ≤ E.probability r L p q K ∧ E.probability r L p q K ≤ 1 := by
  let f := E.run L p (act realOps L K (E.future L q))
  have b : Bounds f := E.run_bounds l h _ (stochastic_step l k
    (E.run_bounds l h q (fun _ => ⟨zero_le_one,le_rfl⟩)))
  have μ := equilibrium_law (n:=n) r
  unfold probability expect
  rw [sum_eq_Finset L l]
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (μ.1 j) (b j).1
  · rw [← μ.2]
    exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (μ.1 j) (b j).2
end Kinetic.Protocol
