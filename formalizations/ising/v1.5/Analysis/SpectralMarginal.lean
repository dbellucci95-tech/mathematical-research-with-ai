import SpectralNormalized
import SpectralDefect
noncomputable section
namespace Kinetic
open Ising
variable {n : ℕ} {L : List (X n)}

theorem act_sum {ι : Type} (l : StateList L) (A : Mat n ℝ) (s : Finset ι) (f : ι → Vec n ℝ) :
    act realOps L A (∑ i ∈ s, f i) = ∑ i ∈ s, act realOps L A (f i) := by
  funext x
  simp only [act,sum_eq_Finset L l,Finset.sum_apply]
  simp only [realOps,Finset.mul_sum]
  exact Finset.sum_comm

namespace Protocol
variable (E : Protocol n)

theorem run_sum {ι : Type} (l : StateList L) (p : List Instruction) (s : Finset ι) (f : ι → Vec n ℝ) :
    E.run L p (∑ i ∈ s, f i) = ∑ i ∈ s, E.run L p (f i) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [run,ih,act_sum l]

def levels := Finset.univ.image E.obs

theorem unobserved (l : StateList L) (p q : List Instruction) (f : Vec n ℝ) :
    E.run L (p ++ q) f = ∑ m ∈ E.levels, E.run L (p ++ .read m :: q) f := by
  have eq : E.run L q f = ∑ m ∈ E.levels, E.run L (.read m :: q) f := by
    funext x
    have mem : E.obs x ∈ E.levels := Finset.mem_image_of_mem E.obs (Finset.mem_univ _)
    simp only [Finset.sum_apply,E.reading l,Finset.sum_ite_eq,if_pos mem]
  simp only [E.run_append,← E.run_sum l]
  exact congrArg (E.run L p) eq

theorem observation_marginal (l : StateList L) (μ : Vec n ℝ) (p q : List Instruction) :
    E.observation L μ (p ++ q) =
      ∑ m ∈ E.levels, E.observation L μ (p ++ .read m :: q) := by
  unfold observation expect future
  rw [E.unobserved l p q]
  simp only [sum_eq_Finset L l,Finset.sum_apply]
  simp only [realOps,Finset.mul_sum]
  exact Finset.sum_comm

theorem same_time (l : StateList L) (p : List Instruction) (a b : ℤ) (f : Vec n ℝ) :
    E.run L (.read a :: .read b :: p) f = if a=b then E.run L (.read a :: p) f else 0 := by
  funext x
  rw [E.reading l,E.reading l]
  by_cases e : a=b
  · subst b
    rw [if_pos rfl,E.reading l]
    split <;> rfl
  rw [if_neg e]
  split_ifs with h k
  · exact (e (h.symm.trans k)).elim
  all_goals rfl
end Protocol

variable [NeZero n]

theorem adjoint_involutive (r : Rates) (K : Mat n ℝ) :
    adjoint r (adjoint r K) = K := by
  funext x y
  have gx := (gibbs_pos r x).ne'
  have gy := (gibbs_pos r y).ne'
  simp only [adjoint]
  field_simp

theorem square_nonnegative (r : Rates) (l : StateList L) (K : Mat n ℝ) (f : Vec n ℝ) :
    0 ≤ joint r L (positiveSquare r L K) f f := by
  unfold joint positiveSquare
  rw [actProd laws,innerG_move r l,adjoint_involutive]
  apply Finset.sum_nonneg
  intro i _
  rw [mul_assoc,← sq]
  exact mul_nonneg (gibbs_pos r i).le (sq_nonneg _)

theorem defect_nonnegative (r : Rates) (l : StateList L) (K : Mat n ℝ) (f : Vec n ℝ) :
    0 ≤ joint r L (pkp L (positiveSquare r L K) - positiveSquare r L (pkp L K)) f f := by
  rw [defect_identity r l]
  exact square_nonnegative r l _ _
end Kinetic
