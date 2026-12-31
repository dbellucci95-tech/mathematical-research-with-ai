import SpectralOperational
import SpectralPaths
import LayerHorizon
noncomputable section
namespace Kinetic
open Ising
open Layer (Bounded space dplus)
variable {n : ℕ} [NeZero n] {L : List (X n)}

def intervals : List Instruction → ℕ
| [] => 0
| .read _ :: p => intervals p
| _ :: p => intervals p + 1

omit [NeZero n] in
theorem bounded_word (T U V : Mat n ℝ) (b : Bool) (j : ℕ) (f : Vec n ℝ)
    (h : Bounded L T U V b j f) :
    ∃ p, Allowed b p ∧ intervals p ≤ j ∧ (Protocol.mk sensor T U V).future L p = f := by
  induction h with
  | start => exact ⟨[],by simp [Allowed],le_rfl,rfl⟩
  | more _ ih =>
    obtain ⟨p,hp,hj,rfl⟩ := ih
    exact ⟨p,hp,Nat.le_succ_of_le hj,rfl⟩
  | observe m _ ih =>
    obtain ⟨p,hp,hj,rfl⟩ := ih
    exact ⟨.read m :: p,by simpa [Allowed,List.count_cons] using hp,hj,rfl⟩
  | base _ ih =>
    obtain ⟨p,hp,hj,rfl⟩ := ih
    exact ⟨.base :: p,by simpa [Allowed,List.count_cons] using hp,Nat.succ_le_succ hj,rfl⟩
  | tag _ ih =>
    obtain ⟨p,hp,hj,rfl⟩ := ih
    exact ⟨.tag :: p,by simpa [Allowed,List.count_cons] using hp,Nat.succ_le_succ hj,rfl⟩
  | insert _ ih =>
    obtain ⟨p,hp,hj,rfl⟩ := ih
    exact ⟨.extra :: p,by simpa [Allowed,List.count_cons] using hp,Nat.succ_le_succ hj,rfl⟩

omit [NeZero n] in
theorem finite_test (l : StateList L) (T U V : Mat n ℝ) (b : Bool) (j : ℕ) (μ ν : Vec n ℝ)
    (h : ∀ p, Allowed b p → intervals p ≤ j →
      (Protocol.mk sensor T U V).observation L μ p = (Protocol.mk sensor T U V).observation L ν p)
    (f : Vec n ℝ) (hf : f ∈ space L T U V b j) :
    expect realOps L μ f = expect realOps L ν f := by
  have eq (μ f : Vec n ℝ) : expect realOps L μ f = ∑ x, μ x * f x := sum_eq_Finset L l _
  let S : Submodule ℝ (Vec n ℝ) := {
    carrier := {g | expect realOps L μ g = expect realOps L ν g}
    zero_mem' := by change expect realOps L μ 0 = expect realOps L ν 0; simp [eq]
    add_mem' := by
      intro f g a c
      change expect realOps L μ f = expect realOps L ν f at a
      change expect realOps L μ g = expect realOps L ν g at c
      change expect realOps L μ (f+g) = expect realOps L ν (f+g)
      simp only [eq,Pi.add_apply,mul_add,Finset.sum_add_distrib] at a c ⊢
      rw [a,c]
    smul_mem' := by
      intro a f p
      have m (v : Vec n ℝ) : expect realOps L v (a • f) = a * expect realOps L v f := by
        simp only [eq,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm a]
      change expect realOps L μ f = expect realOps L ν f at p
      change expect realOps L μ (a • f) = expect realOps L ν (a • f)
      rw [m,m,p] }
  have le : space L T U V b j ≤ S := by
    refine Submodule.span_le.mpr ?_
    intro g hg
    obtain ⟨p,bp,kp,rfl⟩ := bounded_word T U V b j g hg
    exact h p bp kp
  exact le hf

theorem finite_identification (hn : 6 ≤ n) (r : Rates) (ε τ : ℝ) (he : -1 < ε)
    (ne : ε ≠ 0) (ht : 0 < τ) (l : StateList L) (V : Mat n ℝ) (μ ν : Vec n ℝ) :
    let E := ordinary r ε τ V
    ((∀ p, Allowed false p → intervals p ≤ dplus n - n - 1 →
      E.observation L μ p = E.observation L ν p) ↔ mass realOps μ = mass realOps ν) ∧
    (¬ Descends realOps L V → ((∀ p, Allowed true p → intervals p ≤ 2^n - n - 1 →
      E.observation L μ p = E.observation L ν p) ↔ μ = ν)) := by
  intro E
  obtain ⟨_,even,full⟩ := Layer.horizons main_equality n hn r ε τ he ne ht L l V
  have id := identification hn r ε τ he ne ht L l V μ ν
  constructor
  · constructor
    · intro a
      apply id.1.mp
      intro f hf
      have symm := ((history_span hn r ε τ he ne ht L l V).1 f).mp (fun _ _ h => h _ hf)
      exact finite_test l E.T E.U V false _ μ ν a _ ((even f).mpr symm)
    · intro m p hp _
      exact (word_identification hn r ε τ he ne ht l V μ ν).1.mpr m p hp
  · intro d
    constructor
    · intro a
      apply (id.2.2 d).mp
      intro f _
      apply finite_test l E.T E.U V true _ μ ν a f
      exact (full d).symm ▸ (show f ∈ (⊤ : Submodule ℝ (Vec n ℝ)) from trivial)
    · rintro rfl _ _ _
      rfl
end Kinetic
