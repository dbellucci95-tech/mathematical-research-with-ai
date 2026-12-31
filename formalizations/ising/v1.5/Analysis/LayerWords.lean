import LayerHorizon
import SpectralProtocol
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} {L : List (X n)} {T U K : Mat n ℝ}
  {j : ℕ} {f : X n → ℝ} {b : Bool}

def intervals : List Instruction → ℕ
| [] => 0
| .read _ :: p => intervals p
| _ :: p => intervals p + 1

theorem bounded_word :
    Bounded L T U K b j f ↔ ∃ p, Allowed b p ∧ intervals p ≤ j ∧
      (Protocol.mk sensor T U K).future L p = f := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨[],by simp [Allowed],le_rfl,rfl⟩
    | more _ ih =>
      obtain ⟨p,h,q,rfl⟩ := ih
      exact ⟨p,h,Nat.le_succ_of_le q,rfl⟩
    | observe m _ ih =>
      obtain ⟨p,h,q,rfl⟩ := ih
      exact ⟨.read m :: p, by simpa [Allowed,List.count_cons] using h,q,rfl⟩
    | base _ ih =>
      obtain ⟨p,h,q,rfl⟩ := ih
      exact ⟨.base :: p, by simpa [Allowed,List.count_cons] using h,Nat.succ_le_succ q,rfl⟩
    | tag _ ih =>
      obtain ⟨p,h,q,rfl⟩ := ih
      exact ⟨.tag :: p, by simpa [Allowed,List.count_cons] using h,Nat.succ_le_succ q,rfl⟩
    | insert _ ih =>
      obtain ⟨p,h,q,rfl⟩ := ih
      exact ⟨.extra :: p, by simp [Allowed,List.count_cons] at h ⊢; omega,Nat.succ_le_succ q,rfl⟩
  rintro ⟨p,h,q,rfl⟩
  induction j,q using Nat.le_induction with
  | succ _ _ ih => exact .more ih
  | base =>
    induction p generalizing b with
    | nil => exact .start
    | cons a p ih =>
      cases a with
      | read m => exact .observe m (ih (b:=b) (by simpa [Allowed,List.count_cons] using h))
      | base => exact .base (ih (b:=b) (by simpa [Allowed,List.count_cons] using h))
      | tag => exact .tag (ih (b:=b) (by simpa [Allowed,List.count_cons] using h))
      | extra =>
        cases b
        · simp [Allowed,List.count_cons] at h
        · exact .insert (ih (b:=false) (by simp [Allowed,List.count_cons] at h ⊢; omega))

def tests (L : List (X n)) (T U K : Mat n ℝ) (b : Bool) (j : ℕ) (μ ν : Vec n ℝ) :=
  ∀ p, Allowed b p → intervals p ≤ j →
    (Protocol.mk sensor T U K).observation L μ p = (Protocol.mk sensor T U K).observation L ν p

theorem tests_iff (μ ν : Vec n ℝ) :
    tests L T U K b j μ ν ↔ ∀ f ∈ space L T U K b j,
      expect realOps L μ f = expect realOps L ν f := by
  constructor
  · intro h f hf
    have add (x y z : Vec n ℝ) : expect realOps L x (y+z) =
        expect realOps L x y + expect realOps L x z := by
      unfold expect
      simp only [realOps,Pi.add_apply,mul_add]
      exact sumAdd laws L (fun k => x k*y k) (fun k => x k*z k)
    have smul (v : ℝ) (x y : Vec n ℝ) : expect realOps L x (v • y) =
        v * expect realOps L x y := by
      unfold expect
      simp only [realOps,Pi.smul_apply,smul_eq_mul]
      simp_rw [mul_left_comm _ v]
      exact sumScalar laws L v (fun k => x k*y k)
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨p,a,c,rfl⟩ := bounded_word.mp hf
      exact h p a c
    | zero => simp [expect,realOps]
    | add f g _ _ a c => rw [add,add,a,c]
    | smul v g _ a => rw [smul,smul,a]
  intro h p a c
  exact h _ (Submodule.subset_span (bounded_word.mpr ⟨p,a,c,rfl⟩))
end Kinetic.Layer
