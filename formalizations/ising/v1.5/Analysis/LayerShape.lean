import LayerPair
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} [NeZero n] {i j : Fin n}
structure Frame (i j : Fin n) : Prop where
  a : Arm i
  b : 0 < j.val ∧ 2*j.val ≤ n
  succ : i.val + 1 = j.val
namespace Frame
variable (h : Frame i j)
include h
theorem prev : (i-1).val + 1 = i.val := by
  have hh := h.a.1
  rw [Fin.val_sub_one_of_ne_zero (show i ≠ 0 by intro e; rw [e] at hh; exact Nat.lt_irrefl _ hh)]
  omega
theorem next : i+1 = j := by
  have u := h.succ
  ext
  have a := h.a
  have t : 1 < n := by unfold Arm at a; omega
  rw [Fin.val_add,show ((1:Fin n):ℕ) = 1 from Nat.mod_eq_of_lt t, Nat.mod_eq_of_lt (by omega)]
  exact u
theorem diff : i ≠ j := by
  have := h.succ
  omega
theorem before : i-1 ≠ i := by
  have := h.prev
  omega
theorem before' : i-1 ≠ rev i := by
  have := h.prev
  obtain ⟨p,q⟩ := h.a
  intro e; have t := congrArg Fin.val e
  simp only [rev,if_neg (Nat.ne_of_gt p)] at t
  omega
theorem away : j ≠ i-1 := by
  have := h.succ
  have := h.prev
  omega
theorem away' : j ≠ rev (i-1) := by
  have := h.succ
  have := h.prev
  obtain ⟨p,q⟩ := h.b
  intro e; have t := congrArg Fin.val e
  simp only [rev] at t
  split at t <;> omega
theorem innerOuter : i ≠ rev j := by
  obtain ⟨p,q⟩ := h.a
  obtain ⟨r,s⟩ := h.b
  intro e; have t := congrArg Fin.val e
  simp only [rev,if_neg (Nat.ne_of_gt r)] at t
  omega
theorem outerInner : j ≠ rev i := fun e => h.innerOuter (by simpa using congrArg rev e.symm)
theorem inn (w : Pair → ℝ) : Stable i (rev i) (fun x => w (x (i-1),x j)) := by
  constructor <;> intro x <;> simp [toggle,h.before,h.before',Ne.symm h.diff,h.outerInner]
theorem out (w : Pair → ℝ) : Stable i (rev i) (fun x => w (x (rev (i-1)),x (rev j))) := by
  have ne : rev (i-1) ≠ i := fun e => h.before' (by simpa using (congrArg rev e))
  have ne' : rev (i-1) ≠ rev i := mt rev_inj h.before
  have e : rev j ≠ rev i := mt rev_inj (Ne.symm h.diff)
  constructor <;> intro x <;> simp [toggle,ne,ne',e,Ne.symm (h.innerOuter)]
end Frame
end Kinetic.Layer
