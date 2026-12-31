import Radial
import SpectralLaws
noncomputable section
namespace Kinetic.Coarse
open Ising Layer
open scoped Classical
variable {n : ℕ} [NeZero n]
def walls (x : X n) : ℕ := ∑ i, if x i = x (i-1) then 0 else 1
def run (a : ℕ) (i : Fin n) : Bool := decide (i.val < 5 ∧ i.val ≠ a)
theorem cast_val (hn : 6 ≤ n) (i : Fin 6) : (i.castLE hn).val = i.val := rfl
def stretch (q : ℕ → Bool) (i : Fin n) := q i.val
def two (a : ℕ) (i : Fin n) : Bool := decide (i.val = 0 ∨ i.val = a)
theorem six {B : Type} [AddCommMonoid B] (hn : 6 ≤ n) (f : Fin n → B)
    (b : ∀ i, 6 ≤ i.val → f i = 0) : ∑ i, f i = ∑ k : Fin 6, f (k.castLE hn) := by
  let e : Fin 6 ↪ Fin n := ⟨fun i => i.castLE hn, fun i j h => Fin.ext (congrArg (fun x : Fin n => x.val) h)⟩
  change ∑ i, f i = ∑ k : Fin 6, f (e k)
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ ne
  apply b
  by_contra! h
  exact ne (Finset.mem_map.mpr ⟨⟨i.val,h⟩,Finset.mem_univ _,rfl⟩)
theorem wall_six (hn : 6 ≤ n) (x : X n) (a : ∀ i, 5 ≤ i.val → x i = false) :
    walls x = ∑ k : Fin 6, if x (k.castLE hn) =
      (if k.val = 0 then false else x ((k-1).castLE hn)) then 0 else 1 := by
  rw [walls,six hn]
  · apply Finset.sum_congr rfl
    intro k _
    by_cases v : k.val=0
    · rw [if_pos v,a (k.castLE hn - 1) (by rw [rad_minus hn];simp [v];omega)]
    have t : k.castLE hn-1 = (k-1).castLE hn := by
      apply Fin.ext
      rw [rad_minus hn,cast_val,cast_val,rad_minus (by decide : 6 ≤ 6),if_neg v,if_neg v]
    rw [t,if_neg v]
  intro i h
  have p := a i (by omega)
  have q := a (i-1) (by rw [rad_minus hn];split <;> omega)
  simp [p,q]
def positives (x : X n) : ℕ := ∑ i, if x i then 1 else 0
theorem counts (hn : 6 ≤ n) : positives (run (n:=n) 1) = 4 ∧ positives (run (n:=n) 2) = 4 ∧
    walls (run (n:=n) 1) = 4 ∧ walls (run (n:=n) 2) = 4 ∧ positives (two (n:=n) 1) = 2 ∧
    positives (two (n:=n) 2) = 2 := by
  have b (a : ℕ) (i : Fin n) (h : 5 ≤ i.val) : run a i = false := by simp [run,not_lt.mpr h]
  rw [wall_six hn _ (b 1),wall_six hn _ (b 2)]
  unfold positives
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try rw [six hn]
  all_goals try intro i e; simp [run,two,show ¬i.val<5 by omega,show i.val≠0 by omega,show i.val≠1 by omega,show i.val≠2 by omega]
  all_goals simp only [run,two,cast_val]; exact of_decide_eq_true rfl
theorem lose (hn : 6 ≤ n) : walls (toggle (0:Fin n) (run 1)) = 2 ∧
    ∀ i : Fin n, run 2 i = true → walls (toggle i (run 2)) ≠ 2 := by
  have b (a : ℕ) (i : Fin n) (le : i.val < 5) (k : Fin n) (h : 5 ≤ k.val) :
      toggle i (run a) k = false := by simp [toggle,run,show k≠i by omega,not_lt.mpr h]
  constructor
  · rw [wall_six hn _ (b 1 0 (by simp))]
    simp only [toggle,Fin.ext_iff,run,cast_val,Fin.val_zero]
    exact of_decide_eq_true rfl
  intro i hi
  simp [run] at hi
  rw [wall_six hn _ (b 2 i hi.1)]
  simp only [toggle,Fin.ext_iff,run,cast_val]
  have lt := hi.1
  have ne := hi.2
  have q : i.val = 0 ∨ i.val = 1 ∨ i.val = 3 ∨ i.val = 4 := by omega
  rcases q with h|h|h|h <;> simp only [h] <;> exact of_decide_eq_true rfl
