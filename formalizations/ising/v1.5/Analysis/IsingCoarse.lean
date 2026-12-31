import Spectral
import IsingPaper.Second
import Coarse
import LayerLevels
import Clock
import SpectralGibbs
noncomputable section
namespace Kinetic.Coarse
open Ising Layer
open scoped Classical
variable {n : ℕ} [NeZero n]

def BlockConstant {I : Type} [DecidableEq I] (π : X n → I) (K : Mat n ℝ) :=
  ∀ x y, π x = π y → ∀ v, (∑ z, if π z = v then K x z else 0) =
    ∑ z, if π z = v then K y z else 0

omit [NeZero n] in
theorem magnet (x : X n) : sensor x = 2*(positives x : ℤ) - n := by
  rw [sensor_count]
  simp [reading,countUp,positives,Finset.sum_boole]

theorem wall_energy (r : Rates) (x : X n) :
    energyLog r x = r.b * (sensor x : ℝ) + r.k * ((n:ℝ) - 2*walls x) := by
  have E (i : Fin n) : r.k * s (x i) * s (x (i+1)) =
      r.k * (1 - 2 * (if x (i+1) = x (i+1-1) then (0:ℝ) else 1)) := by
    rw [add_sub_cancel_right]
    cases x i <;> cases x (i+1) <;> norm_num [s]
  have W : (∑ i : Fin n, if x (i+1) = x (i+1-1) then (0:ℝ) else 1) = (walls x:ℝ) := by
    have H := Equiv.sum_comp (Equiv.addRight (1 : Fin n))
      (fun i => if x i = x (i-1) then (0:ℝ) else 1)
    simpa [walls] using H
  have S (i : Fin n) : s (x i) = (Ising.sign (x i) : ℝ) := by
    cases x i <;> norm_num [s,Ising.sign]
  unfold energyLog
  simp_rw [E]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_sub_distrib,
      ← Finset.mul_sum,W]
  simp [sensor,S]

theorem same_energy (r : Rates) (x y : X n) :
    (sensor x, energyLog r x) = (sensor y, energyLog r y) ↔
      (sensor x, walls x) = (sensor y, walls y) := by
  rw [Prod.mk.injEq,Prod.mk.injEq,wall_energy,wall_energy]
  constructor
  · rintro ⟨h,e⟩
    rw [h] at e
    have z := mul_left_cancel₀ r.nk (add_left_cancel e)
    exact ⟨h,by exact_mod_cast (show (walls x:ℝ) = walls y by linarith)⟩
  · rintro ⟨h,e⟩
    rw [h,e]
    exact ⟨rfl,rfl⟩

theorem block_rate (r : Rates) (x : X n) (P : X n → Prop) [DecidablePred P] (h : ¬P x) :
    (∑ z, if P z then Q r (fun _ => 1) x z else 0) =
      ∑ i, if P (toggle i x) then localRate r x i else 0 := by
  have form (y : X n) : (if P y then Q r (fun _ => 1) x y else 0) =
      ∑ i, if y = toggle i x then (if P (toggle i x) then localRate r x i else 0) else 0 := by
    by_cases e : x = y
    · subst y
      simp [h,fun i => (togSelfNe i x).symm]
    rw [Q,if_neg e]
    by_cases hy : P y
    · rw [if_pos hy]
      apply Finset.sum_congr rfl
      intro i _
      rw [changed_iff]
      split
      · rename_i u
        rw [← u,if_pos hy,one_mul]
      · rfl
    · rw [if_neg hy]
      symm
      apply Finset.sum_eq_zero
      intro i _
      split
      · rename_i u
        rw [← u,if_neg hy]
      · rfl
  simp_rw [form]
  rw [Finset.sum_comm]
  simp

theorem down (r : Rates) (x : X n) :
    (∑ z, if sensor z = sensor x - 2 then Q r (fun _ => 1) x z else 0) =
      ∑ i, if x i then localRate r x i else 0 := by
  erw [block_rate r x (fun z => sensor z = sensor x - 2) (by omega)]
  apply Finset.sum_congr rfl
  intro i _
  rw [sensor_toggle]
  cases x i <;> simp [Ising.sign] <;> omega

theorem two_rates (hn : 6 ≤ n) (r : Rates) (a : ℕ) (ha : a = 1 ∨ a = 2) :
    (∑ i : Fin n, if two a i then localRate r (two a) i else 0) =
      2 * r.c (if a = 1 then 0 else -2) := by
  let j : Fin n := ⟨a,by omega⟩
  have e : j ≠ 0 := by rw [Ne,Fin.ext_iff]; simp [j]; omega
  rw [← Finset.sum_subset (Finset.subset_univ ({0,j} : Finset (Fin n))) (by
    intro i _ ne
    have f : two a i = false := by
      simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,Fin.val_zero] at ne
      simpa [two,j] using ne
    simp [f]),Finset.sum_pair e.symm]
  have z : ((0:Fin n)+1).val = 1 := rad_plus hn (i:=0) (by simp; omega)
  have f : (j + 1).val = a + 1 := rad_plus hn (i:=j) (by dsimp [j]; omega)
  simp only [localRate,t,two,rad_minus hn,z,f,Fin.val_zero,show j.val = a from rfl]
  rcases ha with rfl|rfl <;> norm_num [s,show n-1 ≠ 0 by omega,show n-1 ≠ 1 by omega,
    show n-1 ≠ 2 by omega] <;> ring

theorem no_magnet (hn : 6 ≤ n) (b k : ℝ) (nk : k ≠ 0) :
    ¬ BlockConstant (@sensor n) (Q (Kinetics.heat b k nk) (fun _ => 1)) := by
  intro H
  have a := (counts hn).2.2.2.2
  have e : sensor (two (n:=n) 1) = sensor (two (n:=n) 2) := by rw [magnet,magnet,a.1,a.2]
  have h := H _ _ e (sensor (two (n:=n) 1)-2)
  erw [down,e,down,two_rates hn _ 1 (Or.inl rfl),two_rates hn _ 2 (Or.inr rfl)] at h
  norm_num [Kinetics.heat] at h
  apply nk
  exact h

theorem no_joint (hn : 6 ≤ n) (r : Rates) :
    ¬ BlockConstant (fun x : X n => (sensor x, energyLog r x)) (Q r (fun _ => 1)) := by
  intro H
  let x := @run n 1
  let y := @run n 2
  obtain ⟨px,py,wx,wy,_⟩ := counts hn
  have sm : sensor x = sensor y := by unfold x y; rw [magnet,magnet,px,py]
  have se : (sensor x,energyLog r x) = (sensor y,energyLog r y) :=
    (same_energy r x y).mpr (by rw [sm]; unfold x y; rw [wx,wy])
  let t := toggle 0 x
  have sx : sensor t = sensor x - 2 := by
    unfold t
    rw [sensor_toggle]
    simp [Ising.sign,x,run]
  let P (z : X n) := (sensor z,energyLog r z) = (sensor t,energyLog r t)
  have nx : ¬P x := fun h => by have u : sensor x = sensor t := congrArg Prod.fst h; omega
  have ny : ¬P y := fun h => by have u : sensor y = sensor t := congrArg Prod.fst h; omega
  have eq := H x y se (sensor t,energyLog r t)
  change (∑ z, if P z then Q r (fun _ => 1) x z else 0) =
      (∑ z, if P z then Q r (fun _ => 1) y z else 0) at eq
  erw [block_rate r x P nx,block_rate r y P ny] at eq
  have a : 0 < (∑ i, if P (toggle i x) then localRate r x i else 0) := by
    apply Finset.sum_pos'
    · intro i _
      split
      · exact (local_pos r _ _).le
      · exact le_rfl
    · exact ⟨0, Finset.mem_univ _,by rw [if_pos (show P (toggle 0 x) from rfl)]; exact local_pos r _ _⟩
  have z : (∑ i, if P (toggle i y) then localRate r y i else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply if_neg
    intro h
    obtain ⟨s',w'⟩ := Prod.mk.inj ((same_energy r _ _).mp h)
    have pl : y i = true := by
      rw [sensor_toggle] at s'
      cases v : y i
      · simp [v,Ising.sign] at s'; omega
      · rfl
    exact (lose hn).2 i pl (w'.trans (lose hn).1)
  exact (ne_of_gt a) (eq.trans z)
end Kinetic.Coarse
