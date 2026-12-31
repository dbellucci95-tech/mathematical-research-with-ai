import IsingCoarse
import IsingPaper.Quotient
noncomputable section
namespace Kinetic.Coarse
open Ising
open scoped Classical
variable {n : ℕ} [NeZero n]

theorem sampled_obstruction (hn : 6 ≤ n) (r : Rates) (τ : ℝ) (ht : 0 < τ)
    {I : Type} [DecidableEq I] (π : X n → I)
    (fails : ¬BlockConstant π (Q r (fun _ => 1))) (L : List (X n)) (hl : StateList L) :
    ¬Preserves realOps L (sample r (fun _ => 1) τ) (ConstOn (fun i j => π i = π j)) := by
  intro P
  let E := fun i j => π i = π j
  have B : Preserves realOps L (Q r (fun _ => 1)) (ConstOn E) := by
    apply single_target n hn r _ τ ht L hl _ (presClosed laws _ (constSpace _ E)) _ P
    intro f hf
    change ConstOn E (act realOps L (diagonal realOps (fun _ => realOps.u)) f)
    simpa only [actDiag realOps hl,realOps.um] using hf
  apply fails
  intro x y e v
  let f : X n → ℝ := fun z => if π z = v then 1 else 0
  have hf : ConstOn E f := by
    intro i j h
    change π i = π j at h
    simp [f,h]
  have z := B f hf x y e
  simp only [act,sum_eq_Finset L hl] at z
  simpa only [realOps,f,mul_ite,mul_one,mul_zero] using z

theorem magnet_sample (hn : 6 ≤ n) (b k : ℝ) (nk : k ≠ 0)
    (τ : ℝ) (ht : 0 < τ) (L : List (X n)) (hl : StateList L) :
    ¬Preserves realOps L (sample (Kinetics.heat b k nk) (fun _ => 1) τ)
      (ConstOn (fun i j => sensor i = sensor j)) :=
  sampled_obstruction hn _ τ ht sensor (no_magnet hn b k nk) L hl

theorem joint_sample (hn : 6 ≤ n) (r : Rates)
    (τ : ℝ) (ht : 0 < τ) (L : List (X n)) (hl : StateList L) :
    ¬Preserves realOps L (sample r (fun _ => 1) τ)
      (ConstOn (fun i j => (sensor i,energyLog r i) = (sensor j,energyLog r j))) :=
  sampled_obstruction hn _ τ ht _ (no_joint hn r) L hl
end Kinetic.Coarse
