import SampleMenu
import LayerFinal
noncomputable section
namespace SCV.Structured
open Ising Kinetic Kinetic.Uniform.Grid
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def count (x : X 6) : ℤ :=
  5 + match encode x with
    | 3 => 144
    | 12 => 128
    | 22 => 112
    | 44 => 96
    | _ => 0
def truth (x : X 6) := (count x:ℝ) / 800
def mirrorLaw (x : X 6) := truth (reflect x)
def lifted (x : X 6) := (truth x+mirrorLaw x)/2
def tv (p q : X 6 → ℝ) := (∑ x, |p x - q x|)/2

theorem finite_values : (∑ i : Fin 64, count (decode i)) = 800 ∧
    (∑ i : Fin 64, |count (decode i) - count (reflect (decode i))|) = 960 ∧
    ∀ i : Fin 64, 0 < count (decode i) := by decide +kernel

theorem structured_law : (∀ x, 0 < truth x) ∧ (∑ x, truth x) = 1 ∧
    tv truth mirrorLaw = 3/5 ∧ tv truth lifted = 3/10 := by
  let e := Equiv.ofBijective decode decode_bijective
  obtain ⟨a,b,c⟩ := finite_values
  have p := e.sum_comp count
  have q := e.sum_comp (fun x => |count x-count (reflect x)|)
  have w : (∑ x, (count x:ℝ)) = 800 := by exact_mod_cast p.symm.trans a
  have v : (∑ x, |(count x:ℝ)-(count (reflect x):ℝ)|) = 960 := by exact_mod_cast q.symm.trans b
  have z : tv truth mirrorLaw = 3/5 := by
    simp only [tv,mirrorLaw,truth,← sub_div,abs_div,← Finset.sum_div,v]
    norm_num
  refine ⟨?_,?_,z,?_⟩
  · intro x
    obtain ⟨i,rfl⟩ := decode_bijective.surjective x
    exact div_pos (by exact_mod_cast c i) (by norm_num)
  · simp only [truth,← Finset.sum_div,w]; norm_num
  · have eq (x) : |truth x - lifted x| = |truth x - mirrorLaw x|/2 := by
      rw [show truth x - lifted x = (truth x-mirrorLaw x)/2 by unfold lifted; ring,abs_div]
      norm_num
    unfold tv at z ⊢
    simp only [eq,← Finset.sum_div]
    linarith

theorem minimax (v : X 6 → ℝ) : 3/10 ≤ max (tv truth v) (tv mirrorLaw v) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun x _ =>
    abs_sub_le (truth x) (v x) (mirrorLaw x))
  simp_rw [abs_sub_comm (v _) (mirrorLaw _)] at h
  rw [Finset.sum_add_distrib] at h
  have a : tv truth mirrorLaw ≤ tv truth v + tv mirrorLaw v := by
    unfold tv; linarith
  rw [structured_law.2.2.1] at a
  linarith [le_max_left (tv truth v) (tv mirrorLaw v),le_max_right (tv truth v) (tv mirrorLaw v)]

theorem reflected_mass {n : ℕ} (p : X n → ℝ) :
    mass realOps p = mass realOps (p ∘ reflect) := by
  funext x
  by_cases e : x = reflect x
  · simp only [mass,if_pos e,Function.comp_apply]; exact congrArg p e
  · simp [mass,e,Function.comp_apply,refl_refl,realOps,add_comm]

theorem same_data (r : Rates) (ε τ : ℝ) (he : -1 < ε) (ne : ε ≠ 0) (ht : 0 < τ)
    (L : List (X 6)) (l : StateList L) (K : Mat 6 ℝ) :
    SameHistoryLaw realOps L sensor (sample r (fun _ => 1) τ) (sample r (clock 0 ε) τ)
      K false truth mirrorLaw :=
  (((Layer.main_operational 6 (by decide) r ε τ he ne ht L l).2.1 K).2.2.1 truth mirrorLaw).1.mpr
    (reflected_mass truth)
end SCV.Structured
