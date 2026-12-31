import SampleWitnesses
noncomputable section
namespace Kinetic.Uniform.Grid
open Ising
set_option maxHeartbeats 600000

theorem positive_diag (b k : ℝ) (nk : k ≠ 0) (a : Letter) (x : State) :
    0 < trueM b k nk (freq a) x x := by
  obtain ⟨p,_,h,_⟩ := design_tail b k nk _ (profile a)
  have f := first_le (h x x) (fun j => mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (coeff_nonneg (by norm_num) _) ((markov_pow p j).1 x x))) 1
  apply lt_of_lt_of_le _ f
  simp [coeff,Real.exp_pos]

theorem same_level_pos (b k : ℝ) (nk : k ≠ 0) (a : Letter) (m : Fin 7)
    {x : State} (t : tally x = m.val) : 0 < likelihood b k nk m [a] m x := by
  have P : Markov (trueM b k nk (freq a)) :=
    sample_stochastic _ _ (profile_sum _ (profile a)).1 _ (by norm_num)
  simp only [likelihood,if_pos t,transfer,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,Matrix.mulVec,dotProduct]
  have z : ∀ y, 0 ≤ trueM b k nk (freq a) x y * terminal m y := by
    intro y
    apply mul_nonneg (P.1 x y)
    simp only [terminal]
    split <;> norm_num
  apply lt_of_lt_of_le _ (Finset.single_le_sum (fun y _ => z y) (Finset.mem_univ x))
  rw [terminal,if_pos t,mul_one]
  exact positive_diag b k nk a x

theorem extreme (b k : ℝ) (nk : k ≠ 0) (e : Bool) (m : Fin 7)
    (dim : (block e m).length = 1) : Closed b k nk e m := by
  let rows : Choice e m := fun _ => ([.A],m)
  refine ⟨rows,fun _ => (menu_iff _ _).mpr ?_,Matrix.mulVec_injective_iff_isUnit.mp ?_⟩
  · simp [rows,List.count_cons]
  intro u v eq
  funext i
  have h := congrFun eq i
  have uniq : ∀ j : Slot e m, j = i := fun j => Fin.ext (by have a:=j.isLt; have b:=i.isLt; omega)
  have eq1 (g : Slot e m → ℝ) : ∑ j, g j = g i := by
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => (hj (uniq j)).elim)
  simp only [Matrix.mulVec,dotProduct,eq1] at h
  exact mul_left_cancel₀ (same_level_pos b k nk .A m (point_spec e m i).2).ne' h

theorem extremes (b k : ℝ) (nk : k ≠ 0) (e : Bool) :
    Closed b k nk e 0 ∧ Closed b k nk e 6 := by
  cases e
  · exact ⟨extreme b k nk _ _ size0,extreme b k nk _ _ size6⟩
  · exact ⟨extreme b k nk _ _ size7,extreme b k nk _ _ size13⟩
end Kinetic.Uniform.Grid
