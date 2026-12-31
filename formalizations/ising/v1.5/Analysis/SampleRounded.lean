import SampleGrid
noncomputable section
namespace Kinetic.Uniform.Grid
open Ising
open scoped Classical
variable {d : ℝ} {α : Type} [Fintype α] [DecidableEq α]

def weight (j : ℕ) := coeff (51/20) j / trunc (51/20) 33
theorem weight_pos (j : ℕ) : 0 ≤ weight j :=
  div_nonneg (coeff_nonneg (by norm_num) _) (trunc_pos (by decide)).le
theorem weight_sum : ∑ j ∈ Finset.range 33, weight j = 1 := by
  rw [show weight = (fun j => coeff (51/20) j / trunc (51/20) 33) from rfl,← Finset.sum_div]
  exact div_self (trunc_pos (by decide : 0 < 33)).ne'

def blend (d : ℝ) (P : Mat α) : Mat α :=
  Matrix.of fun x y => ∑ j ∈ Finset.range 33, down d (weight j) * power d P j x y

theorem blend_lower (hd : 0 < d) {P : Mat α} (p : Markov P) :
    Lower (Matrix.of (approx P 33)) (blend d P) ((2*(Fintype.card α:ℝ)*32+33)/d) := by
  constructor
  · intro x y
    simp only [blend, Matrix.of_apply]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (down_nonneg hd (weight j)) ((power_lower hd p j).pos x y)
  · intro x y
    simp only [Matrix.of_apply,blend,approx,num, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    have A := mul_le_mul (down_le hd (weight_pos j)) ((power_lower hd p j).le x y)
      ((power_lower hd p j).pos x y) (weight_pos j)
    simpa only [weight,div_mul_eq_mul_div] using A
  intro x
  let e := 2*(Fintype.card α:ℝ)*32/d
  let S := ∑ j ∈ Finset.range 33, down d (weight j)
  have sup : S ≤ 1 := (Finset.sum_le_sum (s:=Finset.range 33)
    (fun j _ => down_le hd (weight_pos j))).trans weight_sum.le
  have inf : 1-S ≤ 33/d := by
    have H := Finset.sum_le_sum (s:=Finset.range 33) (fun j _ => (down_error hd (weight j)).le)
    simpa only [Finset.sum_sub_distrib,weight_sum,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,Nat.cast_ofNat,← mul_div_assoc,mul_one] using H
  simp only [blend, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  apply le_trans (b:=S*(1-e))
  · have a : S*e ≤ e := mul_le_of_le_one_left (by unfold e; positivity) sup
    rw [add_div]
    change 1-(e+33/d) ≤ _
    linarith
  unfold S
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (down_nonneg hd _)
  apply le_trans _ ((power_lower hd p j).mass x)
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ hd.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb : j ≤ 32 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact_mod_cast hb

def transition (d : ℝ) (P : Mat α) := floorM d (blend d P)
def bound (d : ℝ) := 2*delta (51/20) 33 + (2*64*32+33+64)/d

theorem transition_lower (hd : 0 < d) {P : Mat α} (p : Markov P) :
    Lower (Matrix.of (approx P 33)) (transition d P) ((2*(Fintype.card α:ℝ)*32+33+Fintype.card α)/d) := by
  rw [add_div]
  exact (blend_lower hd p).round hd

def trueM (b k : ℝ) (nk : k ≠ 0) (w : Fin 6 → ℝ) :=
  Matrix.of (sample (Kinetics.heat b k nk) w (3/20))
def gridM (d b k : ℝ) (nk : k ≠ 0) (w : Fin 6 → ℝ) :=
  transition d (step (Matrix.of (Q (Kinetics.heat b k nk) w)))

theorem grid_error (hd : 0 < d) (b k : ℝ) (nk : k ≠ 0) (w : Fin 6 → ℝ) (p : Profile w)
    (x : X 6) : (∑ y, |trueM b k nk w x y - gridM d b k nk w x y|) ≤ bound d := by
  obtain ⟨p1,p2,_,h⟩ := design_tail b k nk w p
  let mid := Matrix.of (approx (step (Matrix.of (Q (Kinetics.heat b k nk) w))) 33)
  have m := (transition_lower hd p1).error p2 x
  change (∑ y, |mid x y - gridM d b k nk w x y|) ≤ _ at m
  rw [show Fintype.card (X 6) = 64 by simp [X,Fintype.card_fun],Nat.cast_ofNat] at m
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ)
    (fun y _ => abs_sub_le (trueM b k nk w x y) (mid x y) (gridM d b k nk w x y)))
  rw [Finset.sum_add_distrib]
  exact add_le_add (h x) m

theorem original_bound : bound (10^24) < 4200/(10:ℝ)^24 := numerical

theorem witness_bound : 4*(bound (Sample.D:ℝ) + 1/(Sample.D:ℝ))*(Sample.D:ℝ) < 19372 := by
  norm_num [bound,Sample.D,delta,coeff,Nat.factorial]

end Kinetic.Uniform.Grid
