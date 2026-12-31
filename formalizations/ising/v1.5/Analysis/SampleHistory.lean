import SampleRounded
noncomputable section
namespace Kinetic.Uniform.Grid
open Ising
open scoped Classical
variable {d : ℝ} {α : Type} [Fintype α]

def Box (u : α → ℝ) := ∀ x, 0 ≤ u x ∧ u x ≤ 1

theorem box_action {P : Mat α} (pos : ∀ x y, 0 ≤ P x y) (mass : ∀ x, ∑ y, P x y ≤ 1)
    {u : α → ℝ} (bu : Box u) : Box (P.mulVec u) := by
  intro x
  constructor
  · exact Finset.sum_nonneg fun y _ => mul_nonneg (pos x y) (bu y).1
  exact (Finset.sum_le_sum (s:=Finset.univ)
    (fun y _ => mul_le_of_le_one_right (pos x y) (bu y).2)).trans (mass x)

theorem contract {P : Mat α} (p : Markov P)
    {u v : α → ℝ} {e : ℝ} (h : ∀ y, |u y-v y| ≤ e) (x : α) :
    |P.mulVec u x - P.mulVec v x| ≤ e := by
  simp only [Matrix.mulVec,dotProduct,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have cmp (y : α) : |P x y * u y - P x y * v y| ≤ P x y * e := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (p.1 x y)]
    exact mul_le_mul_of_nonneg_left (h y) (p.1 x y)
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun y _ => cmp y)).trans
  rw [←Finset.sum_mul,p.2,one_mul]

theorem row_action (P Q : Mat α) {v : α → ℝ} (bv : Box v) (x : α) :
    |P.mulVec v x - Q.mulVec v x| ≤ ∑ y, |P x y - Q x y| := by
  simp only [Matrix.mulVec,dotProduct,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro y _
  rw [←sub_mul,abs_mul,abs_of_nonneg (bv y).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (bv y).2

theorem one_step (hd : 0 < d) {P Q : Mat α} (p : Markov P)
    (pos : ∀ x y, 0 ≤ Q x y) (mass : ∀ x, ∑ y, Q x y ≤ 1)
    {z : ℝ} (row : ∀ x, (∑ y, |P x y-Q x y|) ≤ z)
    {u v : α → ℝ} (bv : Box v) {e : ℝ} (h : ∀ y, |u y-v y| ≤ e)
    (mask : α → Prop) : 
    Box (fun x => if mask x then down d (Q.mulVec v x) else 0) ∧
    ∀ x, |(if mask x then P.mulVec u x else 0) -
      (if mask x then down d (Q.mulVec v x) else 0)| ≤ e+(z+1/d) := by
  have m := box_action pos mass bv
  constructor
  · intro x
    simp only
    split
    · exact ⟨down_nonneg hd _,(down_le hd (m x).1).trans (m x).2⟩
    exact ⟨le_rfl,zero_le_one⟩
  intro x
  have t := (abs_sub_le (P.mulVec u x) (P.mulVec v x) (Q.mulVec v x)).trans
    (add_le_add (contract p h x) ((row_action P Q bv x).trans (row x)))
  have a : |Q.mulVec v x - down d (Q.mulVec v x)| ≤ 1/d := by
    rw [abs_of_nonneg (sub_nonneg.mpr (down_le hd (m x).1))]
    exact (down_error hd _).le
  have s := (abs_sub_le (P.mulVec u x) (Q.mulVec v x) (down d (Q.mulVec v x))).trans
    (add_le_add t a)
  rw [add_assoc] at s
  split
  · exact s
  simpa only [sub_self,abs_zero] using (show |(0:ℝ)-0| ≤ e+(z+1/d) by
    rw [sub_self,abs_zero]; exact (abs_nonneg _).trans s)

inductive Letter | A | B | C deriving DecidableEq, Repr
def freq : Letter → Fin 6 → ℝ
  | .A => fun _ => 1
  | .B => clock 0 11
  | .C => clock 1 11

theorem profile (a : Letter) : Profile (freq a) := by
  cases a <;> simp [Profile,freq]

abbrev FilterStep := Letter × (X 6 → Prop)
def history (b k : ℝ) (nk : k ≠ 0) (u : X 6 → ℝ) : List FilterStep → X 6 → ℝ
  | [], x => u x
  | (a,f)::w, x => if f x then (trueM b k nk (freq a)).mulVec (history b k nk u w) x else 0

def rounded (d b k : ℝ) (nk : k ≠ 0) (u : X 6 → ℝ) : List FilterStep → X 6 → ℝ
  | [], x => u x
  | (a,f)::w, x => if f x then
      down d ((gridM d b k nk (freq a)).mulVec (rounded d b k nk u w) x) else 0

theorem history_error (hd : 0 < d) (b k : ℝ) (nk : k ≠ 0)
    {u : X 6 → ℝ} (bu : Box u) (w : List FilterStep) :
    Box (rounded d b k nk u w) ∧ ∀ x,
      |history b k nk u w x - rounded d b k nk u w x| ≤ w.length*(bound d+1/d) := by
  induction w with
  | nil => exact ⟨bu,by intro x; simp [history,rounded]⟩
  | cons a w ih =>
    obtain ⟨a,f⟩ := a
    have hu := profile a
    obtain ⟨p1,p2,_,_⟩ := design_tail b k nk (freq a) hu
    have gl := transition_lower hd p1
    have p : Markov (trueM b k nk (freq a)) :=
      sample_stochastic _ _ (profile_sum _ hu).1 _ (by norm_num)
    have t := one_step hd p gl.pos (gl.upper p2)
      (grid_error hd b k nk _ hu) ih.1 ih.2 f
    simpa only [history,rounded,List.length_cons,Nat.cast_succ,add_mul,one_mul,gridM] using t

theorem bound_nn (hd : 0 < d) : 0 ≤ bound d + 1/d := by
  have e : 0 ≤ delta (51/20) 33 := by
    unfold delta
    exact div_nonneg (coeff_nonneg (by norm_num) _) (by norm_num)
  unfold bound
  positivity

theorem scaled_error (b k : ℝ) (nk : k ≠ 0) {u : X 6 → ℝ} (bu : Box u)
    (w : List FilterStep) (len : w.length ≤ 4) (x : X 6) :
    |(Sample.D:ℝ) * history b k nk u w x -
     (Sample.D:ℝ) * rounded Sample.D b k nk u w x| < 19372 := by
  have hd : 0 < (Sample.D:ℝ) := by norm_num [Sample.D]
  have e := (history_error hd b k nk bu w).2 x
  have l : (w.length : ℝ) ≤ 4 := by exact_mod_cast len
  rw [←mul_sub,abs_mul,abs_of_pos hd,mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (e.trans (mul_le_mul_of_nonneg_right l (bound_nn hd))) hd.le) witness_bound

end Kinetic.Uniform.Grid
