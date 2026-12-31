import LayerTVSeries
import SpectralLaws
noncomputable section
namespace Kinetic.Layer.TV
open Ising
open scoped Classical
variable {n : ℕ} [NeZero n] {x y : X n} {i j : Fin n}

def avg (r : Rates) (f : F n) (x : X n) (i : Fin n) :=
  localRate r x i * f (toggle i x) + (1-localRate r x i)*f x

theorem localLip (b k : ℝ) (nk : k ≠ 0) (e : x i = y j) :
    |localRate (Kinetics.heat b k nk) x i - localRate (Kinetics.heat b k nk) y j| ≤ 2*|k| := by
  let u := s (x i) * (b+k*t (x (i-1),x (i+1)))
  let v := s (y j) * (b+k*t (y (j-1),y (j+1)))
  have eq (z : X n) (a : Fin n) : localRate (Kinetics.heat b k nk) z a =
      logistic (s (z a) * (b+k*t (z (a-1),z (a+1)))) := by
    cases ea : z a <;> simp [localRate,Kinetics.heat,ea,logistic,s] <;> ring
  rw [eq,eq]
  have bd (p : Pair) : |t p| ≤ 2 := by
    rcases p with ⟨a,c⟩; cases a <;> cases c <;> norm_num [t,s]
  have dist : |u-v| ≤ 4*|k| := by
    unfold u v
    rw [e,← mul_sub,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_mul,
      show |s (y j)| = 1 by cases y j <;> norm_num [s],one_mul,mul_comm 4]
    have hd := abs_sub (t (x (i-1),x (i+1))) (t (y (j-1),y (j+1)))
    exact mul_le_mul_of_nonneg_left (hd.trans (by linarith [bd (x (i-1),x (i+1)), bd (y (j-1),y (j+1))])) (abs_nonneg _)
  have both (a c : ℝ) (le : a-c ≤ 4*|k|) : logistic c - logistic a ≤ 2*|k| := by
    rcases le_total c a with h|h
    · linarith [log_lip h]
    have p : logistic c ≤ logistic a := by
      unfold logistic; rw [← one_div,← one_div]; exact one_div_le_one_div_of_le (add_pos one_pos (Real.exp_pos _))
        (add_le_add_left (Real.exp_le_exp.mpr (by linarith : 2*a ≤ 2*c)) 1)
    linarith [abs_nonneg k]
  exact abs_sub_le_iff.mpr ⟨both v u (by linarith [(abs_le.mp dist).1]),both u v (abs_le.mp dist).2⟩

theorem rateBound (b k : ℝ) (nk : k ≠ 0) (x : X n) (i : Fin n) :
    localRate (Kinetics.heat b k nk) x i ≤ 1 := by
  unfold localRate
  split <;> exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.exp_pos _).le)

theorem shifted (r : Rates) (τ : ℝ) (w : Fin n → ℝ) (f : F n) (x : X n) :
    (τ • Matrix.of (Q r w) + Matrix.diagonal (fun _ => ∑ i, τ*w i) :
      Matrix (X n) (X n) ℝ).mulVec f x = ∑ i,τ*w i * avg r f x i := by
  have form (y : X n) : Q r w x y = (∑ i, if y = toggle i x then w i * localRate r x i else 0)
      - (if x = y then ∑ i, w i * localRate r x i else 0) := by
    by_cases h : x = y
    · subst y
      simp [Q,fun i => (togSelfNe i x).symm]
    simp [Q,h,changes_iff]
  simp only [Matrix.mulVec,dotProduct,Matrix.add_apply,Matrix.smul_apply,Matrix.of_apply,
    smul_eq_mul,form,Matrix.diagonal,add_mul,mul_sub,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [mul_ite,ite_mul,Finset.mul_sum,Finset.sum_mul]
  simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold avg; ring
end Kinetic.Layer.TV
