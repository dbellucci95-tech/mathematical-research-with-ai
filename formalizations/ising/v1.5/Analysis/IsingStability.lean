import LayerTVSemigroup
noncomputable section
namespace Kinetic.Layer.TV
open Ising
open scoped Classical
variable {n : ℕ}
set_option maxHeartbeats 800000
def Gen (A : MatR n) := (∀ i j, i ≠ j → 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = 0

def shift (A : MatR n) (d : ℝ) := A + Matrix.diagonal (fun _ => d)

theorem shift_exp (A : MatR n) (d : ℝ) (f : F n) (x : X n) :
    (NormedSpace.exp ℝ (shift A d)).mulVec f x =
      Real.exp d * (NormedSpace.exp ℝ A).mulVec f x := by
  have co : Commute A (Matrix.diagonal (fun _ => d)) := by
    apply Matrix.ext
    intro x y
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]
  unfold shift
  rw [Matrix.exp_add_of_commute ℝ _ _ co,Matrix.exp_diagonal]
  simp only [Matrix.mulVec,dotProduct,Matrix.mul_diagonal,Pi.coe_exp,
      ← Real.exp_eq_exp_ℝ,Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem shift_row {A : MatR n} (g : Gen A) {d : ℝ} (hd : (∑ i, |A i i|) ≤ d) (x : X n) :
    (∀ y, 0 ≤ shift A d x y) ∧ (∑ y, shift A d x y) = d := by
  constructor
  · intro y
    by_cases h : x = y
    · subst y
      have e : - A x x ≤ d := (neg_le_abs _).trans ((Finset.single_le_sum (f:=fun i => |A i i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ _)).trans hd)
      simp [shift]; linarith
    simp [shift,Matrix.diagonal,h,g.1 x y h]
  · simp [shift,Matrix.diagonal,Finset.sum_add_distrib,g.2 x]

theorem test_row {A B : MatR n} (a : Gen A) (b : Gen B) (δ : ℝ)
    (diff : ∀ i, ∑ j, |A i j - B i j| ≤ δ) (f : F n) (hf : ∀ i, |f i| ≤ 1) (x : X n) :
    (NormedSpace.exp ℝ A).mulVec f x - (NormedSpace.exp ℝ B).mulVec f x ≤ δ := by
  let d := 1 + (∑ i, |A i i|) + (∑ i, |B i i|)
  have hp : 0 < d := by unfold d; positivity
  let U := shift A d
  let V := shift B d
  have g : ∀ x, (∀ y, 0 ≤ U x y) ∧ (∑ y, U x y) = d := shift_row a (by
    unfold d; have h : 0 ≤ ∑ i, |B i i| := by positivity
    linarith)
  have h : ∀ x, (∀ y, 0 ≤ V x y) ∧ (∑ y, V x y) = d := shift_row b (by
    unfold d; have h : 0 ≤ ∑ i, |A i i| := by positivity
    linarith)
  have iter (m : ℕ) (i : X n) : |(V^m).mulVec f i| ≤ d^m ∧
      ((U^m).mulVec f i - (V^m).mulVec f i) * d ≤ (d^m*m)*δ := by
    induction m generalizing i with
    | zero => simp [hf i]
    | succ m ih =>
      rw [pow_succ',pow_succ' U,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
      constructor
      · simp only [Matrix.mulVec,dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine le_trans (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ?_ :
          ∀ j ∈ Finset.univ, |V i j * ((V^m).mulVec f j)| ≤ V i j * d^m)) ?_
        · rw [abs_mul,abs_of_nonneg ((h i).1 j)]
          exact mul_le_mul_of_nonneg_left (ih j).1 ((h i).1 j)
        · rw [← Finset.sum_mul,(h i).2,pow_succ']
      · change ((∑ j, U i j * (U^m).mulVec f j) - ∑ j, V i j * (V^m).mulVec f j) * d ≤ _
        rw [← Finset.sum_sub_distrib,Finset.sum_mul]
        have e (j : X n) : (U i j * (U^m).mulVec f j - V i j * (V^m).mulVec f j) * d ≤
            U i j * (d^m*m*δ) + |A i j-B i j| *(d^m*d) := by
          have p := mul_le_mul_of_nonneg_left (ih j).2 ((g i).1 j)
          have v := (le_abs_self ((A i j-B i j)*(V^m).mulVec f j)).trans
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ih j).1 (abs_nonneg _) :
              |(A i j-B i j)*(V^m).mulVec f j| ≤ |A i j-B i j| *d^m)
          have u : U i j - V i j = A i j-B i j := by simp [U,V,shift]
          rw [← u] at v ⊢
          linarith [mul_le_mul_of_nonneg_right v hp.le]
        refine (Finset.sum_le_sum fun j _ => e j).trans ?_
        rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,(g i).2,pow_succ]
        push_cast
        linarith [mul_le_mul_of_nonneg_right (diff i) (show 0 ≤ d^m*d by positivity)]
  have q := hasSum_le (fun (m : ℕ) => show ((m.factorial : ℝ)⁻¹ * (U^m).mulVec f x -
      (m.factorial : ℝ)⁻¹ * (V^m).mulVec f x)*d ≤ (m.factorial : ℝ)⁻¹ * d^m*m*δ from by
    rw [← mul_sub,mul_assoc]
    convert mul_le_mul_of_nonneg_left (iter m x).2 (by positivity : 0 ≤ (m.factorial : ℝ)⁻¹) using 1
    ring) (((series U f x).sub (series V f x)).mul_right d) ((moment d).mul_right δ)
  unfold U V at q
  rw [shift_exp,shift_exp,← mul_sub,mul_right_comm (Real.exp d) _ d] at q
  exact le_of_mul_le_mul_left q (mul_pos (Real.exp_pos _) hp)

theorem generator_stability {A B : MatR n} (a : Gen A) (b : Gen B) (δ τ : ℝ) (ht : 0 ≤ τ)
    (diff : ∀ i, ∑ j, |A i j - B i j| ≤ δ) (i : X n) :
    ∑ j, |NormedSpace.exp ℝ (τ • A) i j - NormedSpace.exp ℝ (τ • B) i j| ≤ τ*δ := by
  have cl {C : MatR n} (c : Gen C) : Gen (τ • C) := by
    constructor
    · exact fun x y h => mul_nonneg ht (c.1 x y h)
    intro x
    simp [← Finset.mul_sum,c.2 x]
  have e (x : X n) : ∑ j, |(τ • A) x j - (τ • B) x j| ≤ τ*δ := by
    simpa [← mul_sub,abs_mul,abs_of_nonneg ht,Finset.mul_sum] using mul_le_mul_of_nonneg_left (diff x) ht
  let f : F n := fun j => if NormedSpace.exp ℝ (τ • B) i j ≤ NormedSpace.exp ℝ (τ • A) i j then 1 else -1
  have r := test_row (cl a) (cl b) _ e f (by intro j; unfold f; split <;> simp) i
  simp only [Matrix.mulVec,dotProduct,← Finset.sum_sub_distrib] at r
  refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) r
  rw [← sub_mul]
  unfold f
  split
  · rw [abs_of_nonneg (by linarith),mul_one]
  · rw [abs_of_nonpos (by linarith),mul_neg_one]
end Kinetic.Layer.TV
