import SpectralMarkov
import LayerLaws
noncomputable section
namespace Kinetic
open Ising
set_option maxHeartbeats 600000
theorem quadratic_entry {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ)
    (i j : α) (ne : i ≠ j) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |NormedSpace.exp ℝ (t • A) i j - t * A i j| ≤ C * t^2 := by
  let B : Matrix α α ℝ := Matrix.of fun x y => |A x y|
  have maj (k : ℕ) (x y : α) : |(A^k) x y| ≤ (B^k) x y := by
    induction k generalizing y with
    | zero => simp [Matrix.one_apply]; split <;> simp
    | succ k ih =>
      rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (ih z) (abs_nonneg _)
  have tail (M : Matrix α α ℝ) :
      HasSum (fun k : ℕ => (((k+2).factorial : ℝ)⁻¹ * (M^(k+2)) i j))
        (NormedSpace.exp ℝ M i j - M i j) := by
    simpa [Finset.sum_range_succ,Matrix.one_apply,ne] using (hasSum_nat_add_iff' 2).mpr (exp_entry M i j)
  refine ⟨NormedSpace.exp ℝ B i j - B i j,?_⟩
  intro t ht ht'
  have H := tail (t • A)
  have G := (tail B).mul_right (t^2)
  have L (k : ℕ) :
      |((k+2).factorial : ℝ)⁻¹ * ((t • A)^(k+2)) i j| ≤
        ((k+2).factorial : ℝ)⁻¹ * (B^(k+2)) i j * t^2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((k+2).factorial : ℝ)⁻¹),
      mul_assoc,smul_pow,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (pow_nonneg ht _),mul_comm (t^_)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (maj _ _ _) (pow_le_pow_of_le_one ht ht' (by omega))
      (pow_nonneg ht _) ((abs_nonneg _).trans (maj _ _ _))) (by positivity)
  have e := hasSum_le (fun k => (le_abs_self _).trans (L k)) H G
  have f := hasSum_le (fun k => (neg_le_abs _).trans (L k)) H.neg G
  exact abs_le.mpr ⟨neg_le.mp f,e⟩

def single6 (i : Fin 6) : X 6 := fun j => decide (j = i)
def minus6 : X 6 := fun _ => false
theorem single6_rate (r : Rates) (w : Fin 6 → ℝ) (i : Fin 6) :
    Q r w (single6 i) minus6 = w i * r.c (-2) := by
  have ne : single6 i ≠ minus6 := fun h => by simpa [single6,minus6] using congrFun h i
  have cg : changes (single6 i) minus6 i :=
    ⟨by simp [single6,minus6],fun j h => by simp [single6,minus6,h]⟩
  have f : ∀ i : Fin 6, i-1 ≠ i ∧ i+1 ≠ i := by decide
  unfold Q
  rw [if_neg ne,Finset.sum_eq_single i,if_pos cg]
  · simp [localRate,single6,(f i).1,(f i).2,t,s]; ring_nf; simp
  · intro j _ hj
    exact if_neg fun h => h.1 (by simp [single6,minus6,hj])
  · simp

theorem mirror_endpoint (r : Rates) :
    ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      |sample r (clock 1 11) u (single6 1) minus6 - sample r (clock 1 11) u (single6 5) minus6 -
        11*u*r.c (-2)| ≤ C * u^2 := by
  let A := Matrix.of (Q r (clock (1 : Fin 6) 11))
  have ne (i : Fin 6) : single6 i ≠ minus6 := fun h => by simpa [single6,minus6] using congrFun h i
  obtain ⟨C,c⟩ := quadratic_entry A _ _ (ne 1)
  obtain ⟨D,d⟩ := quadratic_entry A _ _ (ne 5)
  refine ⟨C+D,fun u hu hu' => ?_⟩
  have e := c u hu hu'
  have f := d u hu hu'
  simp only [A, Matrix.of_apply,single6_rate] at e f
  norm_num [clock,show (5:Fin 6) ≠ 1 by decide] at e f
  simp [sample,abs_le,add_mul]
  rw [abs_le] at e f
  constructor <;> linarith

theorem barrier_nonconstant (b k : ℝ) (nk : k ≠ 0) (a γ : ℝ) (ha : 0 < a) (hγ : 0 < γ) :
    ¬ Constant (Kinetics.barrier b k nk a γ ha hγ) := by
  let r := Kinetics.barrier b k nk a γ ha hγ
  have P (x y : ℝ) (h : prod r x = prod r y) : (b+k*x)^2 = (b+k*y)^2 := by
    simp only [prod,r,Kinetics.barrier] at h
    rw [mul_mul_mul_comm,mul_mul_mul_comm a (Real.exp (-γ * (1+(b+k*y)/(2*γ))^2)),
      ← Real.exp_add,← Real.exp_add] at h
    have d := Real.exp_injective (mul_left_cancel₀ (mul_pos ha ha).ne' h)
    field_simp [hγ.ne'] at d
    apply mul_left_cancel₀ (by positivity : 8 * γ ^ 3 ≠ 0)
    linear_combination -d
  rintro ⟨x,y⟩
  have L := P _ _ x
  have U := P _ _ y
  exact nk (by nlinarith [sq_nonneg k])
end Kinetic
