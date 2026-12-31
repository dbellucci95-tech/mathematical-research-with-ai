import VIModel
import VIBound

noncomputable section
namespace AuxBound
open Finset Ising Kinetic Kinetic.Layer.TV Kinetic.Uniform Kinetic.Uniform.Grid
open Kinetic.Uniform.Grid.Fast.VI SCV.Stat.Calibration
set_option maxHeartbeats 1300000

def revisedG (b k : ℝ) (nk : k ≠ 0) (a : Letter) : MatR 6 :=
  Matrix.of (Q (Kinetics.heat b k nk) (freq a))

theorem revised_gen (b k : ℝ) (nk : k ≠ 0) (a : Letter) :
    Gen (revisedG b k nk a) := by
  refine ⟨?_,q_row_zero _ _⟩
  intro i j ne
  change 0 ≤ Q _ _ i j
  rw [Q,if_neg ne]
  refine sum_nonneg fun l _ => ?_
  split
  · exact mul_nonneg ((profile_sum _ (profile a)).1 l) (local_pos _ _ _).le
  · exact le_rfl

theorem tally_lt (x : X 6) : tally x < 7 := by
  obtain ⟨i,rfl⟩ := decode_bijective.surjective x
  exact (show ∀ i : Fin 64, tally (decode i) < 7 by decide +kernel) i

def counter (x : X 6) : Fin 7 := ⟨tally x,tally_lt x⟩

theorem counter_iff (x : X 6) (i : Fin 7) : counter x = i ↔ tally x = i.val :=
  Fin.ext_iff

/-- All 79 protocols with the initial and final count as outputs, and one
deterministic preparation for each configuration. -/
def fullB (H : Letter → MatR 6) := endpointL H (3/20) fullWord counter decode

theorem endpoint_eq (b k : ℝ) (nk : k ≠ 0) :
    fullA b k nk = fullB (revisedG b k nk) := by
  funext w i y
  simp only [fullA,fullB,likelihood,transfer,endpointL,terminal,counter_iff]
  rfl

theorem op_bound (b k : ℝ) (nk : k ≠ 0) (H : Letter → MatR 6) (h : ∀ a, Gen (H a))
    (δ : ℝ) (p : 0 ≤ δ)
    (diff : ∀ a x, ∑ y, |revisedG b k nk a x y - H a x y| ≤ δ) :
    op (fullA b k nk - fullB H) ≤ 48/10 * δ := by
  have E := endpoint_bound _ _ (revised_gen b k nk) h (3/20) δ (by norm_num) p diff
    fullWord (fun w => ((menu_iff _ _).mp (fullWord_mem w)).2.1) counter decode
  rw [endpoint_eq]
  refine E.trans ?_
  rw [Fintype.card_fin,show (↑(64:ℕ) : ℝ) = 8^2 by norm_num,
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 8)]
  exact le_of_eq (by ring)

theorem perturb (b k : ℝ) (nk : k ≠ 0)
    (floor : ∀ v : Fin 64 → ℝ, (∑ i, v i^2) = 1 → 20395/10000000 ≤ output (fullA b k nk) v)
    (H : Letter → MatR 6) (h : ∀ a, Gen (H a)) (δ : ℝ)
    (p : 0 ≤ δ) (small : δ ≤ 424/1000000)
    (diff : ∀ a x, ∑ y, |revisedG b k nk a x y - H a x y| ≤ δ)
    (v : Fin 64 → ℝ) (kernel : ∀ w y, ∑ d, fullB H w d y * v d = 0) : v = 0 :=
  rank_stability _ _ _ floor ((op_bound b k nk H h δ p diff).trans_lt
    (by linarith only [small])) v kernel


theorem root_add {I : Type} [Fintype I] (x y : I → ℝ) :
    Real.sqrt (∑ i, (x i + y i)^2) ≤
      Real.sqrt (∑ i, x i ^ 2) + Real.sqrt (∑ i, y i ^ 2) := by
  apply (Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_⟩)
  have ex := Real.sq_sqrt (sum_nonneg (s:=univ) (fun i _ => sq_nonneg (x i)))
  have ey := Real.sq_sqrt (sum_nonneg (s:=univ) (fun i _ => sq_nonneg (y i)))
  have hs : ∑ i, (x i + y i)^2 = (∑ i, x i^2) + 2 * (∑ i, x i * y i) + (∑ i, y i^2) := by
    simp only [add_sq,mul_assoc,sum_add_distrib,←mul_sum]
  nlinarith only [ex,ey,hs,Real.sum_mul_le_sqrt_mul_sqrt univ x y]

theorem output_add {W D Y : Type} [Fintype W] [Fintype D] [Fintype Y]
    (A B : W → D → Y → ℝ) (v : D → ℝ) :
    output (A+B) v ≤ output A v + output B v := by
  have h := root_add (fun p : W × Y => ∑ i, A p.1 i p.2 * v i)
      (fun p : W × Y => ∑ i, B p.1 i p.2 * v i)
  simp only [Fintype.sum_prod_type] at h
  simp only [output,Pi.add_apply,add_mul,sum_add_distrib]
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
    Real.sqrt_div (by positivity), ← add_div]
  exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

theorem perturbed_floor (b k : ℝ) (nk : k ≠ 0)
    (floor : ∀ v : Fin 64 → ℝ, (∑ i, v i^2) = 1 → 20395/10000000 ≤ output (fullA b k nk) v)
    (H : Letter → MatR 6) (h : ∀ a, Gen (H a)) (δ : ℝ)
    (p : 0 ≤ δ) (small : δ ≤ 424/1000000)
    (diff : ∀ a x, ∑ y, |revisedG b k nk a x y - H a x y| ≤ δ)
    (v : Fin 64 → ℝ) (hv : (∑ i, v i ^ 2) = 1) :
    43/10000000 ≤ output (fullB H) v := by
  have h1 := output_add (fullA b k nk - fullB H) (fullB H) v
  rw [sub_add_cancel] at h1
  have h2 := (output_le_operator (fullA b k nk - fullB H) v hv.le).trans (op_bound b k nk H h δ p diff)
  linarith only [floor v hv,h1,h2,small]

def endpointMatrix (H : Letter → MatR 6) :
    Matrix (Fin 79 × (Fin 7 × Fin 7)) (Fin 64) ℝ :=
  Matrix.of (fun r d => fullB H r.1 d r.2)

theorem perturbed_rank (b k : ℝ) (nk : k ≠ 0)
    (floor : ∀ v : Fin 64 → ℝ, (∑ i, v i^2) = 1 → 20395/10000000 ≤ output (fullA b k nk) v)
    (H : Letter → MatR 6) (h : ∀ a, Gen (H a)) (δ : ℝ)
    (p : 0 ≤ δ) (small : δ ≤ 424/1000000)
    (diff : ∀ a x, ∑ y, |revisedG b k nk a x y - H a x y| ≤ δ) :
    Module.finrank ℝ (LinearMap.range (endpointMatrix H).mulVecLin) = 64 := by
  have inj : Function.Injective (endpointMatrix H).mulVecLin := by
    intro u v eq
    apply sub_eq_zero.mp
    apply perturb b k nk floor H h δ p small diff
    intro w y
    have e : (endpointMatrix H).mulVecLin (u - v) = 0 := by
      rw [map_sub,eq,sub_self]
    exact congrFun e (w,y)
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_pi,Fintype.card_fin]

end AuxBound
