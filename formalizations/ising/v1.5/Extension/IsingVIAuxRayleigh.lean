import IsingFisher
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! E-optimality is the attained spectral minimum of the score covariance
in orthonormal tangent coordinates. -/
noncomputable section
namespace SCVI.Design
open Ising Kinetic SCV.Design Module.End Metric
open scoped Classical RealInnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]
abbrev V (D : Type) := EuclideanSpace ℝ D

def value (F : Matrix D D ℝ) (x : V D) := @inner ℝ _ _ (Matrix.toEuclideanLin F x) x

theorem attained [Nonempty D] {F : Matrix D D ℝ} (h : F.IsHermitian) :
    ∃ x : V D, ‖x‖ = 1 ∧ HasEigenvector (Matrix.toEuclideanLin F) (value F x) x ∧
      (∀ y : V D, ‖y‖ = 1 → value F x ≤ value F y) ∧
      ∀ a : ℝ, HasEigenvalue (Matrix.toEuclideanLin F) a → value F x ≤ a := by
  let T := (Matrix.isHermitian_iff_isSymmetric.mp h).toSelfAdjoint
  have H : (sphere (0:V D) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨x,hx,hmin⟩ := (isCompact_sphere _ _).exists_isMinOn H
    T.val.reApplyInnerSelf_continuous.continuousOn
  have hn : ‖x‖ = 1 := by simpa using hx
  have ne : x ≠ 0 := by intro e; simp [e] at hn
  have eig := T.property.hasEigenvector_of_isLocalExtrOn ne (Or.inl
    (show IsMinOn T.val.reApplyInnerSelf (sphere 0 ‖x‖) x by rw [hn]; exact hmin).localize)
  have eq (y : V D) : T.val.reApplyInnerSelf y = value F y := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply,RCLike.re_to_real]
    rfl
  have least (y : V D) (hy : ‖y‖ = 1) : value F x ≤ value F y := by
    rw [← eq,← eq]
    exact hmin (by simp [hy] : y ∈ sphere (0:V D) 1)
  refine ⟨x,hn,?_,least,?_⟩
  · simp only [ContinuousLinearMap.rayleighQuotient,eq,hn,one_pow,div_one,RCLike.ofReal_real_eq_id] at eig
    exact eig
  intro a ha
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  let y := (‖v‖:ℝ)⁻¹ • v
  have yn : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv.2)]
  have ey : Matrix.toEuclideanLin F y = a • y := by
    unfold y
    rw [map_smul,hv.apply_eq_smul,smul_comm]
  have e : value F y = a := by
    rw [value,ey,real_inner_smul_left,real_inner_self_eq_norm_sq,yn]
    ring
  exact (least y yn).trans e.le

theorem value_mix (A B : Matrix D D ℝ) (t : ℝ) (v : V D) :
    value (t • A + (1-t) • B) v = t * value A v + (1-t) * value B v := by
  simp only [value,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    inner_add_left,real_inner_smul_left]

variable {X W : Type} {Y : W → Type} [Fintype X] [Fintype W] [∀ w, Fintype (Y w)]

/-- Y can depend on the protocol, for variable observation lengths. -/
def info (μ : X → ℝ) (B : D → X → ℝ) (q : W → ℝ)
    (f : ∀ w, Y w → X → ℝ) : Matrix D D ℝ :=
  Matrix.of fun i j => ∑ w, q w * ∑ y,
    likelihood (B i) (f w y) * likelihood (B j) (f w y) / likelihood μ (f w y)

omit [DecidableEq D] [Fintype D] in
theorem covariance (μ : X → ℝ) (B : D → X → ℝ) (q : W → ℝ)
    (f : ∀ w, Y w → X → ℝ) (pos : ∀ w y, 0 < likelihood μ (f w y)) (i j : D) :
    info μ B q f i j =
      ∑ w, q w * ∑ y, likelihood μ (f w y) * score μ (B i) (f w y) * score μ (B j) (f w y) := by
  unfold info
  simp only [Matrix.of_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [score_eq _ _ _ (pos w y),score_eq _ _ _ (pos w y)]
  field_simp [(pos w y).ne']

omit [DecidableEq D] [Fintype D] in
theorem symmetric (μ : X → ℝ) (B : D → X → ℝ) (q : W → ℝ)
    (f : ∀ w, Y w → X → ℝ) : (info μ B q f).IsHermitian := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.conjTranspose_apply,star_trivial,info,Matrix.of_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun y _ => by rw [mul_comm (likelihood (B j) _)]

omit [DecidableEq D] [Fintype D] in
theorem mix (μ : X → ℝ) (B : D → X → ℝ) (p q : W → ℝ) (t : ℝ)
    (f : ∀ w, Y w → X → ℝ) :
    info μ B (fun w => t*p w+(1-t)*q w) f =
      t • info μ B p f + (1-t) • info μ B q f := by
  apply Matrix.ext
  intro i j
  simp only [info,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

variable [Nonempty D]

def minimizer (F : Matrix D D ℝ) (h : F.IsHermitian) : V D := (attained h).choose

def eOpt (μ : X → ℝ) (B : D → X → ℝ) (q : W → ℝ) (f : ∀ w, Y w → X → ℝ) :=
  value (info μ B q f) (minimizer _ (symmetric μ B q f))

theorem eOpt_spec (μ : X → ℝ) (B : D → X → ℝ) (q : W → ℝ)
    (f : ∀ w, Y w → X → ℝ) :
    (∃ x : V D, ‖x‖ = 1 ∧ HasEigenvector (Matrix.toEuclideanLin (info μ B q f)) (eOpt μ B q f) x ∧
      value (info μ B q f) x = eOpt μ B q f) ∧
    (∀ y : V D, ‖y‖ = 1 → eOpt μ B q f ≤ value (info μ B q f) y) ∧
    ∀ a : ℝ, HasEigenvalue (Matrix.toEuclideanLin (info μ B q f)) a → eOpt μ B q f ≤ a := by
  let a := (attained (symmetric μ B q f)).choose_spec
  exact ⟨⟨_,a.1,a.2.1,rfl⟩,a.2.2⟩

theorem eOpt_concave (μ : X → ℝ) (B : D → X → ℝ) (p q : W → ℝ)
    (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (f : ∀ w, Y w → X → ℝ) :
    t*eOpt μ B p f + (1-t)*eOpt μ B q f ≤ eOpt μ B (fun w => t*p w+(1-t)*q w) f := by
  obtain ⟨v,n,_,e⟩ := (eOpt_spec μ B (fun w => t*p w+(1-t)*q w) f).1
  rw [← e,mix,value_mix]
  exact add_le_add (mul_le_mul_of_nonneg_left ((eOpt_spec μ B p f).2.1 v n) t0)
    (mul_le_mul_of_nonneg_left ((eOpt_spec μ B q f).2.1 v n) (sub_nonneg.mpr t1))

end SCVI.Design
