import SpectralSpec
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential
noncomputable section
namespace Kinetic
open Ising
variable {α : Type} [Fintype α] [DecidableEq α]

def rotate (U : (Matrix α α ℝ)ˣ) : Matrix α α ℝ →ₐ[ℝ] Matrix α α ℝ where
  toFun M := ↑U * M * ↑U⁻¹
  map_zero' := by simp
  map_one' := by rw [mul_one,Units.mul_inv]
  map_add' := by intro x y; simp [mul_add,add_mul]
  map_mul' := by intro x y; simp only [mul_assoc, Units.inv_mul_cancel_left]
  commutes' := by
    intro a
    rw [← Algebra.commutes, mul_assoc, Units.mul_inv,mul_one]

theorem unrotate (U : (Matrix α α ℝ)ˣ) (M : Matrix α α ℝ) :
    rotate U⁻¹ (rotate U M) = M := by
  change (↑U⁻¹ : Matrix α α ℝ) * ((↑U : Matrix α α ℝ) * M * (↑U⁻¹ : Matrix α α ℝ)) * (↑(U⁻¹)⁻¹ : Matrix α α ℝ) = M
  simp only [inv_inv, mul_assoc,Units.inv_mul_cancel_left, Units.inv_mul, mul_one]

theorem rotate_exp (U : (Matrix α α ℝ)ˣ) (M : Matrix α α ℝ) (τ : ℝ) :
    NormedSpace.exp ℝ (τ • rotate U M) = rotate U (NormedSpace.exp ℝ (τ • M)) := by
  rw [← map_smul]
  exact Matrix.exp_units_conj ℝ U _

theorem diag_interpolation (A : Subalgebra ℝ (Matrix α α ℝ))
    (v : α → ℝ) (g : ℝ → ℝ) (hv : Matrix.diagonal v ∈ A) :
    Matrix.diagonal (fun i => g (v i)) ∈ A := by
  classical
  let I := Set.range v
  let w : α → I := fun i => ⟨v i,i,rfl⟩
  let U : Submodule ℝ (I → ℝ) :=
    { carrier := {f | Matrix.diagonal (fun i => f (w i)) ∈ A}
      add_mem' := by
        intro f h hf hh
        change Matrix.diagonal (fun i => f (w i) + h (w i)) ∈ A
        rw [← Matrix.diagonal_add]; exact A.add_mem hf hh
      zero_mem' := by
        change Matrix.diagonal (fun _ => (0:ℝ)) ∈ A
        rw [Matrix.diagonal_zero]
        exact A.zero_mem
      smul_mem' := by
        intro c f hf
        change Matrix.diagonal (c • (fun i => f (w i))) ∈ A
        rw [Matrix.diagonal_smul]
        exact A.smul_mem hf c }
  let u : I → Unit → ℝ := fun i _ => i.1
  have inj : Function.Injective u := fun _ _ h => Subtype.ext (congrFun h ())
  have stable : ∀ f ∈ U, ∀ j, (fun i => u i j * f i) ∈ U := by
    intro f hf j
    change Matrix.diagonal (fun i => v i * f (w i)) ∈ A
    rw [← Matrix.diagonal_mul_diagonal]
    exact A.mul_mem hv hf
  have one : (fun _ => (1:ℝ)) ∈ U := by
    change Matrix.diagonal (fun _ => (1:ℝ)) ∈ A
    rw [Matrix.diagonal_one]
    exact A.one_mem
  exact interpolation I Unit u inj U stable _ one (by simp) (fun i => g i.1)

theorem diag_exp (v : α → ℝ) (τ : ℝ) :
    NormedSpace.exp ℝ (τ • Matrix.diagonal v) =
      Matrix.diagonal (fun i => Real.exp (τ * v i)) := by
  rw [← Matrix.diagonal_smul,Matrix.exp_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  rw [Pi.coe_exp,Pi.smul_apply,smul_eq_mul,← Real.exp_eq_exp_ℝ]

theorem diag_recovery (A : Subalgebra ℝ (Matrix α α ℝ))
    (v : α → ℝ) (τ : ℝ) (ht : 0 < τ) :
    NormedSpace.exp ℝ (τ • Matrix.diagonal v) ∈ A ↔ Matrix.diagonal v ∈ A := by
  rw [diag_exp]
  let g : ℝ → ℝ := fun a => Real.exp (τ*a)
  have hg : Function.Injective g := fun _ _ h => mul_left_cancel₀ ht.ne' (Real.exp_injective h)
  constructor
  · intro h
    have e := diag_interpolation A (fun i => g (v i)) (Function.invFun g) h
    simpa only [Function.leftInverse_invFun hg _] using e
  · exact diag_interpolation A v g

theorem hermitian_recovery (A : Subalgebra ℝ (Matrix α α ℝ)) (H : Matrix α α ℝ)
    (hH : H.IsHermitian) (τ : ℝ) (ht : 0 < τ) :
    NormedSpace.exp ℝ (τ • H) ∈ A ↔ H ∈ A := by
  let U := unitary.toUnits hH.eigenvectorUnitary
  let v : α → ℝ := RCLike.ofReal ∘ hH.eigenvalues
  have h : H = rotate U (Matrix.diagonal v) := hH.spectral_theorem
  rw [h,rotate_exp]
  exact diag_recovery (A.comap (rotate U)) v τ ht

theorem similar_recovery (A : Subalgebra ℝ (Matrix α α ℝ)) (H : Matrix α α ℝ)
    (W : (Matrix α α ℝ)ˣ) (hw : (rotate W H).IsHermitian) (τ : ℝ) (ht : 0 < τ) :
    NormedSpace.exp ℝ (τ • H) ∈ A ↔ H ∈ A := by
  have h := hermitian_recovery (A.comap (rotate W⁻¹)) _ hw τ ht
  change rotate W⁻¹ (NormedSpace.exp ℝ (τ • rotate W H)) ∈ A ↔
      rotate W⁻¹ (rotate W H) ∈ A at h
  rwa [rotate_exp,unrotate,unrotate] at h

variable {n : Nat}
theorem sum_eq_Finset (L : List (X n)) (hl : StateList L) (f : X n → ℝ) :
    Ising.sum realOps L f = ∑ i, f i := by
  classical
  have equ : L.toFinset = Finset.univ := by ext i; simp [hl.2 i]
  rw [← equ,List.sum_toFinset f hl.1,List.sum_eq_foldr,List.foldr_map]
  rfl

theorem product_eq_matrix (L : List (X n)) (hl : StateList L) (M N : Mat n ℝ) :
    product realOps L M N = (Matrix.of M * Matrix.of N : Matrix (X n) (X n) ℝ) := by
  funext i j
  unfold product
  rw [sum_eq_Finset L hl,Matrix.mul_apply]
  rfl

theorem diagonal_eq_matrix (f : X n → ℝ) :
    diagonal realOps f = (Matrix.diagonal f : Matrix (X n) (X n) ℝ) := by
  funext i j
  simp [diagonal,realOps,Matrix.diagonal]

theorem one_eq_matrix (n : Nat) :
    diagonal realOps (fun _ => realOps.u) = (1 : Matrix (X n) (X n) ℝ) := by
  rw [diagonal_eq_matrix]
  exact Matrix.diagonal_one

def asAlgebra (L : List (X n)) (hl : StateList L)
    (A : Mat n ℝ → Prop) (h : Closed realOps L A) (ho : A (diagonal realOps (fun _ => realOps.u))) :
    Subalgebra ℝ (Matrix (X n) (X n) ℝ) where
  carrier := {M | A M}
  add_mem' := fun {M N} hm hn => h.2.1 M N hm hn
  mul_mem' := by
    intro M N hm hn
    have e := h.2.2.2 M N hm hn
    rw [product_eq_matrix L hl] at e
    exact e
  algebraMap_mem' := by
    intro a
    rw [Algebra.algebraMap_eq_smul_one]
    rw [one_eq_matrix] at ho
    exact h.2.2.1 a _ ho
end Kinetic
