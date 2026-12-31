import MonoEnvelope
import Mathlib.RingTheory.TensorProduct.Basic
noncomputable section
namespace Integral
open MonoidAlgebra TensorProduct MulOpposite
universe u
variable {A : Type u} (x y : List A)
local notation "M" => Presented x y
local notation "D" => E x y
local notation "Z" => R x y
local notation "B" => (R x y ⊗[ℤ] (R x y)ᵐᵒᵖ)
local notation "w" => MonoidAlgebra.of ℤ (Presented x y)
local notation "p" => MonoidAlgebra.of ℤ (Pairs x y)
def lf : M →* D where
  toFun a := p (a,1)
  map_one' := (p).map_one
  map_mul' a b := (p).map_mul (a,1) (b,1)
def rt : M →* Dᵐᵒᵖ where
  toFun b := op (p (1,op b))
  map_one' := congrArg op (p).map_one
  map_mul' a b := congrArg op ((p).map_mul (1,op b) (1,op a))
def lft : Z →ₐ[ℤ] D := MonoidAlgebra.lift ℤ _ _ (lf x y)
def rgt : Zᵐᵒᵖ →ₐ[ℤ] D := AlgHom.opComm (MonoidAlgebra.lift ℤ _ _ (rt x y))
theorem lf_basis (a : M) : lft x y (w a) = p (a,1) := lift_of _ _
theorem rt_basis (a : M) : rgt x y (op (w a)) = p (1,op a) :=
  congrArg unop (lift_of (rt x y) a)
theorem lr_commute (a : Z) (b : Zᵐᵒᵖ) : Commute (lft x y a) (rgt x y b) := by
  induction a using MonoidAlgebra.induction_on with
  | hadd _ _ i j => rw [map_add]; exact i.add_left j
  | hsmul r u i => rw [map_smul]; exact i.smul_left r
  | hM a =>
    rw [lf_basis]
    obtain ⟨t,rfl⟩ := op_surjective b
    induction t using MonoidAlgebra.induction_on with
    | hadd _ _ i j => rw [op_add,map_add]; exact i.add_right j
    | hsmul r u i => rw [op_smul,map_smul]; exact i.smul_right r
    | hM t =>
      rw [rt_basis]
      change _ * _ = _ * _
      rw [←map_mul,←map_mul]
      simp
def tensorTo : B →ₐ[ℤ] D := Algebra.TensorProduct.lift (lft x y) (rgt x y) (lr_commute x y)
def tensorPair : Pairs x y →* B where
  toFun a := w a.1 ⊗ₜ[ℤ] op (w a.2.unop)
  map_one' := by change w 1 ⊗ₜ[ℤ] op (w 1) = _; rw [map_one,op_one,Algebra.TensorProduct.one_def]
  map_mul' a b := by
    change w (a.1*b.1) ⊗ₜ[ℤ] op (w (b.2.unop*a.2.unop)) = _
    rw [map_mul,map_mul,op_mul,Algebra.TensorProduct.tmul_mul_tmul]
def pairTo : D →ₐ[ℤ] B := MonoidAlgebra.lift ℤ _ _ (tensorPair x y)
theorem tensor_basis (a b : M) :
    tensorTo x y (w a ⊗ₜ[ℤ] op (w b)) = p (a,op b) := by
  rw [tensorTo,Algebra.TensorProduct.lift_tmul,lf_basis,rt_basis,←map_mul]
  simp
theorem pair_basis (a b : M) : pairTo x y (p (a,op b)) = w a ⊗ₜ[ℤ] op (w b) :=
  lift_of (tensorPair x y) _
def tensorIso : B ≃ₐ[ℤ] D := by
  apply AlgEquiv.ofAlgHom (tensorTo x y) (pairTo x y)
  · apply MonoidAlgebra.algHom_ext
    rintro ⟨a,b⟩
    obtain ⟨t,rfl⟩ := op_surjective b
    change tensorTo x y (pairTo x y (p (a,op t))) = p (a,op t)
    rw [pair_basis,tensor_basis]
  apply Algebra.TensorProduct.ext'
  intro a b
  simp only [AlgHom.comp_apply,AlgHom.id_apply]
  induction a using MonoidAlgebra.induction_on with
  | hadd _ _ i j => rw [add_tmul,map_add,map_add,i,j]
  | hsmul r u i => rw [← smul_tmul',map_smul,map_smul,i]
  | hM a =>
    obtain ⟨t,rfl⟩ := op_surjective b
    induction t using MonoidAlgebra.induction_on with
    | hadd _ _ i j => rw [op_add,tmul_add,map_add,map_add,i,j]
    | hsmul r u i => rw [op_smul,tmul_smul,map_smul,map_smul,i]
    | hM t => rw [tensor_basis,pair_basis]
theorem tensor_on_words (a b : List A) :
    tensorIso x y (basisWord x y a ⊗ₜ[ℤ] op (basisWord x y b)) = outer x y a b :=
  tensor_basis x y (word x y a) (word x y b)
end Integral
