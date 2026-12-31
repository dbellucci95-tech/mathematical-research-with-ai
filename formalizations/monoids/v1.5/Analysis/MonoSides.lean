import MonoRestrict
noncomputable section
set_option synthInstance.maxHeartbeats 60000
namespace Integral
open Mono Function LinearMap TensorProduct MulOpposite
universe u
variable {A : Type u} (x y : List A)
local notation "B" => R x y
local notation "L" => AlgHom.toRingHom (lft x y)
local notation "H" => AlgHom.toRingHom (rgt x y)

theorem over_E_left : FreeOver L (E x y) := by
  haveI : Module.Free ℤ B := Module.Free.finsupp ℤ ℤ (Presented x y)
  haveI : Module.Free ℤ Bᵐᵒᵖ := Module.Free.of_equiv (opLinearEquiv ℤ (M:=B))
  apply over_free L (tensorIso x y).toAddEquiv
  intro a z
  change tensorIso x y (a • z) = lft x y a * tensorIso x y z
  induction z using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,mul_zero]
  | add z t i j => rw [smul_add,map_add,map_add,i,j,mul_add]
  | tmul z t =>
    rw [smul_tmul']
    change tensorTo x y ((a * z) ⊗ₜ[ℤ] t) = lft x y a * tensorTo x y (z ⊗ₜ[ℤ] t)
    simp only [tensorTo,Algebra.TensorProduct.lift_tmul,map_mul,mul_assoc]

theorem over_E_right : FreeOver H (E x y) := by
  haveI : Module.Free ℤ B := Module.Free.finsupp ℤ ℤ (Presented x y)
  let c := TensorProduct.comm ℤ Bᵐᵒᵖ B
  apply over_free H (c.toAddEquiv.trans (tensorIso x y).toAddEquiv)
  intro a z
  change tensorIso x y (c (a • z)) = rgt x y a * tensorIso x y (c z)
  induction z using TensorProduct.induction_on with
  | zero => rw [smul_zero,c.map_zero,map_zero,mul_zero]
  | add z t i j => rw [smul_add,map_add,map_add,map_add,map_add,i,j,mul_add]
  | tmul z t =>
    rw [smul_tmul']
    change tensorTo x y (t ⊗ₜ[ℤ] (a * z)) = _ * tensorTo x y (t ⊗ₜ[ℤ] z)
    simp only [tensorTo,Algebra.TensorProduct.lift_tmul,map_mul,← mul_assoc]
    rw [(lr_commute x y t a).eq]

theorem over_R_left : FreeOver L B := by
  apply over_free L (AddEquiv.refl B)
  intro a z
  change a * z = lft x y a • z
  obtain ⟨u,rfl⟩ := word_surj x y a
  induction u with
  | zero => rw [val,map_zero,zero_mul,zero_smul]
  | add a b i j => rw [val,add_mul,map_add,add_smul,i,j]
  | neg a i => rw [val,neg_mul,map_neg,neg_smul,i]
  | gen s =>
    change basisWord x y s * z = lft x y (basisWord x y s) • z
    have e : lft x y (basisWord x y s) = outer x y s [] := lf_basis _ _ _
    have o : basisWord x y [] = 1 := map_one (MonoidAlgebra.of ℤ _)
    rw [e,act_value,o,mul_one]

theorem over_R_right : FreeOver H B := by
  apply over_free H (opAddEquiv (α:=B)).symm
  intro a z
  obtain ⟨a,rfl⟩ := op_surjective a
  change z.unop * a = rgt x y (op a) • z.unop
  obtain ⟨u,rfl⟩ := word_surj x y a
  induction u with
  | zero => rw [val,op_zero,map_zero,mul_zero,zero_smul]
  | add a b i j => rw [val,mul_add,op_add,map_add,add_smul,i,j]
  | neg a i => rw [val,mul_neg,op_neg,map_neg,neg_smul,i]
  | gen s =>
    change z.unop * basisWord x y s = rgt x y (op (basisWord x y s)) • z.unop
    have e : rgt x y (op (basisWord x y s)) = outer x y [] s := rt_basis _ _ _
    have o : basisWord x y [] = 1 := map_one (MonoidAlgebra.of ℤ _)
    rw [e,act_value,o,one_mul]

theorem conormal_sides : ProjOver L (W x y) ∧ ProjOver H (W x y) :=
  ⟨over_W L (over_E_left x y) (over_R_left x y),
   over_W H (over_E_right x y) (over_R_right x y)⟩
end Integral
