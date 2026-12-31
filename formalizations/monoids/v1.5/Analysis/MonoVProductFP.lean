import MonoVProduct
noncomputable section
namespace Exterior
open TensorProduct Function LinearMap
universe u

variable {B C D : Type u} [Ring B] [Ring C] [Ring D]
  (e : B ⊗[ℤ] C ≃ₐ[ℤ] D)
  {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module B M] [Module C N]

def regular : Prod e B C ≃ₗ[D] D := by
  let t : Prod e B C ≃+ D := e.toAddEquiv
  have hp (x : B) (y : C) : t (pure e x y) = e (x ⊗ₜ[ℤ] y) := rfl
  refine { t with map_smul' := ?_ }
  intro d v
  change t (d • v) = d * t v
  obtain ⟨d,rfl⟩ := e.surjective d
  induction d using TensorProduct.induction_on with
  | zero => rw [map_zero,zero_smul,map_zero,zero_mul]
  | add _ _ h k => rw [map_add,add_smul,map_add,h,k,add_mul]
  | tmul a b =>
    induction v using induction e with
    | hz => rw [smul_zero,map_zero,mul_zero]
    | ha _ _ h k => rw [smul_add,map_add,h,k,map_add,mul_add]
    | ht x y => rw [smul_pure,hp,hp,← map_mul,Algebra.TensorProduct.tmul_mul_tmul]; rfl

theorem product_fp [Module.Free ℤ B] [Module.Free ℤ C]
    [Module.Projective ℤ M] [Module.Projective ℤ N] {n : ℕ}
    (m : FPH.FP B n M) (h : FPH.FP C n N) : FPH.FP D n (Prod e M N) := by
  have a : FPH.FP D n (Prod e B C) :=
    FPH.retract_fp (regular e).toLinearMap (regular e).symm.toLinearMap
      (regular e).symm_apply_apply (FPH.proj_all n)
  have b : FPH.FP D n (Prod e B N) :=
    (rightTransport e B).preserves (inferInstanceAs (Module.Projective ℤ N)) a h
  exact (leftTransport e N).preserves (inferInstanceAs (Module.Projective ℤ M)) b m

end Exterior
