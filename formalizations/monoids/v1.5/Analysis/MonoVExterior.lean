import MonoTransfer
import MonoSides
noncomputable section
namespace Exterior
open TensorProduct Function LinearMap
universe u

variable {B C D : Type u} [Ring B] [Ring C] [Ring D]
  (e : B ⊗[ℤ] C ≃ₐ[ℤ] D)
  (M N : Type u) [AddCommGroup M] [Module B M] [AddCommGroup N] [Module C N]

/-- External product of modules, over the given realization of the product ring. -/
def Prod (_ : B ⊗[ℤ] C ≃ₐ[ℤ] D) (M N : Type u) [AddCommGroup M] [AddCommGroup N] :=
  M ⊗[ℤ] N
instance : AddCommGroup (Prod e M N) := inferInstanceAs (AddCommGroup (M ⊗[ℤ] N))

def tensorAction : B ⊗[ℤ] C →ₐ[ℤ] Module.End ℤ (M ⊗[ℤ] N) :=
  (Module.endTensorEndAlgHom (S:=ℤ) (A:=ℤ)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul ℤ ℤ M) (Algebra.lsmul ℤ ℤ N))

instance prodModule : Module D (Prod e M N) :=
  Module.compHom (M ⊗[ℤ] N) ((tensorAction (B:=B) (C:=C) M N).comp e.symm.toAlgHom).toRingHom

variable {M N}
def pure (x : M) (y : N) : Prod e M N := x ⊗ₜ[ℤ] y

theorem smul_pure (a : B) (b : C) (x : M) (y : N) :
    e (a ⊗ₜ[ℤ] b) • pure e x y = pure e (a • x) (b • y) := by
  change tensorAction (B:=B) (C:=C) M N (e.symm (e _)) (x ⊗ₜ[ℤ] y) = _
  rw [e.symm_apply_apply]
  rfl

omit [Module B M] [Module C N] in
theorem induction {P : Prod e M N → Prop} (z : Prod e M N)
    (hz : P 0) (ha : ∀ a b, P a → P b → P (a+b))
    (ht : ∀ x y, P (pure e x y)) : P z :=
  TensorProduct.induction_on (motive:=P) z hz ht ha

variable {M' N' : Type u} [AddCommGroup M'] [Module B M'] [AddCommGroup N'] [Module C N']

def act (f : M →ₗ[B] M') (g : N →ₗ[C] N') : Prod e M N →ₗ[D] Prod e M' N' := by
  let t : Prod e M N →+ Prod e M' N' :=
    (TensorProduct.map (f.restrictScalars ℤ) (g.restrictScalars ℤ)).toAddMonoidHom
  have hp (x : M) (y : N) : t (pure e x y) = pure e (f x) (g y) := rfl
  refine { t with map_smul' := ?_ }
  intro d z
  change t (d • z) = d • t z
  obtain ⟨d,rfl⟩ := e.surjective d
  induction d using TensorProduct.induction_on with
  | zero => rw [map_zero,zero_smul,map_zero,zero_smul]
  | add _ _ h k => rw [map_add,add_smul,map_add,h,k,add_smul]
  | tmul a b =>
    induction z using induction e with
    | hz => rw [smul_zero,map_zero,smul_zero]
    | ha x y h k => rw [smul_add,map_add,h,k,map_add,smul_add]
    | ht x y => rw [smul_pure,hp,hp,smul_pure,map_smul,map_smul]

theorem act_pure (f : M →ₗ[B] M') (g : N →ₗ[C] N') (x : M) (y : N) :
    act e f g (pure e x y) = pure e (f x) (g y) := rfl

end Exterior
