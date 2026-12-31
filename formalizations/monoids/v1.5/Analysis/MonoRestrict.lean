import MonoConormal
import MonoTensor
import Mathlib.LinearAlgebra.TensorProduct.Basis
noncomputable section
namespace Integral
open Mono Function LinearMap TensorProduct MulOpposite
universe u

section
variable {K B M N Z : Type u} [Ring K] [Ring B] [AddCommGroup M] [Module B M]
  [AddCommGroup N] [Module B N] [AddCommGroup Z] [Module K Z]
def FreeOver (i : K →+* B) (M : Type u) [AddCommGroup M] [Module B M] :=
  letI := Module.compHom M i
  Module.Free K M
def ProjOver (i : K →+* B) (M : Type u) [AddCommGroup M] [Module B M] :=
  letI := Module.compHom M i
  Module.Projective K M

theorem over_free (i : K →+* B) [Module.Free K Z] (e : Z ≃+ M)
    (h : ∀ a z, e (a • z) = i a • e z) : FreeOver i M := by
  letI := Module.compHom M i
  let t : Z ≃ₗ[K] M := { e with map_smul' := h }
  exact Module.Free.of_equiv t

theorem over_proj {i : K →+* B} (h : FreeOver i M) : ProjOver i M := by
  letI := Module.compHom M i
  haveI : Module.Free K M := h
  exact (inferInstance : Module.Projective K M)

theorem over_direct {i : K →+* B} (h : FreeOver i M) (X : Type u) :
    FreeOver i (X →₀ M) := by
  letI := Module.compHom M i
  haveI : Module.Free K M := h
  exact (inferInstance : Module.Free K (X →₀ M))

theorem over_kernel {i : K →+* B} (m : ProjOver i M) (n : ProjOver i N)
    (f : M →ₗ[B] N) (hf : Surjective f) : ProjOver i (ker f) := by
  letI := Module.compHom M i
  letI := Module.compHom N i
  haveI : Module.Projective K M := m
  haveI : Module.Projective K N := n
  let g : M →ₗ[K] N := { f.toAddMonoidHom with map_smul' := fun r z => f.map_smul (i r) z }
  obtain ⟨s,hs⟩ := FPH.lift_eq g LinearMap.id hf
  letI := Module.compHom (ker f) i
  let j : ker f →ₗ[K] M := { (ker f).subtype.toAddMonoidHom with map_smul' := fun _ _ => rfl }
  let q : M →ₗ[K] ker f := {
    toFun := fun a => ⟨a - s (g a),show g (a - s (g a)) = 0 by rw [map_sub,hs,id_apply,sub_self]⟩
    map_add' := by
      intro a b
      apply Subtype.ext
      change a+b - s (g (a+b)) = (a - s (g a)) + (b - s (g b))
      rw [map_add,map_add,add_sub_add_comm]
    map_smul' := by
      intro r a
      apply Subtype.ext
      change r • a - s (g (r • a)) = r • (a - s (g a))
      rw [map_smul,map_smul,smul_sub]
  }
  apply Module.Projective.of_split j q
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change z.val - s (f z.val) = z.val
  rw [mem_ker.mp z.property,map_zero,sub_zero]
end

variable {A : Type u} {x y : List A}

theorem over_W {K : Type u} [Ring K] (i : K →+* E x y)
    (b : FreeOver i (E x y)) (m : FreeOver i (R x y)) : ProjOver i (W x y) := by
  have hp := over_kernel (over_proj (over_direct b PUnit.{u+1})) (over_proj m)
    (eps x y) (eps_surj x y)
  have ex := eps_exact x y
  have ht := over_kernel (over_proj (over_direct b A)) hp _ (FPH.restrictOnto _ _ ex)
  have heq : ker (FPH.restrictKer _ _ ex) = ker (boundary x y) := by
    ext z
    rw [mem_ker,mem_ker,Subtype.ext_iff]
    rfl
  rw [heq] at ht
  exact ht
end Integral
