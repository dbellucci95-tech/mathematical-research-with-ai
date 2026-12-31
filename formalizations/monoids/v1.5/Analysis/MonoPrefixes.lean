import MonoSplit
noncomputable section
namespace Integral
open Mono Function LinearMap
universe u
variable {K B M N Z : Type u} [Ring K] [Ring B] [AddCommGroup M] [Module B M]
  [AddCommGroup N] [Module B N] [AddCommGroup Z] [Module B Z]

theorem killed_kernel {i : K →+* B} (n : ProjOver i N) (e : K →+* ℤ)
    (f : M →ₗ[B] N) (hf : Surjective f) (z : ker f) :
    z.val ∈ killed i e M ↔ z ∈ killed i e (ker f) := by
  obtain ⟨s,hs,k⟩ := proj_section n f hf
  let t : M →+ ker f := {
    toFun := fun x => ⟨x - s (f x),show f (x - s (f x)) = 0 by rw [map_sub,k,sub_self]⟩
    map_zero' := by
      apply Subtype.ext
      change 0 - s (f 0) = 0
      rw [map_zero,map_zero,sub_zero]
    map_add' := by
      intro x y
      apply Subtype.ext
      change x+y - s (f (x+y)) = (x - s (f x)) + (y - s (f y))
      rw [map_add,map_add,add_sub_add_comm]
  }
  have ht : Respects i t := by
    intro a x
    apply Subtype.ext
    change i a • x - s (f (i a • x)) = i a • (x - s (f x))
    rw [map_smul,hs,smul_sub]
  have te : t z.val = z := by
    apply Subtype.ext
    change z.val - s (f z.val) = z.val
    rw [mem_ker.mp z.property,map_zero,sub_zero]
  exact ⟨fun h => te ▸ killed_map e ht h,fun h =>
    killed_map e (s:=(ker f).subtype.toAddMonoidHom) (fun _ _ => rfl) h⟩

def SideExact (i : K →+* B) (e : K →+* ℤ) (f : M →ₗ[B] N) :=
  Surjective f ∧ (∀ z : ker f, z.val ∈ killed i e M ↔ z ∈ killed i e (ker f)) ∧
  ∀ x, f x ∈ killed i e N ↔ ∃ z : ker f, x - z.val ∈ killed i e M

theorem side_exact {i : K →+* B} (n : ProjOver i N) (e : K →+* ℤ)
    (f : M →ₗ[B] N) (hf : Surjective f) : SideExact i e f :=
  ⟨hf,killed_kernel n e f hf,augmentation_exact n e f hf (ker f).subtype (fun x =>
    ⟨fun h => ⟨⟨x,h⟩,rfl⟩,fun ⟨z,h⟩ => h ▸ mem_ker.mp z.property⟩)⟩

def Prefix (i : K →+* B) (e : K →+* ℤ) :
    ℕ → (M : Type u) → [AddCommGroup M] → [Module B M] → Prop
  | 0, M, _, _ => ∃ k : ℕ, ∃ f : (Fin k → B) →ₗ[B] M, SideExact i e f
  | n+1, M, _, _ => ∃ k : ℕ, ∃ f : (Fin k → B) →ₗ[B] M,
    SideExact i e f ∧ Prefix i e n (ker f)

theorem side_prefix {i : K →+* B} (b : FreeOver i B) (h : ProjOver i M)
    (e : K →+* ℤ) {n : ℕ} (fp : FPH.FP B n M) : Prefix i e n M := by
  induction n generalizing M with
  | zero =>
    haveI := FPH.finite_of_fp fp
    obtain ⟨k,f,hf⟩ := Module.Finite.exists_fin' B M
    exact ⟨k,f,side_exact h e f hf⟩
  | succ n ih =>
    haveI := FPH.finite_of_fp fp
    obtain ⟨k,f,hf⟩ := Module.Finite.exists_fin' B M
    have H : FreeOver i (Fin k → B) := by
      letI := Module.compHom B i
      haveI : Module.Free K B := b
      exact (inferInstance : Module.Free K (Fin k → B))
    exact ⟨k,f,side_exact h e f hf,ih (over_kernel (over_proj H) h f hf) ((FPH.shift f hf n).mp fp)⟩
end Integral
