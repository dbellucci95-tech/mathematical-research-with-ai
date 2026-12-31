import MonoRestrict
noncomputable section
namespace Integral
open Mono Function LinearMap
universe u
variable {K B M N Z : Type u} [Ring K] [Ring B] [AddCommGroup M] [Module B M]
  [AddCommGroup N] [Module B N] [AddCommGroup Z] [Module B Z]

def Respects (i : K →+* B) (s : M →+ N) := ∀ r x, s (i r • x) = i r • s x

theorem proj_section {i : K →+* B} (n : ProjOver i N) (f : M →ₗ[B] N) (hf : Surjective f) :
    ∃ s : N →+ M, Respects i s ∧ ∀ x, f (s x) = x := by
  letI := Module.compHom M i
  letI := Module.compHom N i
  haveI : Module.Projective K N := n
  let g : M →ₗ[K] N := { f.toAddMonoidHom with map_smul' := fun r z => f.map_smul (i r) z }
  obtain ⟨s,hs⟩ := FPH.lift_eq g LinearMap.id hf
  exact ⟨s.toAddMonoidHom,fun r x => s.map_smul r x,hs⟩

/-- Additive congruence for tensoring with the trivial augmentation module.
    No commutativity of K or flatness of the augmentation module is needed. -/
def killed (i : K →+* B) (e : K →+* ℤ) (M : Type u) [AddCommGroup M] [Module B M] :
    AddSubgroup M := AddSubgroup.closure {z | ∃ a : K, e a = 0 ∧ ∃ x : M, i a • x = z}

theorem killed_map {i : K →+* B} (e : K →+* ℤ) {s : M →+ N} (h : Respects i s)
    {x} (hx : x ∈ killed i e M) : s x ∈ killed i e N := by
  have eq : killed i e M ≤ (killed i e N).comap s := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨a,ha,m,rfl⟩
    exact AddSubgroup.subset_closure ⟨a,ha,s m,(h a m).symm⟩
  exact eq hx

theorem augmentation_exact {i : K →+* B} (n : ProjOver i N) (e : K →+* ℤ)
    (f : M →ₗ[B] N) (hf : Surjective f) (d : Z →ₗ[B] M)
    (ex : ∀ a, f a = 0 ↔ ∃ z, d z = a) (x : M) :
    f x ∈ killed i e N ↔ ∃ z, x - d z ∈ killed i e M := by
  obtain ⟨s,hs,k⟩ := proj_section n f hf
  constructor
  · intro a
    obtain ⟨z,hz⟩ := (ex (x - s (f x))).mp (by rw [map_sub,k,sub_self])
    exact ⟨z,by rw [hz,sub_sub_cancel]; exact killed_map e hs a⟩
  · rintro ⟨z,hz⟩
    have H : f (x - d z) ∈ killed i e N :=
      killed_map e (s:=f.toAddMonoidHom) (fun r t => f.map_smul (i r) t) hz
    rw [map_sub,(ex _).mpr ⟨z,rfl⟩,sub_zero] at H
    exact H
end Integral
