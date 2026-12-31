import MonoVTransport
import MonoPrefixes

noncomputable section
namespace Integral.Aug
open LinearMap Function
universe u

variable {K H B : Type u} [Ring K] [Ring H] [Ring B]

structure Setup (K H B : Type u) [Ring K] [Ring H] [Ring B] where
  i : K →+* B
  j : H →+* B
  e : K →+* ℤ
  comm : ∀ a b, Commute (i a) (j b)

variable (d : Setup K H B)
  {M N : Type u} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]

def ideal (M : Type u) [AddCommGroup M] [Module B M] :
    letI := Module.compHom M d.j
    Submodule H M := by
  letI := Module.compHom M d.j
  refine { (killed d.i d.e M) with smul_mem' := ?_ }
  intro a m hm
  let t : M →+ M := DistribSMul.toAddMonoidHom M (d.j a)
  have ht : Respects d.i t := by
    intro k n
    change d.j a • d.i k • n = d.i k • d.j a • n
    rw [← mul_smul,← mul_smul,(d.comm k a).eq]
  exact killed_map d.e ht hm

abbrev space (M : Type u) [AddCommGroup M] [Module B M] : FPH.Space H := by
  letI := Module.compHom M d.j
  exact { carrier := M ⧸ ideal d M }

abbrev Obj (M : Type u) [AddCommGroup M] [Module B M] := (space d M).carrier

def proj (M : Type u) [AddCommGroup M] [Module B M] : M →+ Obj d M := by
  letI := Module.compHom M d.j
  exact (ideal d M).mkQ.toAddMonoidHom

theorem onto : Surjective (proj d M) := by
  letI := Module.compHom M d.j
  exact Submodule.mkQ_surjective _

theorem zero_iff (m : M) : proj d M m = 0 ↔ m ∈ killed d.i d.e M := by
  letI := Module.compHom M d.j
  exact Submodule.Quotient.mk_eq_zero (ideal d M)

theorem eq_iff (m n : M) : proj d M m = proj d M n ↔ m-n ∈ killed d.i d.e M := by
  rw [← sub_eq_zero,← map_sub,zero_iff]

theorem proj_smul (a : H) (m : M) : proj d M (d.j a • m) = a • proj d M m := rfl

def descend (f : M →ₗ[B] N) : Obj d M →ₗ[H] Obj d N := by
  letI := Module.compHom M d.j
  letI := Module.compHom N d.j
  let g : M →ₗ[H] N := { f.toAddMonoidHom with map_smul' := fun a m => f.map_smul (d.j a) m }
  exact Submodule.mapQ (ideal d M) (ideal d N) g
    (fun _ h => killed_map d.e (s:=f.toAddMonoidHom) (fun k m => f.map_smul (d.i k) m) h)

theorem descend_proj (f : M →ₗ[B] N) (m : M) :
    descend d f (proj d M m) = proj d N (f m) := rfl

theorem descend_exact {L : Type u} [AddCommGroup L] [Module B L]
    {i : L →ₗ[B] M} {p : M →ₗ[B] N} (h : FPH.Exact i p) (a : ProjOver d.i N) :
    FPH.Exact (descend d i) (descend d p) := by
  refine ⟨?_,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    obtain ⟨l,rfl⟩ := onto d z
    rw [descend_proj,zero_iff,zero_iff]
    intro hl
    let j : L →ₗ[B] ker p := i.codRestrict _ (fun x => (h.im _).mpr ⟨x,rfl⟩)
    have bj : Bijective j := by
      refine ⟨fun _ _ hj => h.inj (congrArg Subtype.val hj),?_⟩
      intro x
      obtain ⟨y,hy⟩ := (h.im _).mp x.property
      exact ⟨y,Subtype.ext hy⟩
    let t := (LinearEquiv.ofBijective j bj).symm
    have H := (killed_kernel a d.e p h.onto (j l)).mp hl
    have Y := killed_map d.e (s:=t.toLinearMap.toAddMonoidHom) (fun k m => t.map_smul (d.i k) m) H
    change t (j l) ∈ _ at Y
    have ht : t (j l) = l := (LinearEquiv.ofBijective j bj).symm_apply_apply _
    rwa [ht] at Y
  · intro z
    obtain ⟨n,rfl⟩ := onto d z
    obtain ⟨m,rfl⟩ := h.onto n
    exact ⟨_,descend_proj _ _ _⟩
  · intro z
    obtain ⟨m,rfl⟩ := onto d z
    rw [descend_proj,zero_iff,augmentation_exact a d.e p h.onto i h.im]
    constructor
    · rintro ⟨l,hl⟩
      exact ⟨proj d L l, (descend_proj d i l).trans ((eq_iff d m (i l)).mpr hl).symm⟩
    · rintro ⟨l,hl⟩
      obtain ⟨l,rfl⟩ := onto d l
      exact ⟨l,(eq_iff d m (i l)).mp (hl.symm.trans (descend_proj d i l))⟩

end Integral.Aug
