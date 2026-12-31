import MonoVIFrameCyclic
noncomputable section
namespace Integral.Chart
open Mono Function Finsupp
universe u

variable {K H B L M : Type u} [Ring K] [Ring H] [Ring B] [AddCommGroup M] [Module B M]
  (d : Aug.Setup K H B)
  (t : H ≃ₗ[H] Aug.Obj d B)
  (ht : ∀ h, t h = Aug.proj d B (d.j h))

def cut : B →+ H := t.symm.toLinearMap.toAddMonoidHom.comp (Aug.proj d B)

theorem cut_zero (b : B) : cut d t b = 0 ↔ b ∈ killed d.i d.e B := by
  change t.symm _ = 0 ↔ _
  rw [map_eq_zero_iff _ t.symm.injective,Aug.zero_iff]

theorem cut_act (a : H) (b : B) : cut d t (d.j a * b) = a * cut d t b := by
  change t.symm (Aug.proj d B (d.j a • b)) = a • t.symm (Aug.proj d B b)
  rw [Aug.proj_smul,map_smul]

include ht in
theorem cut_pure (a : K) (b : H) : cut d t (d.i a * d.j b) = d.e a • b := by
  change t.symm (Aug.proj d B (d.i a • d.j b)) = _
  rw [Aug.proj_inner,← ht,map_zsmul,t.symm_apply_apply]

def scan : (L →₀ B) →+ (L →₀ H) := mapRange.addMonoidHom (cut d t)

theorem scan_zero (x : L →₀ B) : scan d t x = 0 ↔ x ∈ killed d.i d.e (L →₀ B) := by
  constructor
  · intro h
    rw [← sum_single x]
    apply AddSubgroup.sum_mem
    intro l _
    have hl : x l ∈ killed d.i d.e B :=
      (cut_zero d t _).mp (congrArg (fun v : L →₀ H => v l) h)
    exact killed_map d.e (s:=singleAddHom l) (fun _ _ => (Finsupp.smul_single _ _ _).symm) hl
  · intro h
    apply Finsupp.ext
    intro l
    exact (cut_zero d t _).mpr (killed_map d.e (s:=applyAddHom l) (fun _ _ => rfl) h)

theorem scan_act (a : H) (v : L →₀ B) : scan d t (d.j a • v) = a • scan d t v :=
  Finsupp.ext (fun i => cut_act d t a (v i))

def genMap (w : M) : H →ₗ[H] Aug.Obj d M :=
  (LinearMap.id : H →ₗ[H] H).smulRight (Aug.proj d M w)

include ht in
theorem genMap_surj (g : B →ₗ[B] M) (hg : Surjective g) :
    Surjective (genMap d (g 1)) := by
  intro m
  obtain ⟨b,rfl⟩ := Aug.onto d m
  obtain ⟨b,rfl⟩ := hg b
  obtain ⟨a,ha⟩ := t.surjective (Aug.proj d B b)
  rw [ht] at ha
  have h := congrArg (Aug.descend d g) ha
  rw [Aug.descend_proj,Aug.descend_proj] at h
  refine ⟨a,?_⟩
  change a • Aug.proj d M (g 1) = _
  rw [← Aug.proj_smul,← map_smul,smul_eq_mul,mul_one,h]

variable {x y : List L} {J : Type u} [Ring J] (s : Aug.Setup K J (E x y))
    (v : J ≃ₗ[J] Aug.Obj s (E x y))

theorem aug_detector (b : FreeOver s.i (E x y)) (m : FreeOver s.i (R x y))
    (a : J) : genMap s (rel x y 1) a = 0 ↔
      a • scan s v (rel x y 1).val = (0 : L →₀ J) := by
  have hp := over_kernel (over_proj (over_direct b PUnit.{u+1})) (over_proj m)
    (eps x y) (eps_surj x y)
  have ex := eps_exact x y
  let g := FPH.restrictKer _ _ ex
  have heq : LinearMap.ker g = W x y := by
    ext z
    rw [LinearMap.mem_ker,LinearMap.mem_ker,Subtype.ext_iff]
    rfl
  change a • Aug.proj s (W x y) (rel x y 1) = 0 ↔ _
  rw [← Aug.proj_smul,Aug.zero_iff,← scan_act,scan_zero]
  let z : W x y := s.j a • rel x y 1
  change z ∈ killed s.i s.e (W x y) ↔ z.val ∈ killed s.i s.e (Free x y L)
  suffices hh : ∀ u : W x y, u ∈ killed s.i s.e (W x y) ↔
      u.val ∈ killed s.i s.e (Free x y L) from hh z
  rw [← heq]
  exact fun u => (killed_kernel hp s.e g (FPH.restrictOnto _ _ ex) u).symm

end Integral.Chart
