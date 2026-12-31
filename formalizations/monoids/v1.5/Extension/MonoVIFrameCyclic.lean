import MonoVIFrame
noncomputable section
namespace Integral.Chart
open Mono Function Finsupp
universe u

variable {A : Type u} (x y : List A)

def rel : E x y →ₗ[E x y] W x y :=
  ((relation x y).comp (lsingle PUnit.unit)).codRestrict (W x y)
    (fun _ => (boundary_exact x y _).mpr ⟨_,rfl⟩)

theorem rel_surj : Surjective (rel x y) := by
  intro u
  obtain ⟨v,hv⟩ := (boundary_exact x y _).mp u.property
  refine ⟨v PUnit.unit,Subtype.ext ?_⟩
  change relation x y (single PUnit.unit (v PUnit.unit)) = u.val
  rw [← hv]
  apply congrArg
  ext i
  cases i
  simp

def coeff (v : Vert A) := outer x y v.1 v.2.2

theorem rel_face (v : Vert A) : (rel x y (coeff x y v)).val = val (basic x y) (face x y v) := by
  rcases v with ⟨s,⟨⟩,t⟩
  exact induced_bi (presentation_prefix x y).2.2.1 (.gen (s,PUnit.unit,t))

theorem rel_cycle (c : Lin (Vert A)) :
    rel x y (val (coeff x y) c) = cycle (generator_ideal x y c) := by
  apply Subtype.ext
  change (rel x y _).val = D x y (val mon _)
  rw [D_val,(basic_iff _ _ _ _).mp (generator_derivative x y c),bind_val]
  induction c with
  | zero => simp [val]
  | gen i => exact rel_face _ _ i
  | add _ _ h k => simp only [val,map_add,Submodule.coe_add,h,k]
  | neg _ h => simp only [val,map_neg,Submodule.coe_neg,h]

theorem coeff_surj : Surjective (val (coeff x y)) := by
  intro v
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨.zero,rfl⟩
  | add _ _ h k =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := k
    exact ⟨.add a b,rfl⟩
  | single a n =>
    obtain ⟨s,t,rfl⟩ := pair_surj x y a
    obtain ⟨z,h⟩ := scale_val (coeff x y) (s,PUnit.unit,t) n
    refine ⟨z,h.trans ?_⟩
    change n • (single (pair x y s t) (1:ℤ)) = _
    rw [smul_single,smul_eq_mul,mul_one]

section
variable {B K I M N : Type u} [Ring B] [Ring K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module B N] {a : B}
  (d : FreeImage a K I) (g : K →ₗ[K] M)

def transport : B →ₗ[B] Induced.Tensor d.frame M :=
  (Induced.onMap d.frame g).comp
    (d.regular.symm.toLinearMap.comp (multR a).rangeRestrict)

theorem transport_surj (h : Surjective g) : Surjective (transport d g) := by
  have j : Surjective (Induced.onMap d.frame g) := mapRange_surjective g (map_zero g) h
  have k : Surjective (multR a).rangeRestrict := by rintro ⟨_,u,rfl⟩; exact ⟨u,rfl⟩
  exact j.comp (d.regular.symm.surjective.comp k)

theorem transport_single (z : B) (i : I) (k : K)
    (h : (d.iso (single i k)).val = z * a) :
    Induced.coord d.frame (transport d g z) = single i (g k) := by
  have he : d.iso.symm ((multR a).rangeRestrict z) = single i k :=
    d.iso.symm_apply_eq.mpr (Subtype.ext h.symm)
  change mapRange g (map_zero g) (d.iso.symm ((multR a).rangeRestrict z)) = _
  rw [he,mapRange_single]

theorem compare (hg : Surjective g) (w : B →ₗ[B] N) (hw : Surjective w)
    (h : ∀ b, w b = 0 ↔ transport d g b = 0) :
    Nonempty (Induced.Tensor d.frame M ≃ₗ[B] N) := by
  have e : LinearMap.ker w = LinearMap.ker (transport d g) := Submodule.ext h
  exact ⟨(LinearMap.quotKerEquivOfSurjective (transport d g) (transport_surj d g hg)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (e.symm)).trans
      (LinearMap.quotKerEquivOfSurjective w hw))⟩
end
end Integral.Chart
