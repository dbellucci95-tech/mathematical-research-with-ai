import MonoVTransport
noncomputable section
namespace FPH
open LinearMap Function
universe u
variable {R : Type u} [Ring R]
  {L M N : Type u} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {i : L →ₗ[R] M} {p : M →ₗ[R] N}

/-- The splitting is only integral. No equivariant section is needed. -/
theorem zsplit (h : Exact i p) [Module.Projective ℤ N] :
    ∃ (t : M →ₗ[ℤ] L) (s : N →ₗ[ℤ] M),
      (∀ a, t (i a) = a) ∧ (∀ b, p (s b) = b) ∧
      (∀ m, i (t m) + s (p m) = m) := by
  obtain ⟨s,hs⟩ := Module.projective_lifting_property (p.restrictScalars ℤ) LinearMap.id h.onto
  have ps (b) : p (s b) = b := DFunLike.congr_fun hs b
  choose t ht using fun m => (h.im (m - s (p m))).mp (by rw [map_sub,ps,sub_self])
  let a : M →ₗ[ℤ] L := {
    toFun := t
    map_add' := by
      intro x y
      apply h.inj
      rw [ht,map_add i,ht,ht,map_add,map_add,add_sub_add_comm]
    map_smul' := by
      intro n x
      apply h.inj
      rw [ht,RingHom.id_apply,map_zsmul i,ht,map_zsmul,map_zsmul,smul_sub]
  }
  refine ⟨a,s,?_,ps,fun m => (congrArg (· + s (p m)) (ht m)).trans (sub_add_cancel _ _)⟩
  intro l
  apply h.inj
  change i (t (i l)) = _
  rw [ht,(h.im _).mpr ⟨_,rfl⟩,map_zero,sub_zero]

theorem exact_of_zsplit (t : M →ₗ[ℤ] L) (s : N →ₗ[ℤ] M)
    (ti : ∀ a, t (i a) = a) (ps : ∀ b, p (s b) = b)
    (decomp : ∀ m, i (t m) + s (p m) = m) : Exact i p := by
  refine ⟨LeftInverse.injective ti,RightInverse.surjective ps,?_⟩
  intro m
  constructor
  · intro hm
    have d := decomp m
    rw [hm,map_zero,add_zero] at d
    exact ⟨_,d⟩
  · rintro ⟨a,rfl⟩
    have d := decomp (i a)
    rw [ti] at d
    have z := add_left_cancel (d.trans (add_zero _).symm)
    exact (ps _).symm.trans ((congrArg p z).trans (map_zero p))

theorem zker {k : ℕ} [Module.Free ℤ R] (f : (Fin k → R) →ₗ[R] N) (hf : Surjective f)
    (a : Module.Projective ℤ N) : Module.Projective ℤ (ker f) := by
  have seq : Exact (ker f).subtype f :=
    ⟨Subtype.val_injective,hf,fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩,fun ⟨z,e⟩ => e ▸ mem_ker.mp z.property⟩⟩
  obtain ⟨t,_,h,_⟩ := zsplit seq
  exact Module.Projective.of_split ((ker f).subtype.restrictScalars ℤ) t (LinearMap.ext h)
end FPH
