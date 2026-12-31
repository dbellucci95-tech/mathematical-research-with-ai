import MonoVAugUniversal
noncomputable section
namespace Integral.Aug
open TensorProduct Function LinearMap
universe u
variable {K H B : Type u} [Ring K] [Ring H] [Ring B] (d : Setup K H B)
  {M : Type u} [AddCommGroup M] [Module B M]

theorem powers (b : FreeOver d.i B) (k : ℕ) : FreeOver d.i (Fin k → B) := by
  letI := Module.compHom B d.i
  haveI : Module.Free K B := b
  exact (inferInstance : Module.Free K (Fin k → B))

def transport (b : FreeOver d.i B) : FPH.Transport B H where
  obj := space d
  adm := ProjOver d.i
  regular := over_proj b
  power := fun k => over_proj (powers d b k)
  syzygy := fun f hf a => over_kernel (over_proj (powers d b _)) a f hf
  zero := by
    refine subsingleton_of_forall_eq (proj d (Fin 0 → B) 0) ?_
    intro z
    obtain ⟨m,rfl⟩ := onto d z
    rw [Subsingleton.elim m 0]
  exact := fun h a => ⟨_,_,descend_exact d h a⟩

/-- Identification of the regular tensor term, with no freeness assumption on H. -/
theorem regular (p : B →+* H) (pi : ∀ k, p (d.i k) = (d.e k : H))
    (pj : ∀ h, p (d.j h) = h)
    (span : ∀ (P : B → Prop), P 0 → (∀ a b, P a → P b → P (a+b)) →
        (∀ k h, P (d.i k * d.j h)) → ∀ b, P b) :
    ∃ t : H ≃ₗ[H] Obj d B, ∀ h, t h = proj d B (d.j h) := by
  let t : H →ₗ[H] Obj d B :=
    { (proj d B).comp d.j.toAddMonoidHom with
      map_smul' := by
        intro a h
        change proj d B (d.j (a*h)) = a • proj d B (d.j h)
        rw [map_mul,← proj_smul]
        rfl }
  have ht (h) : t h = proj d B (d.j h) := rfl
  have hk : killed d.i d.e B ≤ p.toAddMonoidHom.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨k,h,m,rfl⟩
    change p (d.i k * m) = 0
    rw [map_mul,pi,h,Int.cast_zero,zero_mul]
  have hsurj : Surjective t := by
    intro z
    obtain ⟨b,rfl⟩ := onto d z
    apply span (fun a => ∃ h, t h = proj d B a) _ _ _ b
    · exact ⟨0,by rw [map_zero,map_zero]⟩
    · rintro a b ⟨x,hx⟩ ⟨y,hy⟩
      exact ⟨x+y,by rw [map_add,hx,hy,map_add]⟩
    · intro k h
      exact ⟨d.e k • h,by rw [map_zsmul,ht,← proj_inner]; rfl⟩
  have hinj : Injective t := by
    apply (injective_iff_map_eq_zero _).mpr
    intro h hh
    have H : p (d.j h) = 0 := hk ((zero_iff d _).mp hh)
    rwa [pj] at H
  exact ⟨LinearEquiv.ofBijective t ⟨hinj,hsurj⟩,ht⟩

theorem fp (b : FreeOver d.i B) (a : ProjOver d.i M) {n : ℕ}
    (m : FPH.FP B n M) (g : H ≃ₗ[H] Obj d B) : FPH.FP H n (Obj d M) :=
  (transport d b).preserves a
    (FPH.retract_fp g.symm.toLinearMap g.toLinearMap g.apply_symm_apply (FPH.proj_all n)) m
end Integral.Aug
