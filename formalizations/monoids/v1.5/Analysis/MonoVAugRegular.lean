import MonoVAugFP
noncomputable section
namespace Integral.Aug
open TensorProduct Function LinearMap
universe u
variable {K H B : Type u} [Ring K] [Ring H] [Ring B] (d : Setup K H B)
  {M : Type u} [AddCommGroup M] [Module B M]

theorem tensor_regular (t : K ⊗[ℤ] H ≃ₐ[ℤ] B)
    (ht : ∀ k h, t (k ⊗ₜ[ℤ] h) = d.i k * d.j h) :
    ∃ f : H ≃ₗ[H] Obj d B, ∀ h, f h = proj d B (d.j h) := by
  let f := (Algebra.ofId ℤ H).comp d.e.toIntAlgHom
  have hc : ∀ k h, Commute (f k) (AlgHom.id ℤ H h) :=
    fun k h => Algebra.commutes (d.e k) h
  let q := Algebra.TensorProduct.lift f (AlgHom.id ℤ H) hc
  let p := (q.comp t.symm.toAlgHom).toRingHom
  have hp (k : K) (h : H) : p (d.i k * d.j h) = (d.e k : H) * h := by
    change q (t.symm (d.i k * d.j h)) = _
    rw [← ht,t.symm_apply_apply]
    exact Algebra.TensorProduct.lift_tmul f (AlgHom.id ℤ H) hc k h
  apply regular d p
  · intro k
    simpa only [map_one,mul_one] using hp k 1
  · intro h
    simpa only [map_one,Int.cast_one,one_mul] using hp 1 h
  · intro P hz ha hm b
    obtain ⟨b,rfl⟩ := t.surjective b
    induction b using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact hz
    | add _ _ i j => rw [map_add]; exact ha _ _ i j
    | tmul k h => rw [ht]; exact hm _ _

theorem tensor_fp (t : K ⊗[ℤ] H ≃ₐ[ℤ] B)
    (ht : ∀ k h, t (k ⊗ₜ[ℤ] h) = d.i k * d.j h)
    (b : FreeOver d.i B) (a : ProjOver d.i M) {n : ℕ}
    (m : FPH.FP B n M) : FPH.FP H n (Obj d M) :=
  fp d b a m (tensor_regular d t ht).choose
end Integral.Aug
