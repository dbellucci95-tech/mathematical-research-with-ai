import MonoVAug
noncomputable section
namespace Integral.Aug
open LinearMap Function
universe u v
variable {K H B : Type u} [Ring K] [Ring H] [Ring B] (d : Setup K H B)
  {M : Type u} [AddCommGroup M] [Module B M]

theorem proj_inner (k : K) (m : M) : proj d M (d.i k • m) = d.e k • proj d M m := by
  rw [← map_zsmul,eq_iff]
  apply AddSubgroup.subset_closure
  refine ⟨k - (d.e k : K),by rw [map_sub,map_intCast,Int.cast_id,sub_self],m,?_⟩
  rw [map_sub,map_intCast,sub_smul,Int.cast_smul_eq_zsmul]

def pair (M : Type u) [AddCommGroup M] [Module B M] : M →ₗ[ℤ] ℤ →ₗ[ℤ] Obj d M := {
  toFun := fun m => (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (proj d M m)
  map_add' := by intro m n; apply LinearMap.ext; intro z; simp [smul_add]
  map_smul' := by intro z m; apply LinearMap.ext; intro n; simp [smul_comm n z]
}

theorem pair_apply (m : M) (z : ℤ) : pair d M m z = z • proj d M m := rfl

theorem balanced (k : K) (m : M) (z : ℤ) :
    pair d M (d.i k • m) z = pair d M m (z * d.e k) := by
  rw [pair_apply,proj_inner,pair_apply,mul_smul]

theorem universal {Z : Type v} [AddCommGroup Z] (b : M →ₗ[ℤ] ℤ →ₗ[ℤ] Z)
    (bal : ∀ (k : K) (m : M) (z : ℤ), b (d.i k • m) z = b m (z * d.e k)) :
    ∃! l : Obj d M →ₗ[ℤ] Z, ∀ m z, l (pair d M m z) = b m z := by
  let f : M →ₗ[ℤ] Z := (LinearMap.applyₗ (1 : ℤ)).comp b
  have hf : killed d.i d.e M ≤ f.toAddMonoidHom.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨k,hk,m,rfl⟩
    change b (d.i k • m) 1 = 0
    rw [bal,hk,mul_zero,map_zero]
  have eq (m n : M) (h : proj d M m = proj d M n) : f m = f n := by
    have H : f (m-n) = 0 := hf ((eq_iff d m n).mp h)
    rwa [map_sub,sub_eq_zero] at H
  choose s hs using (onto d (M:=M))
  let l : Obj d M →ₗ[ℤ] Z := {
    toFun := fun a => f (s a)
    map_add' := by intro a c; rw [← map_add]; apply eq; rw [hs,map_add,hs,hs]
    map_smul' := by
      intro z a
      rw [RingHom.id_apply,← map_smul]
      apply eq
      rw [hs,map_zsmul,hs]
  }
  refine ⟨l,?_,?_⟩
  · intro m z
    have hl : l (proj d M m) = b m 1 := eq _ _ (hs _)
    rw [pair_apply,map_smul,hl,← map_smul,smul_eq_mul,mul_one]
  · intro g hg
    apply LinearMap.ext
    intro a
    obtain ⟨m,rfl⟩ := onto d a
    have hl : l (proj d M m) = b m 1 := eq _ _ (hs _)
    simpa only [pair_apply,one_smul,hl] using hg m 1
end Integral.Aug
