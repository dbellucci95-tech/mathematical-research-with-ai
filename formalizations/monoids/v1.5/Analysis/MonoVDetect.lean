import MonoVInduced
noncomputable section
namespace Induced
open FPH Function LinearMap Finsupp
universe u

variable {K B I : Type u} [Ring K] [Ring B] (d : Frame B K I)
  {M : Type u} [AddCommGroup M] [Module K M]

theorem detects_fg [Nonempty I] [Module.Finite B (Tensor d M)] : Module.Finite K M := by
  classical
  obtain ⟨r,f,hf⟩ := Module.Finite.exists_fin' B (Tensor d M)
  let v (i : Fin r) : I →₀ M := f (Pi.single i (1 : B))
  let J := Σ i : Fin r, ↥(v i).support
  let g : (J →₀ K) →ₗ[K] M := Finsupp.linearCombination K (fun j => v j.1 j.2)
  have gen (a : B) (i : Fin r) (j : I) : (induced d a (v i)) j ∈ LinearMap.range g := by
    have aux (w : I →₀ M) (hw : ∀ t, w t ∈ LinearMap.range g) :
        (induced d a w) j ∈ LinearMap.range g := by
      induction w using Finsupp.induction with
      | zero => rw [map_zero,Finsupp.zero_apply]; exact Submodule.zero_mem _
      | @single_add t m w ht hm ih =>
        rw [map_add,induced_single,Finsupp.add_apply,term_apply]
        apply Submodule.add_mem
        · apply Submodule.smul_mem
          have HH := hw t
          rwa [Finsupp.add_apply,single_eq_same,not_mem_support_iff.mp ht,add_zero] at HH
        · apply ih
          intro z
          by_cases h : z = t
          · rw [h,not_mem_support_iff.mp ht]; exact Submodule.zero_mem _
          · simpa only [Finsupp.add_apply,single_eq_of_ne (Ne.symm h),zero_add] using hw z
    apply aux
    intro t
    by_cases h : t ∈ (v i).support
    · exact ⟨single ⟨i,t,h⟩ 1,by unfold g; rw [linearCombination_single,one_smul]⟩
    · rw [not_mem_support_iff.mp h]
      exact Submodule.zero_mem _
  apply Module.Finite.of_surjective g
  intro m
  let j : I := Classical.arbitrary I
  obtain ⟨c,hc⟩ := hf (single j m)
  let ev : Tensor d M →+ M := Finsupp.applyAddHom j
  have H (z : Fin r → B) : ev (f z) ∈ LinearMap.range g := by
    rw [← Finset.univ_sum_single z,map_sum]
    rw [map_sum]
    apply Submodule.sum_mem
    intro i _
    have eq : Pi.single i (z i) = z i • (Pi.single i (1:B) : Fin r → B) := by
      funext t
      by_cases ht : t = i
      · subst t; simp
      · simp [Pi.single_eq_of_ne ht]
    rw [eq,map_smul]
    exact gen (z i) i j
  have h := H c
  rw [hc] at h
  change (single j m : I →₀ M) j ∈ LinearMap.range g at h
  rw [single_eq_same] at h
  exact h

/-- Detection uses one fewer degree on the image of the free rank-one module. -/
theorem detects [Nonempty I] {n : ℕ} (a : FP B n (Tensor d K)) (m : FP B (n+1) (Tensor d M)) :
    FP K (n+1) M := by
  induction n generalizing M with
  | zero =>
    haveI := finite_of_fp m
    haveI := detects_fg d (M:=M)
    obtain ⟨k,f,hf⟩ := Module.Finite.exists_fin' K M
    have ex : FPH.Exact (ker f).subtype f :=
      ⟨Subtype.val_injective,hf,fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩,fun ⟨z,e⟩ => e ▸ mem_ker.mp z.property⟩⟩
    haveI := finite_of_fp (FPH.kernel (Induced.exact d ex) ((transport d).powers a k) m)
    exact succ_of f hf (detects_fg d (M:=ker f))
  | succ n ih =>
    haveI := finite_of_fp m
    haveI := detects_fg d (M:=M)
    obtain ⟨k,f,hf⟩ := Module.Finite.exists_fin' K M
    have ex : FPH.Exact (ker f).subtype f :=
      ⟨Subtype.val_injective,hf,fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩,fun ⟨z,e⟩ => e ▸ mem_ker.mp z.property⟩⟩
    exact succ_of f hf (ih (lower a) (FPH.kernel (Induced.exact d ex) ((transport d).powers a k) m))
end Induced
