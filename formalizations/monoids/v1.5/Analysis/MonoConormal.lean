import MonoSemantic
noncomputable section
namespace Integral
open Mono Function LinearMap
universe u
variable {A B C : Type u} (x y : List A)

abbrev eps := induced x y (basisWord x y) (@aug A)
abbrev boundary := induced x y (basic x y) (@delta A)
abbrev relation := induced x y (basic x y) (face x y)
abbrev W := ker (boundary x y)

theorem eps_surj : Surjective (eps x y) := by
  obtain ⟨he,_,_,hs,_⟩ := presentation_prefix x y
  intro v
  obtain ⟨a,rfl⟩ := word_surj x y v
  obtain ⟨b,hb⟩ := hs a
  exact ⟨_,(induced_aug he b).trans ((word_iff x y _ _).mp hb)⟩

theorem eps_exact (u) : eps x y u = 0 ↔ ∃ z, boundary x y z = u := by
  obtain ⟨he,hd,_,_,h0,_⟩ := presentation_prefix x y
  obtain ⟨a,rfl⟩ := basic_surj x y u
  rw [induced_aug he]
  change val _ _ = val (basisWord x y) .zero ↔ _
  rw [← word_iff,h0]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨_,(induced_bi hd b).trans ((basic_iff _ _ _ _).mp hb)⟩
  · rintro ⟨z,hz⟩
    obtain ⟨b,rfl⟩ := basic_surj x y z
    exact ⟨b,(basic_iff _ _ _ _).mpr ((induced_bi hd b).symm.trans hz)⟩

theorem boundary_exact (u) : boundary x y u = 0 ↔ ∃ z, relation x y z = u := by
  obtain ⟨_,hd,hf,_,_,h1,_⟩ := presentation_prefix x y
  obtain ⟨a,rfl⟩ := basic_surj x y u
  rw [induced_bi hd]
  change val _ _ = val (basic x y) (.zero : Lin (Vert A)) ↔ _
  rw [← basic_iff,h1]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨_,(induced_bi hf b).trans ((basic_iff _ _ _ _).mp hb)⟩
  · rintro ⟨z,hz⟩
    obtain ⟨b,rfl⟩ := basic_surj x y z
    exact ⟨b,(basic_iff _ _ _ _).mpr ((induced_bi hf b).symm.trans hz)⟩

theorem deriv_exact (u) : u ∈ W x y ↔
    ∃ z, Mono.Ideal x y z ∧ val (basic x y) (z.bind deriv) = u := by
  obtain ⟨_,hd,_⟩ := presentation_prefix x y
  obtain ⟨a,rfl⟩ := basic_surj x y u
  rw [mem_ker,induced_bi hd]
  change val _ _ = val (basic x y) (.zero : Lin (Vert A)) ↔ _
  simp only [← basic_iff,(conormal_exact x y).2]

theorem deriv_zero (z) (hz : Mono.Ideal x y z) :
    val (basic x y) (z.bind deriv) = 0 ↔ Square x y z := by
  change _ = val (basic x y) (.zero : Lin (Edge A)) ↔ _
  rw [← basic_iff, (conormal_exact x y).1 z hz]

theorem finite_shift (hA : Listed A) (n : ℕ) :
    FPH.FP (E x y) (n+2) (R x y) ↔ FPH.FP (E x y) n (W x y) := by
  haveI := finite_listed hA
  exact FPH.two_shift _ _ (eps_surj x y) (eps_exact x y) n

theorem finite_two (hA : Listed A) : FPH.FP (E x y) 2 (R x y) :=
  (finite_shift x y hA 0).mpr
    (Module.Finite.of_surjective _ (FPH.restrictOnto _ _ (boundary_exact x y)))

theorem infinite_shift (hA : Listed A) : Ordinary x y ↔ FPH.All (E x y) (W x y) := by
  refine ⟨fun h n => (finite_shift x y hA n).mp (h _),fun h n => ?_⟩
  exact FPH.lower (FPH.lower ((finite_shift x y hA n).mpr (h n)))

theorem ordinary_of_inj (hA : Listed A)
    (hi : Injective (relation x y)) : Ordinary x y := by
  let f := FPH.restrictKer _ _ (boundary_exact x y)
  let e := LinearEquiv.ofBijective f
    ⟨fun _ _ h => hi (congrArg Subtype.val h),FPH.restrictOnto _ _ (boundary_exact x y)⟩
  exact (infinite_shift x y hA).mpr fun n =>
    FPH.retract_fp e.symm.toLinearMap e.toLinearMap e.apply_symm_apply (FPH.proj_all n)

theorem ordinary_of_face (hA : Listed A) (hi : ∀ c : Lin (Vert A),
    EqLin (BasisRel x y) (c.bind (face x y)) .zero → EqLin (BasisRel x y) c .zero) :
    Ordinary x y := by
  apply ordinary_of_inj x y hA
  apply (injective_iff_map_eq_zero _).mpr
  intro u
  obtain ⟨a,rfl⟩ := basic_surj x y u
  obtain ⟨_,_,hf,_⟩ := presentation_prefix x y
  rw [induced_bi hf]
  exact fun h => (basic_iff _ _ _ _).mp (hi _ ((basic_iff _ _ _ _).mpr h))
end Integral
