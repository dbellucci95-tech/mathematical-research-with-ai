import MonoidVIComplete

/-! A second derivation through the original three-case induction.
This route does not use any of the special-family shortcuts. -/
namespace Integral
universe u

theorem direct : Mono.Goal.{u} := by
  apply Mono.conditional_main
  · intro A h x y ne e
    obtain ⟨w,k,p,s⟩ := Mono.Power.primitive_side ne e
    exact Mono.Power.kernel_resolution h s p.1 (special_kernel p s)
  · intro A h x y _ nx ny nc
    exact Mono.Signed.incompressible_resolution h nx ny nc
  · intro A h x y r a b enc ne c
    exact free_of_ordinary ((Chart.ordinary h enc ne).mpr (ordinary_of_free c))

theorem resolution {A : Type u} (ha : Mono.Listed A) (x y : List A) :
    FPH.Resolution (E x y) (R x y) :=
  FPH.all_iff_resolution.mp (ordinary_of_free (direct ha x y))
end Integral
