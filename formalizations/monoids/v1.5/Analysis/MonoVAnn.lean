import MonoVProductFP
noncomputable section
namespace Integral
open TensorProduct Function LinearMap MulOpposite
universe u

variable {A : Type u} (x y r : List A) {K : Type u} [Ring K]

/-- A partially invertible integral endomorphism splits its kernel over the integers. -/
theorem zann (a : K) (s : K →ₗ[ℤ] K) (h : ∀ t, s (t*a) * a = t*a) :
    ∃ t : K →ₗ[ℤ] ker (multR a), ∀ z : ker (multR a), t z.val = z := by
  let t : K →ₗ[ℤ] ker (multR a) := {
    toFun := fun u => ⟨u - s (u*a),by
      change (u - s (u*a))*a = 0
      rw [sub_mul,h,sub_self]⟩
    map_add' := by
      intro b c
      apply Subtype.ext
      change (b+c) - s ((b+c)*a) = (b-s (b*a)) + (c-s (c*a))
      rw [add_mul,map_add,add_sub_add_comm]
    map_smul' := by
      intro n b
      apply Subtype.ext
      change n • b - s ((n • b)*a) = n • (b - s (b*a))
      rw [smul_mul_assoc,map_smul,smul_sub]
  }
  refine ⟨t,fun z => Subtype.ext ?_⟩
  have hz : z.val*a = 0 := z.property
  change z.val - s (z.val*a) = z.val
  rw [hz,map_zero,sub_zero]

abbrev AL := ker (multR (basisWord x y r))
abbrev AR := ker (multR (op (basisWord x y r)))
abbrev UL := LinearMap.range (multR (basisWord x y r))
abbrev VR := LinearMap.range (multR (op (basisWord x y r)))

def zselect (f : Presented x y → Presented x y) : R x y →ₗ[ℤ] R x y :=
  Finsupp.linearCombination ℤ (fun m => MonoidAlgebra.of ℤ _ (invFun f m))

theorem zselect_on (f : Presented x y → Presented x y) (m) :
    zselect x y f (MonoidAlgebra.of ℤ _ m) = MonoidAlgebra.of ℤ _ (invFun f m) := by
  change Finsupp.linearCombination _ _ (Finsupp.single m (1 : ℤ)) = _
  rw [Finsupp.linearCombination_single,one_smul]

theorem split_AL : ∃ t : R x y →ₗ[ℤ] AL x y r, ∀ z : AL x y r, t z.val = z := by
  let f : Presented x y → Presented x y := (· * word x y r)
  apply zann _ (zselect x y f)
  intro t
  induction t using MonoidAlgebra.induction_on with
  | hadd _ _ i j => rw [add_mul,map_add,add_mul,i,j]
  | hsmul _ _ i => rw [smul_mul_assoc,map_smul,smul_mul_assoc,i]
  | hM a =>
    unfold basisWord
    rw [← map_mul,zselect_on,← map_mul]
    exact congrArg (MonoidAlgebra.of ℤ _) (invFun_eq ⟨a,rfl⟩ : f (invFun f (f a)) = f a)

theorem split_AR : ∃ t : (R x y)ᵐᵒᵖ →ₗ[ℤ] AR x y r, ∀ z : AR x y r, t z.val = z := by
  let f : Presented x y → Presented x y := (word x y r * ·)
  let e := opLinearEquiv ℤ (M:=R x y)
  apply zann _ (e.toLinearMap.comp ((zselect x y f).comp e.symm.toLinearMap))
  intro t
  obtain ⟨t,rfl⟩ := op_surjective t
  change op (zselect x y f (basisWord x y r * t)) * _ = _
  rw [← op_mul,← op_mul]
  apply congrArg op
  induction t using MonoidAlgebra.induction_on with
  | hadd _ _ i j => rw [mul_add,map_add,mul_add,i,j]
  | hsmul _ _ i => rw [mul_smul_comm,map_smul,mul_smul_comm,i]
  | hM a =>
    unfold basisWord
    rw [← map_mul,zselect_on,← map_mul]
    exact congrArg (MonoidAlgebra.of ℤ _) (invFun_eq ⟨a,rfl⟩ : f (invFun f (f a)) = f a)
end Integral
