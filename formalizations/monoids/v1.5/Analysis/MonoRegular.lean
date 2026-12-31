import MonoConormal
noncomputable section
namespace Integral
open Mono Function LinearMap MulOpposite
universe u
variable {A R₀ P Q : Type u} [Ring R₀] [AddCommGroup P] [Module R₀ P]
  [AddCommGroup Q] [Module R₀ Q]

def Good (K : Type u) [Ring K] (T : Type u) [AddCommGroup T] [Module K T] :=
  Module.Finite K T ∧ Module.Projective K T

theorem good_split [Module.Projective R₀ P] [Module.Finite R₀ P] (i : Q →ₗ[R₀] P)
    (r : P →ₗ[R₀] Q) (h : ∀ q, r (i q) = q) : Good R₀ Q :=
  ⟨Module.Finite.of_surjective r (fun q => ⟨_,h q⟩),
   Module.Projective.of_split i r (LinearMap.ext h)⟩

theorem regular_maps [Module.Projective R₀ P] [Module.Finite R₀ P]
    [Module.Projective R₀ Q] [Module.Finite R₀ Q]
    (f : P →ₗ[R₀] Q) (g : Q →ₗ[R₀] P) (h : ∀ z, f (g (f z)) = f z) :
    Good R₀ (range f) ∧ Good R₀ (ker f) := by
  constructor
  · apply good_split (range f).subtype (f.rangeRestrict.comp g)
    rintro ⟨_,z,rfl⟩
    exact Subtype.ext (h z)
  · let r : P →ₗ[R₀] ker f := (LinearMap.id - g.comp f).codRestrict (ker f) (by
      intro z
      rw [mem_ker]
      change f (z - g (f z)) = 0
      rw [map_sub,h,sub_self])
    apply good_split (ker f).subtype r
    intro z
    apply Subtype.ext
    change z.val - g (f z.val) = z.val
    rw [mem_ker.mp z.property,map_zero,sub_zero]

abbrev multR (t : R₀) : R₀ →ₗ[R₀] R₀ := LinearMap.mulRight R₀ t
theorem outer_one_side {X Y : R₀} (h : X * Y * X = X) :
    Good R₀ (range (multR X)) ∧ Good R₀ (ker (multR X)) := by
  apply regular_maps (multR X) (multR Y)
  intro z
  change z * X * Y * X = z * X
  rw [mul_assoc z _ Y,mul_assoc z _ X,h]

def Four (X : R₀) :=
    (Good R₀ (range (multR X)) ∧ Good R₀ (ker (multR X))) ∧
    (Good R₀ᵐᵒᵖ (range (multR (op X))) ∧ Good R₀ᵐᵒᵖ (ker (multR (op X))))

theorem four_projectives {X Y : R₀} (h : X * Y * X = X) : Four X :=
  ⟨outer_one_side h,outer_one_side (Y:=op Y)
    (by simpa only [op_mul,← mul_assoc] using congrArg op h)⟩

variable {x y r : List A} {p v : List (Delta r)}

theorem regular_ring (h : RegularSpec x y r) : ∃ Y : R x y,
    basisWord x y r * Y * basisWord x y r = basisWord x y r ∧
    IsIdempotentElem (Y * basisWord x y r) ∧ IsIdempotentElem (basisWord x y r * Y) := by
  obtain ⟨w,h,hl,hr,_⟩ := h
  refine ⟨basisWord x y w,?_,?_,?_⟩
  · simpa only [basisWord,word_mul,map_mul] using
      congrArg (MonoidAlgebra.of ℤ _) ((word_eq x y).mpr h)
  · unfold IsIdempotentElem
    simpa only [basisWord,word_mul,map_mul] using
      congrArg (MonoidAlgebra.of ℤ _) ((word_eq x y).mpr hl)
  · unfold IsIdempotentElem
    simpa only [basisWord,word_mul,map_mul] using
      congrArg (MonoidAlgebra.of ℤ _) ((word_eq x y).mpr hr)

theorem empty_outer (enc : Encodes x y r p v) (ne : first p v ≠ second p v)
    (e : first p v = [] ∨ second p v = []) : Four (basisWord x y r) := by
  obtain ⟨_,h,_⟩ := regular_ring (empty_side_regular enc ne e)
  exact four_projectives h
end Integral
