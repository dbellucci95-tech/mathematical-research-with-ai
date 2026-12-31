import MonoResolution
import MonoidPaper
import Mathlib.Algebra.MonoidAlgebra.Basic
noncomputable section
namespace Integral
open Mono MulOpposite Function
universe u
variable {A B C : Type u} (x y : List A)
def congruence : Setoid (List A) := ⟨Rel x y,Rel.same,fun h => h.flip,fun h k => h.chain k⟩
def Presented := Quotient (congruence x y)
def word : List A → Presented x y := Quotient.mk _
theorem word_onto : Surjective (word x y) := fun z => Quotient.exists_rep z
theorem word_eq {v w : List A} : word x y v = word x y w ↔ Rel x y v w :=
  ⟨@Quotient.exact _ (congruence x y) v w,@Quotient.sound _ (congruence x y) v w⟩
def prod (a b : Presented x y) : Presented x y :=
  Quotient.liftOn₂ a b (fun u v => word x y (u ++ v))
    (fun _ _ _ _ h k => (word_eq x y).mpr (rel_product h k))
instance instMon : Monoid (Presented x y) where
  mul := prod x y
  one := word x y []
  one_mul a := by obtain ⟨s,rfl⟩ := word_onto x y a; rfl
  mul_one a := by
    obtain ⟨s,rfl⟩ := word_onto x y a
    exact congrArg (word x y) (List.append_nil s)
  mul_assoc a b c := by
    obtain ⟨s,rfl⟩ := word_onto x y a
    obtain ⟨t,rfl⟩ := word_onto x y b
    obtain ⟨u,rfl⟩ := word_onto x y c
    exact congrArg (word x y) (List.append_assoc s t u)
theorem word_mul (v w : List A) : word x y (v ++ w) = word x y v * word x y w := rfl
abbrev R := MonoidAlgebra ℤ (Presented x y)
abbrev Pairs := Presented x y × (Presented x y)ᵐᵒᵖ
abbrev E := MonoidAlgebra ℤ (Pairs x y)
abbrev basisWord (v : List A) : R x y := MonoidAlgebra.of ℤ _ (word x y v)
abbrev pair (s t : List A) : Pairs x y := (word x y s,op (word x y t))
abbrev outer (s t : List A) : E x y := MonoidAlgebra.of ℤ _ (pair x y s t)
abbrev Free (B : Type u) := B →₀ E x y
def basic (b : Basis A B) : Free x y B := Finsupp.single b.2.1 (outer x y b.1 b.2.2)
def actPair : Pairs x y →* Module.End ℤ (R x y) where
  toFun := fun p => (LinearMap.mulLeft ℤ (MonoidAlgebra.of ℤ _ p.1)).comp
    (LinearMap.mulRight ℤ (MonoidAlgebra.of ℤ _ p.2.unop))
  map_one' := by
    apply LinearMap.ext
    intro w
    change MonoidAlgebra.of ℤ (Presented x y) 1 * (w * MonoidAlgebra.of ℤ (Presented x y) 1) = w
    rw [map_one,one_mul,mul_one]
  map_mul' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    apply LinearMap.ext
    intro w
    simp [Module.End.mul_apply,mul_assoc]
    conv_rhs => rw [← mul_assoc,MonoidAlgebra.single_mul_single,one_mul]
def rep : E x y →ₐ[ℤ] Module.End ℤ (R x y) := MonoidAlgebra.lift ℤ _ _ (actPair x y)
instance reg : Module (E x y) (R x y) := Module.compHom _ (rep x y).toRingHom
theorem act_value (s t : List A) (v : R x y) :
    outer x y s t • v = basisWord x y s * (v * basisWord x y t) := by
  change (MonoidAlgebra.lift ℤ _ _ (actPair x y) (MonoidAlgebra.of ℤ _ (pair x y s t))) v = _
  rw [MonoidAlgebra.lift_of]
  rfl
theorem action_word (s t v : List A) :
    outer x y s t • basisWord x y v = basisWord x y (s ++ v ++ t) := by
  rw [act_value,← mul_assoc]
  unfold basisWord
  rw [word_mul,word_mul]
  simp only [basisWord,map_mul]
theorem action_basic (s t : List A) (a : Basis A B) :
    outer x y s t • basic x y a = basic x y (act s t a) := by
  simp only [basic,Finsupp.smul_single,smul_eq_mul,act,outer,← map_mul]
  rfl
def Ordinary := FPH.All (E x y) (R x y)
def Semantic := ∀ {A : Type u} (x y : List A), FreeInfinity x y ↔ Ordinary x y
def Main := ∀ {A : Type u}, Listed A → ∀ x y : List A, Ordinary x y
end Integral
