import MonoVIFrame
import MonoVIFrameWords
noncomputable section
namespace Integral.Chart
open Mono Function Finsupp MulOpposite

universe u

variable {A L : Type u} {r : List A} (f : L → Delta r) (p q : List L)
def direct (Y : Type u) [Monoid Y] : System (MonoidAlgebra ℤ Y) Y := ⟨AddEquiv.refl _⟩
def opposite (Y : Type u) [Monoid Y] : System (MonoidAlgebra ℤ Y)ᵐᵒᵖ Y :=
  ⟨opAddEquiv.symm⟩

abbrev pt {Y : Type u} [Monoid Y] := MonoidAlgebra.of ℤ Y

variable {Y : Type u} [Monoid Y]
theorem dot (x y : Y) : (direct Y).g x * (direct Y).g y = (direct Y).g (x*y) :=
  (map_mul pt x y).symm
theorem rdot (x y : Y) : (opposite Y).g x * (opposite Y).g y = (opposite Y).g (y*x) :=
  (congrArg op (map_mul pt y x)).symm

/-- Left principal ideal, with explicit monomial action and arbitrary f. -/
theorem left_chart (hf : OneToOne f) :
    ∃ d : FreeImage (basisWord (full f p) (full f q) r) (R p q) (LI f p q),
    ∀ i t, (d.iso (single i (pt t))).val = pt (lc f p q (i,t)) := by
  refine chart (direct (World f p q)) (direct (Presented p q)) (lc f p q)
    (lc_inj f p q hf) ?_ ?_ ?_
  · intro i t
    obtain ⟨z,e⟩ := lc_mem f p q i t
    refine ⟨pt z,?_⟩
    change pt z * pt (name f p q r) = pt (lc f p q (i,t))
    rw [e,map_mul]
  · intro z
    obtain ⟨i,t,e⟩ := lc_hits f p q z
    exact ⟨i,t,(map_mul pt z _).symm.trans (congrArg pt e)⟩
  · intro t
    obtain ⟨v,rfl⟩ := word_onto _ _ t
    refine ⟨(direct _).g (name f p q (expand (v.map f))),fun i u => ?_⟩
    rw [dot,embedding_single,dot,lc_mul]

/-- Right principal ideal in the opposite ring. Its inner action uses the
left lift t♯ defined by t♯ r = r t. -/
theorem right_chart (hf : OneToOne f) :
    ∃ d : FreeImage (op (basisWord (full f p) (full f q) r)) (R p q)ᵐᵒᵖ (RI f p q),
    ∀ i t, (d.iso (single i (op (pt t)))).val = op (pt (rc f p q (i,t))) := by
  refine chart (opposite (World f p q)) (opposite (Presented p q)) (rc f p q)
    (rc_inj f p q hf) ?_ ?_ ?_
  · intro i t
    obtain ⟨z,e⟩ := rc_mem f p q i t
    refine ⟨op (pt z),?_⟩
    change op (pt z) * op (pt (name f p q r)) = op (pt (rc f p q (i,t)))
    rw [e,map_mul,op_mul]
  · intro z
    obtain ⟨i,t,e⟩ := rc_hits f p q z
    refine ⟨i,t,?_⟩
    change op (pt z) * op (pt (name f p q r)) = op (pt (rc f p q (i,t)))
    rw [← e,map_mul,op_mul]
  · intro t
    obtain ⟨v,rfl⟩ := word_onto _ _ t
    refine ⟨(opposite _).g (name f p q (sharp f v)),fun i u => ?_⟩
    rw [rdot,embedding_single,rdot,rc_mul]

section
variable {x y : List A} {a b : List (Delta r)}

/-- Both principal modules in the ordinary integral ring of the presented
monoid carry outer actions, commuting with the inner regular action.
Their ranks need not be finite. -/
theorem principal_frames (enc : Encodes x y r a b) :
    let g : Used a b → Delta r := Subtype.val
    let B := R (first a b) (second a b)
    (∃ d : Induced.Frame (R x y) B (LI g (first a b) (second a b)),
      Nonempty (Induced.Tensor d B ≃ₗ[R x y] UL x y r)) ∧
    (∃ d : Induced.Frame (R x y)ᵐᵒᵖ Bᵐᵒᵖ (RI g (first a b) (second a b)),
      Nonempty (Induced.Tensor d Bᵐᵒᵖ ≃ₗ[(R x y)ᵐᵒᵖ] VR x y r)) := by
  let g : Used a b → Delta r := Subtype.val
  have inj : OneToOne g := fun _ _ h => Subtype.ext h
  have ex : x = full g (first a b) := by
    rw [enc.2.2.1]
    simp only [full,g,first,List.attachWith_map_subtype_val]
  have ey : y = full g (second a b) := by
    rw [enc.2.2.2]
    simp only [full,g,second,List.attachWith_map_subtype_val]
  subst x y
  obtain ⟨l,_⟩ := left_chart g (first a b) (second a b) inj
  obtain ⟨v,_⟩ := right_chart g (first a b) (second a b) inj
  exact ⟨⟨l.frame,⟨l.regular⟩⟩,⟨v.frame,⟨v.regular⟩⟩⟩

end
end Integral.Chart
