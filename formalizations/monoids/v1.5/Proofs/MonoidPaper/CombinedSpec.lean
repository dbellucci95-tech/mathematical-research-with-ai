import MonoidPaper.BaseChangeSpec
/-! Full finite-alphabet target for the comparison, expressed in generators
    and coefficient tests indexed by the exterior contexts. -/
namespace Mono
set_option autoImplicit false
universe u
variable {A B : Type u} {r : List A}

abbrev Indexed (r : List A) (f : B → Delta r) := Frame r × ExtBasis f PUnit
def lifted (f : B → Delta r) (x y : List B) (a : ExtBasis f PUnit) :=
  generator (x.map f) (y.map f) (bigVertex f a)
def frameWord (e : Frame r) (w : List (Delta r)) : Lin (Block r) := .gen (e,w)
def represented (f : B → Delta r) (x y : List B) (z : Indexed r f) : Lin (Block r) :=
  (lifted f x y z.2).bind (frameWord z.1)
def frameFace (f : B → Delta r) (x y : List B) (z : Indexed r f) :
    Lin (Frame r × ExtBasis f B) :=
  (extFace f x y z.2).bind (fun t => .gen (z.1,t))
def FrameRel (f : B → Delta r) (x y : List B) (u v : Frame r × ExtBasis f B) :=
  u.1 = v.1 ∧ ExtRel f x y u.2 v.2

def FullComparisonSpec (l q r : List A) (p v : List (Delta r)) :=
  let f := fun t : Used p v => t.val
  let x := first p v
  let y := second p v
  ComparisonSpec l q r p v ∧
  BaseChangeSpec f x y ∧
  (∀ z, Ideal l q z → ∃ c : Lin (Indexed r f),
    EqLin Eq (z.bind decodeBlock) (c.bind (represented f x y))) ∧
  (∀ c : Lin (Indexed r f), ∃ z, Ideal l q z ∧
    EqLin Eq (z.bind decodeBlock) (c.bind (represented f x y))) ∧
  (∀ z, Ideal l q z → ∀ c : Lin (Indexed r f),
    EqLin Eq (z.bind decodeBlock) (c.bind (represented f x y)) →
      (EqLin (FrameRel f x y) (c.bind (frameFace f x y)) .zero ↔
       ∃ u : Lin (Box l q r), Square l q (z.sub (u.bind alphaGen))))
end Mono
