import MonoidPaper.Alphabet
/-! Generators for the extended conormal module. An exterior pair indexes
    the copies of the smaller relation module, modulo the large congruence. -/
namespace Mono
set_option autoImplicit false
universe u
variable {B D T : Type u} {f : B → D}

abbrev Outer (f : B → D) :=
  {s : List D // Stop f s.reverse} × {t : List D // Stop f t}
abbrev ExtBasis (f : B → D) (T : Type u) := Outer f × Basis B T

def ExtRel (f : B → D) (x y : List B) (a b : ExtBasis f T) :=
  Rel (x.map f) (y.map f) a.1.1.val b.1.1.val ∧
  Rel (x.map f) (y.map f) a.1.2.val b.1.2.val ∧ BasisRel x y a.2 b.2

def bigVertex (f : B → D) (a : ExtBasis f PUnit) : Vert D :=
  (a.1.1.val ++ a.2.1.map f,PUnit.unit,a.2.2.2.map f ++ a.1.2.val)
def bigEdge (f : B → D) (a : ExtBasis f B) : Edge D :=
  (a.1.1.val ++ a.2.1.map f,f a.2.2.1,a.2.2.2.map f ++ a.1.2.val)
def extFace (f : B → D) (x y : List B) (a : ExtBasis f PUnit) : Lin (ExtBasis f B) :=
  (face x y a.2).bind (fun e => .gen (a.1,e))

def BaseChangeSpec (f : B → D) (x y : List B) :=
  (∀ a b, BasisRel (x.map f) (y.map f) (bigVertex f a) (bigVertex f b) ↔ ExtRel f x y a b) ∧
  (∀ a b, BasisRel (x.map f) (y.map f) (bigEdge f a) (bigEdge f b) ↔ ExtRel f x y a b) ∧
  (∀ v : Vert D, ∃ a, bigVertex f a = v) ∧
  (∀ c : Lin (ExtBasis f PUnit),
    Square (x.map f) (y.map f) (c.bind (fun a =>
      generator (x.map f) (y.map f) (bigVertex f a))) ↔
    EqLin (ExtRel f x y) (c.bind (extFace f x y)) .zero)
end Mono
