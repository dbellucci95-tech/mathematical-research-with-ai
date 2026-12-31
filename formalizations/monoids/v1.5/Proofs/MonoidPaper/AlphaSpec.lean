import MonoidPaper.Spec
/-! An integral, generator-level specification of the unbordered injection.
    Multiplication is represented by word concatenation. -/
namespace Mono
set_option autoImplicit false
universe u
variable {A T : Type u} {r x y : List A}

def Lin.sub (u v : Lin T) := Lin.add u (.neg v)

def rect (F : List A → List A → T) (a c b d : List A) : Lin T :=
  Lin.sub (Lin.sub (.gen (F a b)) (.gen (F a d)))
    (Lin.sub (.gen (F c b)) (.gen (F c d)))

/-- Additive span of products of two differences of congruent words.
    The final constructor allows equality of integral coefficient vectors. -/
inductive Square (x y : List A) : Lin (List A) → Prop where
| zero : Square x y .zero
| product {a c b d} : Rel x y a c → Rel x y b d →
    Square x y (rect (· ++ ·) a c b d)
| add {l t} : Square x y l → Square x y t → Square x y (.add l t)
| neg {l} : Square x y l → Square x y (.neg l)
| eqv {l t} : Square x y l → EqLin Eq l t → Square x y t

structure Box (x y r : List A) where
  a : List A
  c : List A
  b : List A
  d : List A
  left : Rel x y (a ++ r) (c ++ r)
  right : Rel x y (r ++ b) (r ++ d)

def alphaGen (z : Box x y r) : Lin (List A) :=
  rect (fun a b => a ++ r ++ b) z.a z.c z.b z.d
def outerGen (z : Box x y r) : Lin (List A × List A) :=
  rect Prod.mk z.a z.c z.b z.d
def PairRel (x y : List A) (a b : List A × List A) :=
  Rel x y a.1 b.1 ∧ Rel x y a.2 b.2

def AlphaSpec (x y r : List A) :=
  ∀ u : Lin (Box x y r), EqLin (Rel x y) (u.bind alphaGen) .zero ∧
    (Square x y (u.bind alphaGen) ↔ EqLin (PairRel x y) (u.bind outerGen) .zero)

end Mono
