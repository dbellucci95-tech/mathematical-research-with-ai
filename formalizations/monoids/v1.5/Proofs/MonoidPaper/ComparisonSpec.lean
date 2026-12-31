import MonoidPaper.ConormalSpec
import MonoidPaper.Coordinates
/-! Unbordered comparison over the full return alphabet.
    Frames are the two exterior words indexing the abelian direct sum. -/
namespace Mono
set_option autoImplicit false
universe u
variable {A : Type u} {r : List A}

abbrev Frame (r : List A) :=
  {l : List A // Initial r l} × {q : List A // Terminal r q}
abbrev Block (r : List A) := Frame r × List (Delta r)

def pack (z : Block r) := inContext z.1.1.val r z.1.2.val z.2
def encodeBlock (z : Block r) : Lin (List A) := .gen (pack z)

open scoped Classical in
noncomputable def decodeBlock (w : List A) : Lin (Block r) :=
  if h : ∃ z : Block r, pack z = w then .gen (Classical.choose h) else .zero

def BlockRel (p v : List (Delta r)) (z w : Block r) :=
  z.1 = w.1 ∧ Rel p v z.2 w.2
def BlockIdeal (p v : List (Delta r)) (z : Lin (Block r)) :=
  EqLin (BlockRel p v) z .zero

inductive BlockSquare (p v : List (Delta r)) : Lin (Block r) → Prop where
| zero : BlockSquare p v .zero
| product (e : Frame r) {a c b d} : Rel p v a c → Rel p v b d →
    BlockSquare p v (rect (fun s t => (e,s ++ t)) a c b d)
| add {l t} : BlockSquare p v l → BlockSquare p v t → BlockSquare p v (.add l t)
| neg {l} : BlockSquare p v l → BlockSquare p v (.neg l)
| eqv {l t} : BlockSquare p v l → EqLin Eq l t → BlockSquare p v t

def ComparisonSpec (x y r : List A) (p v : List (Delta r)) :=
  AlphaSpec x y r ∧
  (∀ z, Ideal x y z → BlockIdeal p v (z.bind decodeBlock)) ∧
  (∀ z, Square x y z → BlockSquare p v (z.bind decodeBlock)) ∧
  (∀ z, BlockIdeal p v z → ∃ w, Ideal x y w ∧ EqLin Eq (w.bind decodeBlock) z) ∧
  (∀ z, Ideal x y z → (BlockSquare p v (z.bind decodeBlock) ↔
    ∃ u : Lin (Box x y r), Square x y (z.sub (u.bind alphaGen))))
end Mono
