import GraphPaper.Defs

namespace SC.Width
open scoped Classical
abbrev Vert := Nat → Prop
abbrev Lab := Nat → Nat
abbrev Edge := Nat → Nat → Prop
def Small (V : Vert) := ∀ i j, V i → V j → i = j
def Join (l : Lab) (a b i j : Nat) :=
  (l i = a ∧ l j = b) ∨ (l i = b ∧ l j = a)
def relab (l : Lab) (a b i : Nat) := if l i = a then b else l i

/-- Labelled expression semantics. Empty operands are permitted as identities
    so that vertex deletion does not require rebuilding the expression. -/
inductive Builds (k : Nat) (lin : Bool) : Vert → Lab → Edge → Prop where
| base {V l E} : Small V → (∀ i, V i → l i < k) → (∀ i, V i → ¬ E i i) → Builds k lin V l E
| union {U V l m E F} : Builds k lin U l E → Builds k lin V m F →
    (∀ i, U i → ¬ V i) → (lin = true → Small U ∨ Small V) →
    Builds k lin (fun i => U i ∨ V i) (fun i => if U i then l i else m i)
      (fun i j => U i ∧ U j ∧ E i j ∨ V i ∧ V j ∧ F i j)
| rename {V l E a b} : Builds k lin V l E → a < k → b < k →
    Builds k lin V (relab l a b) E
| join {V l E a b} : Builds k lin V l E → a < k → b < k → a ≠ b →
    Builds k lin V l (fun i j => E i j ∨ Join l a b i j)
| ext {U V l m E F} : Builds k lin U l E → (∀ i, U i ↔ V i) →
    (∀ i, V i → l i = m i) → (∀ i j, V i → V j → (E i j ↔ F i j)) →
    Builds k lin V m F

def CW (k : Nat) (lin : Bool) (G : Graph) := ∃ l, Builds k lin G.V l G.E

def Mixed (G : Graph) (p : Lab) (a b : Nat) :=
  a ≠ b ∧ ∃ x y u v, G.V x ∧ G.V y ∧ G.V u ∧ G.V v ∧
    p x = a ∧ p y = b ∧ p u = a ∧ p v = b ∧ G.E x y ∧ ¬ G.E u v
def Good (G : Graph) (k : Nat) (p : Lab) :=
  ∀ a, ∃ l : List Nat, l.length ≤ k ∧ ∀ b, Mixed G p a b → b ∈ l
/-- Each effective step merges two fibres. An empty fibre gives a stutter. -/
inductive Merges (G : Graph) (k : Nat) : Lab → Prop where
| done {p} : (∀ i j, G.V i → G.V j → p i = p j) → Merges G k p
| step {p a b} : Good G k p → Merges G k (relab p a b) → Merges G k p
def TW (k : Nat) (G : Graph) := ∃ p, (∀ i j, G.V i → G.V j → p i = p j → i = j) ∧ Merges G k p
def WidthSpec := ∀ n, 3 ≤ n →
   CW 3 true (host n) ∧ CW 3 false (host n) ∧ TW 1 (host n) ∧
   ¬ CW 2 true (host n) ∧ ¬ CW 2 false (host n) ∧ ¬ TW 0 (host n)
end SC.Width
