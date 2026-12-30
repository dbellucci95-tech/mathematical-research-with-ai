import Std
namespace SC
structure Graph where
  V : Nat → Prop
  E : Nat → Nat → Prop
  bounded : ∃ b, ∀ i, V i → i < b
  symm : ∀ {i j}, V i → V j → E i j → E j i
  loop : ∀ {i}, V i → ¬ E i i

def restrict (G : Graph) (S : Nat → Prop) : Graph where
  V i := G.V i ∧ S i
  E := G.E
  bounded := G.bounded.elim fun b h => ⟨b, fun i hi => h i hi.1⟩
  symm := fun hi hj => G.symm hi.1 hj.1
  loop := fun hi => G.loop hi.1

structure Emb (G H : Graph) where
  f : Nat → Nat
  mem : ∀ {i}, G.V i → H.V (f i)
  inj : ∀ {i j}, G.V i → G.V j → f i = f j → i = j
  adj : ∀ {i j}, G.V i → G.V j → (H.E (f i) (f j) ↔ G.E i j)

def edges (n i j : Nat) : Prop :=
  (i < 2 ∧ (j = 2 ∨ j = 5)) ∨
  ((i = 3 ∨ i = 4) ∧ j = n+4) ∨
  (5 ≤ i ∧ i+1 = j ∧ j < n+5) ∨
  (n+5 ≤ j ∧ ((i ≤ 2) ∨ (5 ≤ i ∧ i+n ≤ j ∧ i < n+5) ∨ (n+5 ≤ i ∧ i < j)))
def host (n : Nat) : Graph where
  V v := v < 2*n+4
  E i j := i ≠ j ∧ (edges n i j ∨ edges n j i)
  bounded := ⟨2*n+4, fun _ h => h⟩
  symm := fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩
  loop := fun _ h => h.1 rfl

def Y (G : Graph) (s a y : Nat) := G.V y ∧ G.E s y ∧ G.E a y
def X (G : Graph) (s a u : Nat) := G.V u ∧ ¬ Y G s a u
def D (G : Graph) (s a u v y : Nat) :=
  X G s a u ∧ X G s a v ∧ Y G s a y ∧ G.E u v ∧ G.E u y ∧ ¬ G.E v y
def Step (G : Graph) (s a u v : Nat) := ∃ y, D G s a u v y
def P (G : Graph) (s a t : Nat) :=
  G.V s ∧ G.V a ∧ G.V t ∧ s ≠ a ∧ s ≠ t ∧ a ≠ t ∧
  (∃ r b z, G.V r ∧ G.V b ∧ G.V z ∧ s ≠ r ∧ a ≠ b ∧
    G.E s a ∧ G.E a r ∧ G.E r b ∧ G.E b s ∧ ¬ G.E s r ∧ ¬ G.E a b ∧
    z ≠ s ∧ z ≠ a ∧ z ≠ r ∧ z ≠ b ∧ G.E s z ∧ ¬ G.E r z) ∧
  ¬ G.E t s ∧ ¬ G.E t a ∧
  (∃ i j k, G.V i ∧ G.V j ∧ G.V k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    G.E t i ∧ G.E t j ∧ G.E t k ∧ ¬ G.E i j ∧ ¬ G.E i k ∧ ¬ G.E j k)
def A (G : Graph) (s a t : Nat) :=
  (∀ y, Y G s a y → ¬ G.E t y) ∧
  (∀ u v y z, X G s a u → X G s a v → Y G s a y → Y G s a z → G.E u v →
     ¬(G.E u y ↔ G.E v y) → ¬(G.E u z ↔ G.E v z) → y = z) ∧
  (∀ y v w, (∃ u, D G s a u v y) → (∃ u, D G s a u w y) → v = w)
def B (G : Graph) (s a t : Nat) :=
  (∃ v, Step G s a s v) ∧
  (∀ v, v ≠ t → (∃ u, Step G s a u v) → ∃ w, Step G s a v w)
def Holds (G : Graph) := ∃ s a t, P G s a t ∧ (A G s a t → B G s a t)
def Minimal (G : Graph) := Holds G ∧ ∀ S, Holds (restrict G S) → ∀ v, G.V v → S v

inductive Route (G : Graph) (s a t : Nat) : Nat → List (Nat × Nat) → Prop where
| done : Route G s a t t []
| next {u v y l} : D G s a u v y → Route G s a t v l → Route G s a t u ((y,v)::l)
def PathSpec := ∀ (G : Graph) (s a t : Nat), P G s a t → A G s a t → B G s a t →
  ∃ l, Route G s a t s l ∧ (s :: l.map Prod.snd).Nodup ∧ (l.map Prod.fst).Nodup ∧
  (∀ m, m ∈ l.map Prod.fst ↔ Y G s a m) ∧
  (∀ v, v ∈ l.map Prod.snd ↔ ∃ u, Step G s a u v)
def PresSpec := ∀ (G H : Graph), Emb G H → Holds G → Holds H
def FamilySpec := ∀ n, 3 ≤ n → Minimal (host n)
def HasOrder (G : Graph) (m : Nat) :=
  ∃ l : List Nat, l.Nodup ∧ (∀ i, i ∈ l ↔ G.V i) ∧ l.length = m
def Hered (C : Graph → Prop) := ∀ {G H : Graph}, C H → Emb G H → C G
inductive F where
 | top
 | eq (i j : Nat)
 | edge (i j : Nat)
 | neg (p : F)
 | conj (p q : F)
 | disj (p q : F)
 | imp (p q : F)
 | iff (p q : F)
 | ex (i : Nat) (p : F)
 | all (i : Nat) (p : F)
abbrev Env := Nat → Nat
def put (r : Env) (i a : Nat) : Env := fun k => if k = i then a else r k
def F.eval (G : Graph) (r : Env) : F → Prop
 | top => True
 | eq i j => r i = r j
 | edge i j => G.E (r i) (r j)
 | neg p => ¬ p.eval G r
 | conj p q => p.eval G r ∧ q.eval G r
 | disj p q => p.eval G r ∨ q.eval G r
 | imp p q => p.eval G r → q.eval G r
 | iff p q => p.eval G r ↔ q.eval G r
 | ex i p => ∃ a, G.V a ∧ p.eval G (put r i a)
 | all i p => ∀ a, G.V a → p.eval G (put r i a)
def F.rank : F → Nat
 | top | eq _ _ | edge _ _ => 0
 | neg p => p.rank
 | conj p q | disj p q | imp p q | iff p q => max p.rank q.rank
 | ex _ p | all _ p => p.rank + 1
def F.scope (l : List Nat) : F → Bool
 | top => true
 | eq i j | edge i j => l.contains i && l.contains j
 | neg p => p.scope l
 | conj p q | disj p q | imp p q | iff p q => p.scope l && q.scope l
 | ex i p | all i p => p.scope (i :: l)
def Sat (G : Graph) (p : F) := p.eval G (fun _ => 0)
def Closed (p : F) := p.scope [] = true
def exs (l : List Nat) (p : F) : F := l.foldr F.ex p
def alls (l : List Nat) (p : F) : F := l.foldr F.all p
def ExistsFO (p : F) := Closed p ∧ ∃ l q, q.rank = 0 ∧ p = exs l q
def Three (p : F) := Closed p ∧ ∃ i j k q, q.rank = 0 ∧ p = exs i (alls j (exs k q))
def EP (C : Graph → Prop) := ∀ p, Closed p →
  (∀ G H, C G → C H → Emb G H → Sat G p → Sat H p) →
  ∃ q, ExistsFO q ∧ ∀ G, C G → (Sat G p ↔ Sat G q)
open F
local infixr:40 " ⋏ " => F.conj
local infixr:35 " ⋎ " => F.disj
def neq (i j : Nat) := neg (eq i j)
def mark (i : Nat) := edge 0 i ⋏ edge 1 i
def hit (i j m : Nat) :=
  neg (mark i) ⋏ neg (mark j) ⋏ mark m ⋏ edge i j ⋏ edge i m ⋏ neg (edge j m)
def squareF :=
  neq 0 3 ⋏ neq 1 4 ⋏ edge 0 1 ⋏ edge 1 3 ⋏ edge 3 4 ⋏ edge 4 0 ⋏
  neg (edge 0 3) ⋏ neg (edge 1 4) ⋏ neq 5 0 ⋏ neq 5 1 ⋏ neq 5 3 ⋏ neq 5 4 ⋏
  edge 0 5 ⋏ neg (edge 3 5)
def clawF := neq 6 7 ⋏ neq 6 8 ⋏ neq 7 8 ⋏ edge 2 6 ⋏ edge 2 7 ⋏ edge 2 8 ⋏
  neg (edge 6 7) ⋏ neg (edge 6 8) ⋏ neg (edge 7 8)
def pF := neq 0 1 ⋏ neq 0 2 ⋏ neq 1 2 ⋏ exs [3,4,5] squareF ⋏
  neg (edge 2 0) ⋏ neg (edge 2 1) ⋏ exs [6,7,8] clawF
def diffF := neg (mark 10) ⋏ neg (mark 11) ⋏ mark 12 ⋏ mark 13 ⋏ edge 10 11 ⋏
  neg (F.iff (edge 10 12) (edge 11 12)) ⋏ neg (F.iff (edge 10 13) (edge 11 13)) ⋏ neq 12 13
def aF := all 9 (imp (mark 9) (neg (edge 2 9))) ⋏ alls [10,11,12,13] (neg diffF) ⋏
  alls [14,15,16] (imp (ex 17 (hit 17 15 14)) (imp (ex 18 (hit 18 16 14)) (eq 15 16)))
def bF := exs [19,20] (hit 0 19 20) ⋏
  all 21 (imp (neq 21 2) (imp (exs [22,23] (hit 22 21 23)) (exs [24,25] (hit 21 24 25))))
def phi := exs [0,1,2] (pF ⋏ imp aF bF)
def matrix :=
  (neq 0 1 ⋏ neq 0 2 ⋏ neq 1 2 ⋏ squareF ⋏ neg (edge 2 0) ⋏ neg (edge 2 1) ⋏ clawF) ⋏
  ((mark 9 ⋏ edge 2 9) ⋎ diffF ⋎ (hit 17 15 14 ⋏ hit 18 16 14 ⋏ neq 15 16) ⋎
    (hit 0 19 20 ⋏ imp (neq 21 2) (imp (hit 22 21 23) (hit 21 24 25))))
def prenex := exs (List.range 21) (alls [21,22,23] (exs [24,25] matrix))
def LogicSpec := Closed phi ∧ phi.rank ≤ 7 ∧ ∀ G, Sat G phi ↔ Holds G
def PrenexSpec := Three prenex ∧ ∀ G, Sat G prenex ↔ Sat G phi
def SMinimal (G : Graph) (p : F) := Sat G p ∧ ∀ S, Sat (restrict G S) p → ∀ v, G.V v → S v
def Global (p : F) := ∀ G H, Emb G H → Sat G p → Sat H p
def Negative := ∀ C, Hered C → (∀ b, ∃ n, 3 ≤ n ∧ b < n ∧ C (host n)) →
    ¬ ∃ q, ExistsFO q ∧ ∀ G, C G → (Sat G phi ↔ Sat G q)
end SC
