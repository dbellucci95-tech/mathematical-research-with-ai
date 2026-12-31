import Std
/-! Mathematical interface. Free words are lists. The set Δ and the finite
    used alphabet Λ are different subtypes. No decidable equality is required. -/
namespace Mono
set_option autoImplicit false
universe u
variable {A : Type u}
def Listed (A : Type u) := ∃ l : List A, ∀ a, a ∈ l
def Seals (r w : List A) := r ≠ [] ∧ r <+: w ∧ r <:+ w
def Common (r x y : List A) := Seals r x ∧ Seals r y
def Shortest (r x y : List A) := Common r x y ∧
  ∀ s, Common s x y → r.length ≤ s.length
def Unbordered (r : List A) := ∀ s, Seals s r → r.length ≤ s.length
def Returns (r t : List A) := r <:+ r ++ t
def Atomic (r t : List A) := t ≠ [] ∧ Returns r t ∧
  ∀ u, u ≠ [] → Returns r u → u <+: t → u = t
abbrev Delta (r : List A) := { t : List A // Atomic r t }
def expand {r : List A} (p : List (Delta r)) := (p.map Subtype.val).flatten
abbrev Used {r : List A} (p q : List (Delta r)) := {a // a ∈ p ++ q}
def first {r : List A} (p q : List (Delta r)) : List (Used p q) :=
  p.attachWith (fun a => a ∈ p ++ q) (fun _ h => List.mem_append.mpr (.inl h))
def second {r : List A} (p q : List (Delta r)) : List (Used p q) :=
  q.attachWith (fun a => a ∈ p ++ q) (fun _ h => List.mem_append.mpr (.inr h))
def Encodes (x y r : List A) (p q : List (Delta r)) :=
  Shortest r x y ∧ Unbordered r ∧ x = r ++ expand p ∧ y = r ++ expand q
def CodingSpec (r : List A) := ∀ t, Returns r t ↔
  ∃ p : List (Delta r), expand p = t ∧ ∀ q : List (Delta r), expand q = t → q = p

/-- Least equivalence containing every contextual replacement. -/
inductive Rel (x y : List A) : List A → List A → Prop where
| same (w) : Rel x y w w
| step (l t : List A) : Rel x y (l ++ x ++ t) (l ++ y ++ t)
| flip {a b} : Rel x y a b → Rel x y b a
| chain {a b c} : Rel x y a b → Rel x y b c → Rel x y a c

/-- Integer linear expressions on generators, modulo equality of all
    evaluations constant on equivalent generators. -/
inductive Lin (T : Type u) where
| zero
| gen (a : T)
| add (a b : Lin T)
| neg (a : Lin T)

variable {T U : Type u}
def Lin.eval (f : T → Int) : Lin T → Int
| .zero => 0
| .gen a => f a
| .add a b => a.eval f + b.eval f
| .neg a => -a.eval f

def Lin.bind (f : T → Lin U) : Lin T → Lin U
| .zero => .zero
| .gen a => f a
| .add a b => .add (a.bind f) (b.bind f)
| .neg a => .neg (a.bind f)

def Respect (R : T → T → Prop) (f : T → Int) := ∀ i j, R i j → f i = f j
def EqLin (R : T → T → Prop) (x y : Lin T) :=
  ∀ f : T → Int, Respect R f → x.eval f = y.eval f
abbrev Basis (A B : Type u) := List A × B × List A
def BasisRel (x y : List A) {B : Type u} (a b : Basis A B) :=
  Rel x y a.1 b.1 ∧ a.2.1 = b.2.1 ∧ Rel x y a.2.2 b.2.2
def act {B : Type u} (s t : List A) (a : Basis A B) : Basis A B :=
  (s ++ a.1,a.2.1,a.2.2 ++ t)
def action {B : Type u} (s t : List A) (c : Lin (Basis A B)) :=
  c.bind (fun a => .gen (act s t a))
def BiMap (x y : List A) {B C : Type u} (d : Basis A B → Lin (Basis A C)) :=
  (∀ a b, BasisRel x y a b → EqLin (BasisRel x y) (d a) (d b)) ∧
  (∀ s t a, EqLin (BasisRel x y) (d (act s t a)) (action s t (d a)))
def AugMap (x y : List A) {B : Type u} (e : Basis A B → Lin (List A)) :=
  (∀ a b, BasisRel x y a b → EqLin (Rel x y) (e a) (e b)) ∧
  (∀ s t a, EqLin (Rel x y) (e (act s t a))
    ((e a).bind (fun w => .gen (s ++ w ++ t))))

/-- One augmented exact complex of finite free integral bimodules.
    Free modules are given by their standard word-pair representatives.
    A map is specified by its values on abelian basis representatives.
    The equivalence with the projective-resolution definition requires
    additional homological results. -/
def FreeInfinity (x y : List A) :=
  ∃ B : Nat → Type u, (∀ n, Listed (B n)) ∧
  ∃ (e : Basis A (B 0) → Lin (List A))
    (d : ∀ n : Nat, Basis A (B (n+1)) → Lin (Basis A (B n))),
    AugMap x y e ∧ (∀ n, BiMap x y (d n)) ∧
    (∀ v, ∃ c, EqLin (Rel x y) (Lin.bind e c) v) ∧
    (∀ c, EqLin (Rel x y) (Lin.bind e c) .zero ↔
      ∃ b, EqLin (BasisRel x y) (Lin.bind (d 0) b) c) ∧
    (∀ n c, EqLin (BasisRel x y) (Lin.bind (d n) c) .zero ↔
      ∃ b, EqLin (BasisRel x y) (Lin.bind (d (n+1)) b) c)

abbrev Assertion := ∀ {A : Type u}, List A → List A → Prop
def AllCases (F : Assertion.{u}) := ∀ {A : Type u}, Listed A → ∀ x y : List A, F x y
def FreeCase (F : Assertion.{u}) := ∀ {A : Type u}, Listed A → ∀ x : List A, F x x
def SpecialCase (F : Assertion.{u}) := ∀ {A : Type u}, Listed A → ∀ x y : List A,
  x ≠ y → x = [] ∨ y = [] → F x y
def IrreducibleCase (F : Assertion.{u}) := ∀ {A : Type u}, Listed A → ∀ x y : List A,
  x ≠ y → x ≠ [] → y ≠ [] → (¬ ∃ r, Common r x y) → F x y
def ShortTransfer (F : Assertion.{u}) := ∀ {A : Type u}, Listed A → ∀ x y r : List A,
  ∀ p q : List (Delta r), Encodes x y r p q → first p q ≠ second p q →
  F (first p q) (second p q) → F x y
def Goal := AllCases.{u} (@FreeInfinity)
end Mono
