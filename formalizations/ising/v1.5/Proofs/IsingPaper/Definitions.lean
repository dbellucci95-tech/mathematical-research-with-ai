import Std
/-! Definitions for the all-size combinatorial and matrix parts, v1.3, lines 198–208. -/
namespace Ising
set_option autoImplicit false

abbrev X (n : Nat) := Fin n → Bool
variable {n : Nat}
def sign (x : Bool) : Int := if x then 1 else -1
def rev (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then 0 else n-i.val, by split <;> omega⟩
def reflect (x : X n) : X n := fun i => x (rev i)
def Asym (x : X n) := ∃ i, x i ≠ x (rev i)
def Adj (x y : X n) := ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def orbit (x y : X n) := y = x ∨ y = reflect x
def plus (x : X n) (i : Fin n) := sign (x i) + sign (x (rev i))
def corr (x : X n) (i j : Fin n) :=
  sign (x i) * sign (x j) + sign (x (rev i)) * sign (x (rev j))
def Arm (i : Fin n) := 0 < i.val ∧ 2*i.val < n
def SameData (x y : X n) :=
  (∀ i, rev i = i → x i = y i) ∧
  (∀ i, Arm i → plus x i = plus y i) ∧
  ∀ i j, Arm i → Arm j → i.val < j.val → corr x i j = corr y i j

inductive Walk : X n → X n → Prop where
| stay {x} : Asym x → Walk x x
| step {x y z} : Asym x → Adj x y → Walk y z → Walk x z

def Separation := ∀ n (x y : X n), SameData x y ↔ orbit x y
def Connected := ∀ n, 6 ≤ n → ∀ x y : X n, Asym x → Asym y → Walk x y
def UniqueMatching := ∀ n (x y : X n), Asym x → Asym y → Adj x y → ¬ Adj x (reflect y)
def FixedNeighbor := ∀ n, 6 ≤ n → ∀ x : X n, ¬ Asym x → ∃ y, Asym y ∧ Adj x y

/- Minimal scalar laws actually needed. Matrices use ordinary row-by-column multiplication.
   Parameterizing this fragment avoids assuming any of the Ising commutant results. -/
structure Scalars (K : Type) where
  z : K
  u : K
  add : K → K → K
  mul : K → K → K
  az : ∀ a, add a z = a
  za : ∀ a, add z a = a
  zm : ∀ a, mul z a = z
  mz : ∀ a, mul a z = z
  um : ∀ a, mul u a = a
  mu : ∀ a, mul a u = a
  comm : ∀ a b, add a b = add b a
  inv : ∀ a, a ≠ z → ∃ b, mul b a = u
  half : ∃ b, mul b (add u u) = u

abbrev Mat (n : Nat) (K : Type) := X n → X n → K
variable {K : Type}
def Equivariance (M : Mat n K) := ∀ x y, M (reflect x) (reflect y) = M x y
def StateList (L : List (X n)) := L.Nodup ∧ ∀ x, x ∈ L
noncomputable section
open Classical
def project (s : Scalars K) (x : X n) : Mat n K :=
  fun i j => if i = j ∧ orbit x i then s.u else s.z
def matchMat (s : Scalars K) (x y : X n) : Mat n K :=
  fun i j => if (i=x ∧ j=y) ∨ (i=reflect x ∧ j=reflect y) then s.u else s.z
def sum (s : Scalars K) (L : List (X n)) (f : X n → K) :=
  L.foldr (fun i a => s.add (f i) a) s.z
def product (s : Scalars K) (L : List (X n)) (M N : Mat n K) : Mat n K :=
  fun i j => sum s L (fun k => s.mul (M i k) (N k j))
def Closed (s : Scalars K) (L : List (X n)) (A : Mat n K → Prop) :=
  A (fun _ _ => s.z) ∧
  (∀ M N, A M → A N → A (fun i j => s.add (M i j) (N i j))) ∧
  (∀ a M, A M → A (fun i j => s.mul a (M i j))) ∧
  (∀ M N, A M → A N → A (product s L M N))
def MatrixGoal := ∀ (n : Nat), 6 ≤ n → ∀ (K : Type) (s : Scalars K)
    (L : List (X n)), StateList L → ∀ (Q : Mat n K) (A : Mat n K → Prop),
    Equivariance Q → (∀ x y, x ≠ y → (Q x y ≠ s.z ↔ Adj x y)) →
    Closed s L A → A Q → (∀ x, A (project s x)) →
    ∀ M : Mat n K, Equivariance M → A M
end
end Ising
