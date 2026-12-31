import IsingPaper.Spectra
/-! Likelihood targets with unobserved samples allowed. An observation can occur before
or after each interval. The index says whether one extra insertion is permitted. -/
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {s : Scalars K}

structure Laws (s : Scalars K) extends Coordinates s where
  dist : ∀ a b c, s.mul a (s.add b c) = s.add (s.mul a b) (s.mul a c)
  mdist : ∀ a b c, s.mul (s.add a b) c = s.add (s.mul a c) (s.mul b c)
  mAssoc : ∀ a b c, s.mul a (s.mul b c) = s.mul (s.mul a b) c
  mComm : ∀ a b, s.mul a b = s.mul b a

abbrev Vec (n : Nat) (K : Type) := X n → K
def Symmetric (f : Vec n K) := ∀ i, f (reflect i) = f i
def Preserves (s : Scalars K) (L : List (X n)) (M : Mat n K) (B : Vec n K → Prop) :=
  ∀ f, B f → B (fun i => sum s L (fun k => s.mul (M i k) (f k)))
def act (s : Scalars K) (L : List (X n)) (M : Mat n K) (f : Vec n K) : Vec n K :=
  fun i => sum s L (fun k => s.mul (M i k) (f k))
def linearSpace (s : Scalars K) (B : Vec n K → Prop) :=
  B (fun _ => s.z) ∧ (∀ f g, B f → B g → B (fun i => s.add (f i) (g i))) ∧
  (∀ a f, B f → B (fun i => s.mul a (f i)))

def level (s : Scalars K) (obs : X n → Int) (a : Int) : Mat n K :=
  diagonal s (fun i => if obs i = a then s.u else s.z)
def Generated (s : Scalars K) (L : List (X n)) (obs : X n → Int) (T U M : Mat n K) :=
  ∀ A : Mat n K → Prop, Closed s L A → A (diagonal s (fun _ => s.u)) →
  A T → A U → (∀ a, A (level s obs a)) → A M
structure Recovered (s : Scalars K) (t : Coordinates s) (L : List (X n))
    (obs : X n → Int) (T U Q : Mat n K) : Prop where
  sensor : Symmetric obs
  baseline : Equivariance T
  tagged : Equivariance U
  symmetry : Equivariance Q
  edges : ∀ x y, x ≠ y → (Q x y ≠ s.z ↔ Adj x y)
  generator : Generated s L obs T U Q
  layers : ∀ a : Datum n, Generated s L obs T U (diagonal s fun x => t.value (readout a x))

inductive History (s : Scalars K) (L : List (X n)) (obs : X n → Int)
    (T U P : Mat n K) : Bool → Vec n K → Prop where
| start {b} : History s L obs T U P b (fun _ => s.u)
| observe {b f} (a : Int) : History s L obs T U P b f →
    History s L obs T U P b (act s L (level s obs a) f)
| base {b f} : History s L obs T U P b f → History s L obs T U P b (act s L T f)
| tag {b f} : History s L obs T U P b f → History s L obs T U P b (act s L U f)
| insert {f} : History s L obs T U P false f → History s L obs T U P true (act s L P f)

def Likelihood (s : Scalars K) (L : List (X n)) (obs : X n → Int)
    (T U P : Mat n K) (b : Bool) (f : Vec n K) :=
  ∀ B : Vec n K → Prop, linearSpace s B → (∀ g, History s L obs T U P b g → B g) → B f

def LikelihoodGoal := ∀ (n : Nat), 6 ≤ n → ∀ (K : Type) (s : Scalars K) (t : Laws s)
    (L : List (X n)), StateList L → ∀ (obs : X n → Int) (T U Q P : Mat n K),
    Recovered s t.toCoordinates L obs T U Q →
    (∀ M, Generated s L obs T U M ↔ Equivariance M) ∧
    (∀ f, Likelihood s L obs T U P false f ↔ Symmetric f) ∧
    (∀ f, Likelihood s L obs T U P true f ↔ Symmetric f ∨ ¬ Preserves s L P Symmetric)

end
end Ising
