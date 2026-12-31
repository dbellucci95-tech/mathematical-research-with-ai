import MonoidPaper.AlphaSpec
import MonoidPaper.Free
namespace Mono
set_option autoImplicit false
universe u
variable {A : Type u}

def deriv (w : List A) : Lin (Edge A) := path [] w []
def face (x y : List A) (v : Vert A) : Lin (Edge A) :=
  (path v.1 x v.2.2).sub (path v.1 y v.2.2)
def generator (x y : List A) (v : Vert A) : Lin (List A) :=
  Lin.sub (.gen (v.1 ++ x ++ v.2.2)) (.gen (v.1 ++ y ++ v.2.2))
def Ideal (x y : List A) (z : Lin (List A)) := EqLin (Rel x y) z .zero
def ConormalSpec (x y : List A) :=
  (∀ z, Ideal x y z → (Square x y z ↔ EqLin (BasisRel x y) (z.bind deriv) .zero)) ∧
  (∀ c, EqLin (BasisRel x y) (Lin.bind delta c) .zero ↔
    ∃ z, Ideal x y z ∧ EqLin (BasisRel x y) (z.bind deriv) c)

/-- An exact prefix through the finite presentation module.
    Exactness at the term carrying the relations is not required here. -/
def PrefixSpec (x y : List A) :=
  AugMap x y aug ∧ BiMap x y delta ∧ BiMap x y (face x y) ∧
  (∀ v, ∃ c, EqLin (Rel x y) (Lin.bind aug c) v) ∧
  (∀ c, EqLin (Rel x y) (Lin.bind aug c) .zero ↔
    ∃ b, EqLin (BasisRel x y) (Lin.bind delta b) c) ∧
  (∀ c, EqLin (BasisRel x y) (Lin.bind delta c) .zero ↔
    ∃ b, EqLin (BasisRel x y) (Lin.bind (face x y) b) c) ∧
  (∀ c, EqLin (BasisRel x y) (Lin.bind (face x y) c) .zero ↔
    Square x y (c.bind (generator x y)))
end Mono
