import MonoidPaper.Spec
namespace Mono
set_option autoImplicit false
universe u
variable {A : Type u}

/-- The regularity witness and the splittings by idempotents. -/
def RegularSpec (x y r : List A) :=
  ∃ w, Rel x y (r ++ w ++ r) r ∧
    Rel x y ((w++r) ++ (w++r)) (w++r) ∧ Rel x y ((r++w) ++ (r++w)) (r++w) ∧
    (∀ a, (∃ b, Rel x y a (b++r)) ↔ ∃ b, Rel x y a (b++(w++r))) ∧
    (∀ a, (∃ b, Rel x y a (r++b)) ↔ ∃ b, Rel x y a ((r++w)++b)) ∧
    (∀ a b, Rel x y (a++r) (b++r) ↔ Rel x y (a++(r++w)) (b++(r++w))) ∧
    (∀ a b, Rel x y (r++a) (r++b) ↔ Rel x y ((w++r)++a) ((w++r)++b))

/-- The left annihilator is generated over the monoid ring by the difference
    obtained by deleting the terminal seal. The right version is dual. -/
def AnnSpec (x y r u v p q : List A) :=
  (∀ z : Lin (List A),
    EqLin (Rel x y) (z.bind (fun a => .gen (a++r))) .zero ↔
      ∃ c : Lin (List A), EqLin (Rel x y) z
        (c.bind (fun a => .add (.gen (a++u)) (.neg (.gen (a++v)))))) ∧
  (∀ z : Lin (List A),
    EqLin (Rel x y) (z.bind (fun b => .gen (r++b))) .zero ↔
      ∃ c : Lin (List A), EqLin (Rel x y) z
        (c.bind (fun b => .add (.gen (p++b)) (.neg (.gen (q++b))))))
end Mono
