import MonoidPaper.Elimination
/-! Unconditional inputs to the remaining homological transfer and a
    conditional theorem with the unresolved cases as explicit arguments. -/
namespace Mono
set_option autoImplicit false
universe u
variable {A : Type u} {r x y : List A} {p v : List (Delta r)}

def SealedData (x y r : List A) (p v : List (Delta r)) :=
  FullComparisonSpec x y r p v ∧
  (∃ u t, x = u ++ r ∧ y = t ++ r ∧ AnnSpec x y r u t (expand p) (expand v)) ∧
  ((first p v = [] ∨ second p v = []) → RegularSpec x y r) ∧
  (first p v ≠ [] → second p v ≠ [] →
    ∀ a b, Rel (first p v) (second p v) a b → (a = [] ↔ b = []))

theorem sealed_data (enc : Encodes x y r p v) (ne : first p v ≠ second p v) :
    SealedData x y r p v := by
  obtain ⟨u,eu⟩ := enc.1.1.1.2.2
  obtain ⟨t,et⟩ := enc.1.1.2.2.2
  exact ⟨comparison_finite enc,
    ⟨u,t,eu.symm,et.symm,cyclic_annihilators enc.2.1 eu.symm et.symm enc.2.2.1 enc.2.2.2⟩,
    empty_side_regular enc ne,fun i j _ _ h => aug_descends i j h⟩

def RemainingBase (x y : List A) :=
  x ≠ y ∧ (x = [] ∨ y = [] ∨ ¬∃ r, Common r x y) ∧
  ¬∃ a w, a ∉ w ∧ ((x = [a] ∧ y = w) ∨ (x = w ∧ y = [a]))

def BaseObligation := ∀ {A : Type u}, Listed A → ∀ x y : List A,
  RemainingBase x y → PrefixSpec x y → ConormalSpec x y → FreeInfinity x y

def TransferObligation := ∀ {A : Type u}, Listed A → ∀ x y r : List A,
  ∀ p v : List (Delta r), Encodes x y r p v → first p v ≠ second p v →
  PrefixSpec x y → ConormalSpec x y → SealedData x y r p v →
  FreeInfinity (first p v) (second p v) → FreeInfinity x y

theorem reduction (base : BaseObligation.{u}) (transfer : TransferObligation.{u}) : Goal.{u} := by
  have residual {A : Type u} (h : Listed A) (x y : List A) (ne : x ≠ y)
      (b : x = [] ∨ y = [] ∨ ¬∃ r, Common r x y) : FreeInfinity x y := by
    by_cases k : ∃ a w, a ∉ w ∧ ((x = [a] ∧ y = w) ∨ (x = w ∧ y = [a]))
    · obtain ⟨a,w,n,s⟩ := k
      exact eliminable h n s
    exact base h _ _ ⟨ne,b,k⟩ (presentation_prefix _ _) (conormal_exact _ _)
  apply conditional_main
  · intro A h x y ne b
    exact residual h x y ne (b.elim Or.inl (fun g => .inr (.inl g)))
  · intro A h x y ne _ _ b
    exact residual h x y ne (.inr (.inr b))
  · intro A h x y r p v enc neq g
    exact transfer h _ _ _ _ _ enc neq (presentation_prefix _ _) (conormal_exact _ _)
      (sealed_data enc neq) g
end Mono
