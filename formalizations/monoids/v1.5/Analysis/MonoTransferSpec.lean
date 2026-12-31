import MonoCyclic
import MonoFinite
import MonoMarked
import MonoRules
noncomputable section
namespace Integral
open Mono Function
universe u

def CFin {A : Type u} (x y : List A) (s : ℕ) := FPH.FP (E x y) s (W x y)
def BFin {A : Type u} (x y : List A) (n : ℕ) := FPH.FP (E x y) n (R x y)

def PositiveOuter := ∀ {A : Type u}, Listed A → ∀ x y r : List A, ∀ a b : List (Delta r),
  Encodes x y r a b → first a b ≠ second a b → first a b ≠ [] → second a b ≠ [] →
  ∀ s, CFin (first a b) (second a b) (s+1) → FPH.FP (E x y) (s+1) (G x y r)

def PositiveQuotient := ∀ {A : Type u}, Listed A → ∀ x y r : List A, ∀ a b : List (Delta r),
  Encodes x y r a b → first a b ≠ second a b →
  ∀ s, CFin (first a b) (second a b) (s+1) → FPH.FP (E x y) (s+1) (Q x y r)

def FiniteTransfer := ∀ {A : Type u}, Listed A → ∀ x y r : List A,
  ∀ a b : List (Delta r), Encodes x y r a b → first a b ≠ second a b →
  ∀ s, BFin (first a b) (second a b) (s+2) → BFin x y (s+2)

def MarkedPair {A : Type u} (x y : List A) :=
  ∃ (a : A) (p s w : List A), a ∉ p ∧ a ∉ s ∧ a ∉ w ∧
  ((x = p ++ a::s ∧ y = w) ∨ (x = w ∧ y = p ++ a::s)) ∧ Separates x y p s

def Unresolved {A : Type u} (x y : List A) :=
  RemainingBase x y ∧ ¬ Subsingleton A ∧ ¬ Finite (Presented x y) ∧ ¬ MarkedPair x y
def SpecialRest := ∀ {A : Type u}, Listed A → ∀ x y : List A, Unresolved x y →
  x = [] ∨ y = [] → ∀ n : ℕ, CFin x y (n+1)
def IncompressibleRest := ∀ {A : Type u}, Listed A → ∀ x y : List A, Unresolved x y →
  x ≠ [] → y ≠ [] → (¬ ∃ r, Common r x y) → ∀ n : ℕ, CFin x y (n+1)
end Integral
