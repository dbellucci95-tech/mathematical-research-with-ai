import MonoVIBaseSelective
import MonoVIBaseWitness
import Mathlib.Data.Prod.Lex

/-! A right action in coordinates (i, (-1)^i s) for the Klein bottle group.
Only the ordered action is used. This example bypasses both the additive
weight obstruction and the need to distinguish *all* proper prefixes. -/
namespace Mono.Power.Klein
set_option autoImplicit false
universe u
variable {A : Type u} {a b : A}

abbrev Point := ℤ ×ₗ ℤ
def sign (x : ℤ) := if x % 2 = 0 then (1:ℤ) else -1

theorem flip (x : ℤ) : sign (x+1) = -sign x := by
  unfold sign
  split <;> split <;> omega

theorem nonzero (x : ℤ) : sign x ≠ 0 := by
  unfold sign
  split <;> decide

def next (h : Point) (v : Bool) : Point :=
  if v then toLex ((ofLex h).1+1,(ofLex h).2)
  else toLex ((ofLex h).1-1,(ofLex h).2-sign (ofLex h).1)

theorem step_lt {g h : Point} (e : g < h) (v : Bool) : next g v < next h v := by
  rw [Prod.Lex.lt_iff] at e
  cases v <;> simp only [next,if_true,if_false,Bool.false_eq_true,Prod.Lex.toLex_lt_toLex]
  · rcases e with u|⟨u,t⟩
    · exact .inl (by omega)
    · rw [u]
      omega
  · omega

def act (mark : A → Bool) : Point → List A → Point
| h,[] => h
| h,i::w => act mark (next h (mark i)) w

theorem compose (mark : A → Bool) (g : Point) (l t : List A) :
    act mark g (l++t) = act mark (act mark g l) t := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih => exact ih _

theorem increasing (mark : A → Bool) {g h : Point} (e : g < h) (t : List A) :
    act mark g t < act mark h t := by
  induction t generalizing g h with
  | nil => exact e
  | cons a t ih => exact ih (step_lt e (mark a))

def word (a b : A) := [a,b,a,b,b,a,b,a]

theorem occurs (ne : a ≠ b) {p q : List A} (e : word a b = p++a::q) :
    p = [] ∨ p = [a,b] ∨ p = [a,b,a,b,b] ∨ p = [a,b,a,b,b,a,b] := by
  have E : p = (word a b).take p.length := by rw [e];simp
  have len := congrArg List.length e
  rw [List.length_append,List.length_cons] at len
  change 8 = _ at len
  have L : p.length = 0 ∨ p.length = 1 ∨ p.length = 2 ∨ p.length = 3 ∨
      p.length = 4 ∨ p.length = 5 ∨ p.length = 6 ∨ p.length = 7 := by omega
  rcases L with i|i|i|i|i|i|i|i <;> rw [i] at E <;> rw [E] at e ⊢ <;>
    simp [word,ne,ne.symm] at e ⊢

theorem ab {mark : A → Bool} (ha : mark a = true) (hb : mark b = false) (i z : ℤ) :
    act mark (toLex (i,z)) [a,b] = toLex (i,z+sign i) := by
  simp [act,next,ha,hb,flip]

theorem ba {mark : A → Bool} (ha : mark a = true) (hb : mark b = false) (i z : ℤ) :
    act mark (toLex (i,z)) [b,a] = toLex (i,z-sign i) := by
  simp [act,next,ha,hb]

theorem whole {mark : A → Bool} (ha : mark a = true) (hb : mark b = false) (g : Point) :
    act mark g (word a b) = g := by
  obtain ⟨⟨i,z⟩,rfl⟩ := toLex.surjective g
  change act mark _ ([a,b]++([a,b]++([b,a]++[b,a]))) = _
  rw [compose,ab ha hb,compose,ab ha hb,compose,ba ha hb,ba ha hb]
  simp

theorem five {mark : A → Bool} (ha : mark a = true) (hb : mark b = false) (i z : ℤ) :
    act mark (toLex (i,z)) [a,b,a,b,b] = toLex (i-1,z+sign i) := by
  change act mark _ ([a,b]++([a,b]++[b])) = _
  rw [compose,ab ha hb,compose,ab ha hb]
  simp [act,next,hb]

theorem seven {mark : A → Bool} (ha : mark a = true) (hb : mark b = false) (i z : ℤ) :
    act mark (toLex (i,z)) [a,b,a,b,b,a,b] = toLex (i-1,z) := by
  change act mark _ ([a,b]++([a,b]++([b,a]++[b]))) = _
  rw [compose,ab ha hb,compose,ab ha hb,compose,ba ha hb]
  simp [act,next,hb]

theorem separate (ne : a ≠ b) {mark : A → Bool} (ha : mark a = true) (hb : mark b = false)
    (g : Point) (p q r t : List A) (h : word a b = p++a::q) (j : word a b = r++a::t)
    (same : act mark g p = act mark g r) : p = r := by
  obtain ⟨⟨i,z⟩,rfl⟩ := toLex.surjective g
  have n := nonzero i
  have e := congrArg ofLex same
  have zero : act mark (toLex (i,z)) [] = toLex (i,z) := rfl
  rcases occurs ne h with rfl|rfl|rfl|rfl <;>
    rcases occurs ne j with rfl|rfl|rfl|rfl <;> first | rfl | skip
  all_goals
    simp only [zero,ab ha hb,five ha hb,seven ha hb,ofLex_toLex,Prod.mk.injEq] at e
    omega

theorem selected (ne : a ≠ b) :
    ∃ F : Point → List A → Point, Selective (word a b) a F := by
  classical
  let mark (i : A) := decide (i = a)
  have ha : mark a = true := by simp [mark]
  have hb : mark b = false := by simp [mark,ne.symm]
  exact ⟨act mark,fun e => increasing mark e,fun _ => rfl,compose mark,
    whole ha hb,⟨[],[b,a,b,b,a,b,a],rfl⟩,separate ne ha hb⟩

theorem powers (ha : Listed A) (ne : a ≠ b) (n : ℕ) :
    FreeInfinity (pw (word a b) (n+1)) [] ∧ FreeInfinity [] (pw (word a b) (n+1)) := by
  obtain ⟨F,d⟩ := selected ne
  exact ⟨d.resolution (k:=n) (.inl ⟨rfl,rfl⟩) (toLex (0,0)) ha,
    d.resolution (k:=n) (.inr ⟨rfl,rfl⟩) (toLex (0,0)) ha⟩

end Mono.Power.Klein

namespace Integral.BaseTests
open Mono Mono.Power

theorem ababbaba_all (n : ℕ) :
    Ordinary (pw relD (n+1)) [] ∧ Ordinary [] (pw relD (n+1)) := by
  have h := Klein.powers ⟨[true,false],by decide⟩ (by decide : true ≠ false) n
  exact ⟨ordinary_of_free h.1,ordinary_of_free h.2⟩

theorem ababbaba_live :
    Unresolved relD [] ∧ ¬NoOverlap.Applicable relD [] ∧ ¬NewSpecial relD [] ∧
    Ordinary relD [] := by
  have h := remaining_live
  exact ⟨h.1,h.2.1,h.2.2,(ababbaba_all 0).1⟩
end Integral.BaseTests
