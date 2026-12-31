import MonoAugment
import MonoTransfer
namespace Integral.Check
open Mono

abbrev a := false
abbrev b := true
abbrev rel := [a,b,a,b,a]
theorem ababa_regular : Rel rel [a] ([a] ++ [b,a,b] ++ [a]) [a] := by
  simpa only [List.nil_append,List.append_nil] using Rel.step (x:=rel) (y:=[a]) [] []

theorem beta_atomic : Atomic [a] [b,a] := by
  refine ⟨by decide,⟨[a,b],rfl⟩,?_⟩
  rintro ( _ | ⟨i,u⟩ ) h hr ⟨t,ht⟩
  · contradiction
  obtain ⟨rfl,e⟩ := List.cons.inj ht
  cases u with
  | nil =>
    obtain ⟨l,hl⟩ := hr
    have H := congrArg List.reverse hl
    simp [a,b] at H
  | cons j v =>
    obtain ⟨rfl,f⟩ := List.cons.inj e
    simp at f
    rw [f.1]

def letter : Delta [a] := ⟨[b,a],beta_atomic⟩
theorem ababa_example : Encodes rel [a] [a] [letter,letter] [] := by
  have H : Shortest [a] rel [a] := by
    refine ⟨⟨⟨by decide,⟨[b,a,b,a],rfl⟩,⟨[a,b,a,b],rfl⟩⟩,
      ⟨by decide,⟨[],rfl⟩,⟨[],rfl⟩⟩⟩,fun s h => List.length_pos_iff.mpr h.1.1⟩
  exact ⟨H,shortest_unbordered H,rfl,rfl⟩

theorem ababa_ordinary : Four (basisWord rel [a] [a]) := by
  exact empty_outer ababa_example (by simp [first,second]) (Or.inr rfl)

theorem beta_obstruction (e : R [letter,letter] [] →ₐ[ℤ] ℤ) :
    e (basisWord [letter,letter] [] [letter]) ≠ 0 := no_zero_aug letter e

theorem longer_seal : Common [a,a] [a,a] [a,a,a] ∧ ¬ Unbordered [a,a] := by
  refine ⟨⟨⟨by decide,⟨[],rfl⟩,⟨[],rfl⟩⟩,⟨by decide,⟨[a],rfl⟩,⟨[a],rfl⟩⟩⟩,?_⟩
  intro h
  exact (by decide : ¬ [a,a].length ≤ [a].length) (h [a] ⟨by decide,⟨[a],rfl⟩,⟨[a],rfl⟩⟩)

/-- The four coordinates 1⊗1,1⊗t,t⊗1,t⊗t of the unbalanced product.
    Moving t across the tensor sign kills the last basis vector and
    identifies the two middle ones when t² = 0. -/
abbrev FourCoords := ℤ × ℤ × ℤ × ℤ
def balance (v : FourCoords) : ℤ × ℤ := (v.1,v.2.1 + v.2.2.1)
def moves (i j : ℤ) : FourCoords := (0,i,-i,j)
theorem rank_control (u v : FourCoords) :
    balance u = balance v ↔ ∃ i j, u-v = moves i j := by
  rcases u with ⟨a,b,c,d⟩
  rcases v with ⟨e,f,g,h⟩
  simp only [balance,moves,Prod.mk_sub_mk,Prod.mk.injEq]
  constructor
  · intro k
    exact ⟨b-f,d-h,by omega⟩
  · rintro ⟨i,j,k⟩
    omega
theorem balancing_onto (a b : ℤ) : balance (a,b,0,0) = (a,b) := by simp [balance]
theorem balancing_loss : (moves 1 0 ≠ 0) ∧ balance (moves 1 0) = balance 0 := by decide
end Integral.Check
