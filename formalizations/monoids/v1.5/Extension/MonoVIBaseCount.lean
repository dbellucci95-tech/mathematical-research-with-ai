import MonoOriented
/-! An orientation may decrease a single letter count even when length increases. -/
namespace Mono.NoOverlap
universe u
variable {A : Type u} {x y : List A}

theorem count_decreases [DecidableEq A] (a : A) (lt : y.count a < x.count a) :
    Decreases x y (fun w => w.count a) := by
  intro l r
  simp only [List.count_append]
  omega

theorem measure_resolution (ha : Listed A) (h : Unbordered x)
    {μ : List A → Nat} (d : Decreases x y μ) :
    FreeInfinity x y ∧ FreeInfinity y x :=
  ⟨resolution_two ha (injective (integrate h d)),
   resolution_two ha (injective (reverse_rule (integrate h d)))⟩

theorem count_resolution [DecidableEq A] (ha : Listed A) (h : Unbordered x)
    (a : A) (lt : y.count a < x.count a) : FreeInfinity x y ∧ FreeInfinity y x :=
  measure_resolution ha h (count_decreases a lt)

theorem test_shorter : FreeInfinity ([0,0,1,1] : List (Fin 3)) [2,2,2,2,2] ∧
    ¬Applicable ([0,0,1,1] : List (Fin 3)) [2,2,2,2,2] := by
  let x : List (Fin 3) := [0,0,1,1]
  have ha : Listed (Fin 3) := ⟨[0,1,2],by decide⟩
  have h : Unbordered x := by
    intro s h
    obtain ⟨ne,pre,suf⟩ := h
    have le := pre.length_le
    by_cases ng : x.length ≤ s.length
    · exact ng
    have z := show s = x.take s.length from by obtain ⟨z,hz⟩ := pre; rw [← hz];simp
    rw [z] at suf
    have : s.length = 1 ∨ s.length = 2 ∨ s.length = 3 := by
      have m := List.length_pos_iff.mpr ne
      change s.length ≤ 4 at le
      change ¬ 4 ≤ s.length at ng
      omega
    rcases this with e|e|e <;> rw [e] at suf <;> exfalso <;> revert suf <;> decide
  refine ⟨(count_resolution (y:=[2,2,2,2,2]) ha h 0 (by decide)).1,?_⟩
  rintro (⟨_,bad⟩|⟨un,_⟩)
  · exact (by decide : ¬5 ≤ 4) bad
  · have m := un [2] ⟨by decide,by decide,by decide⟩
    exact (by decide : ¬5 ≤ 1) m
end Mono.NoOverlap
