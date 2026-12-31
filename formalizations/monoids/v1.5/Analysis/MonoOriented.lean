import MonoUnbordered
namespace Mono.NoOverlap
universe u
variable {A : Type u} {x y : List A}

def code (b : A → Bool) : List A → Nat
 | [] => 0
 | i::z => (if b i then 1 else 0) + 2 * code b z

theorem code_sep (e : x.length = y.length) (ne : x ≠ y) :
    ∃ b : A → Bool, code b y < code b x := by
  classical
  induction x generalizing y with
  | nil => exact False.elim (ne (List.length_eq_zero_iff.mp e.symm).symm)
  | cons a w ih =>
    cases y with
    | nil => simp at e
    | cons c v =>
      simp only [List.length_cons,Nat.succ.injEq] at e
      by_cases h : w = v
      · subst v
        have k : c ≠ a := fun g => ne (by rw [g])
        exact ⟨fun i => decide (i=a),by simp [code,k]⟩
      obtain ⟨b,hb⟩ := ih e h
      exact ⟨b,by simp only [code]; split <;> split <;> omega⟩

theorem code_context (b : A → Bool) (e : x.length = y.length)
    (lt : code b y < code b x) : Decreases x y (code b) := by
  have f (p q : List A) : code b (p ++ q) = code b p + 2^p.length * code b q := by
    induction p with
    | nil => simp [code]
    | cons a p ih =>
      rw [List.cons_append,code,code,ih,List.length_cons,Nat.pow_succ,Nat.mul_right_comm,
        Nat.mul_add,Nat.add_assoc]
      rw [Nat.mul_comm 2 (2 ^ p.length * code b q)]
  intro l r
  simp only [f,List.length_append,e]
  exact Nat.add_lt_add_right (Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_left lt (Nat.pow_pos (by decide))) _) _

theorem oriented (ne : x ≠ y) (h : Unbordered x) (le : y.length ≤ x.length) :
    Integrates x y := by
  rcases Nat.eq_or_lt_of_le le with eq|lt
  · obtain ⟨b,k⟩ := code_sep eq.symm ne
    exact integrate h (code_context b eq.symm k)
  exact shorter h lt

def Applicable (x y : List A) :=
  (Unbordered x ∧ y.length ≤ x.length) ∨ (Unbordered y ∧ x.length ≤ y.length)

theorem direct (l : Listed A) (ne : x ≠ y) (h : Applicable x y) :
    FreeInfinity x y := by
  apply resolution_two l
  apply injective
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact oriented ne a b
  exact reverse_rule (oriented ne.symm a b)
end Mono.NoOverlap
