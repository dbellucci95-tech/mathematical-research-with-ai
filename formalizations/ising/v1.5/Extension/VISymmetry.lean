import VISeries
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample

def conjugate (e : Equiv.Perm Idx) (q r : Table) := ∀ i j, q i j = r (e i) (e j)
theorem support_move {e : Equiv.Perm Idx} {q r : Table} (h : conjugate e q r) (i j : Idx) :
    i ∈ support q j ↔ e i ∈ support r (e j) := by
  simp only [support,memo_eq,Finset.mem_filter,Finset.mem_univ,true_and,h i j]

theorem series_move {e : Equiv.Perm Idx} {q r : Table} (h : conjugate e q r) (n : ℕ) :
    conjugate e (series (support q) q n).1 (series (support r) r n).1 ∧
    conjugate e (series (support q) q n).2 (series (support r) r n).2 := by
  induction n with
  | zero => simp [series,conjugate,e.injective.eq_iff]
  | succ n ih =>
    rw [series,series]
    constructor
    · intro i j
      simp only [stepT,table_eq]
      refine congrArg (fun a : ℕ => a / D) ?_
      apply Finset.sum_equiv e (support_move h · j)
      intro k _
      rw [ih.1 i k,h k j]
    · intro i j
      simp only [table_eq]
      rw [ih.2 i j, ih.1 i j]

theorem kernel_move {e : Equiv.Perm Idx} {z : Bool} {a b : Letter}
    (h : conjugate e (qBase z a).read (qBase z b).read) (i j : Idx) :
    tableKernel z b (e i) j = tableKernel z a i (e.symm j) := by
  rw [qBase_eq,qBase_eq] at h
  simp only [tableKernel,table_eq,(series_move h 33).2 i (e.symm j),Equiv.apply_symm_apply]

/-- One record contains power j and the accumulator after adding weight j. -/
def record (s : Row → Row) (x : Row) (j : ℕ) :=
  ((loop s x j).1,(loop s x (j+1)).2)

theorem first_record (s : Row → Row) (x : Row) :
    record s x 0 = (x, aadd (weightN 0) x zero) := by
  rw [record,loop_succ]
  rfl

theorem next_record (s : Row → Row) (x : Row) (j : ℕ) :
    record s x (j+1) =
      let t := record s x j
      (s t.1, aadd (weightN (j+1)) (s t.1) t.2) := by
  simp only [record,loop_succ]

theorem exact_floor (x : ℕ) : (x / D)*D ≤ x ∧ x < (x / D + 1)*D := by
  have p : 0 < D := by decide
  exact ⟨Nat.div_mul_le_self x D,by rw [Nat.add_mul,one_mul]; exact Nat.lt_div_mul_add p⟩
end Kinetic.Uniform.Grid.Fast.VI
