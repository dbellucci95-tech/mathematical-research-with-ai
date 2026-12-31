import VILaws
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def loop (s : Row → Row) (x : Row) (n : ℕ) :=
  ((List.range n).map weightN).foldl
    (fun p c => (s p.1, aadd c p.1 p.2)) (x,zero)

theorem loop_succ (s : Row → Row) (x : Row) (n : ℕ) :
    loop s x (n+1) =
    (s (loop s x n).1, aadd (weightN n) (loop s x n).1 (loop s x n).2) := by
  simp only [loop,List.range_succ,List.map_append,List.map_singleton,List.foldl_append,
    List.foldl_cons,List.foldl_nil]

theorem loop_finish (s : Row → Row) (x : Row) :
    finish (loop s x 33).2 = runRow s x := by
  unfold loop
  rw [exact_weights]
  unfold runRow
  dsimp only
  apply congrArg finish
  rfl

def value (q : Idx → Row) : Table := fun i j => rd (q j) i
theorem loop_spec (q : Idx → Row) (i : Idx) (n : ℕ) :
    let r := loop (step q) (start i) n
    let a := series (support (value q)) (value q) n
    (∀ j, rd r.1 j = a.1 i j) ∧ (∀ j, rd r.2 j = a.2 i j) := by
  induction n with
  | zero =>
    simp only [loop,List.range_zero,List.map_nil,List.foldl_nil,series,start,rd_tab,rd_zero,
      implies_true, and_self]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [loop_succ, series]
    constructor
    · intro j
      simp only [step,rd_tab,dot_correct,stepT,table_eq,support,memo_eq,Finset.sum_filter]
      refine congrArg (fun a : ℕ => a / D) ?_
      apply Finset.sum_congr rfl
      intro k _
      simp only [support,memo_eq] at ih
      rw [ih.1 k]
      simp only [value]
      split
      · rfl
      · rename_i h
        rw [not_not.mp h,mul_zero]
    · intro j
      simp only [rd_add,ih.1,ih.2,table_eq]

theorem computed (z : Bool) (a : Letter) (q : Idx → Row) (s : Row → Row)
    (baseOk : (qBase z a).read = value q) (stepOk : step q = s) (i j : Idx) :
    tableKernel z a i j = rd (runRow s (start i)) j := by
  rw [←stepOk, ←loop_finish,rd_div,(loop_spec q i 33).2]
  rw [tableKernel,table_eq,← qBase_eq,baseOk]

theorem closed (z : Bool) (a : Letter) (q : Idx → Row) (s : Row → Row) (r : Idx → Row)
    (baseOk : (qBase z a).read = value q) (stepOk : step q = s)
    (calcOk : ∀ i, ok (runRow s (start i)) (r i) = true) :
    tableKernel z a = fun i => rd (r i) := by
  funext i j
  rw [computed z a q s baseOk stepOk, row_ok _ _ (calcOk i)]
end Kinetic.Uniform.Grid.Fast.VI
