import SampleWitnesses
namespace Kinetic.Uniform.Grid.Fast
open Ising
set_option maxHeartbeats 250000
set_option maxRecDepth 8192

abbrev Idx := Fin 64
abbrev Table := Idx → Idx → ℕ
abbrev Domain := Idx → Finset Idx

def memo {α : Type} (f : Idx → α) : Idx → α :=
  let v := Array.ofFn f
  fun i => v[i.val]'(by simp [v])

theorem memo_eq {α : Type} (f : Idx → α) : memo f = f := by
  funext i
  simp only [memo,Array.getElem_ofFn,Fin.eta]

def table (p : Table) := memo fun i => memo (p i)
theorem table_eq (p : Table) : table p = p := by simp only [table,memo_eq]

def support (q : Table) : Domain :=
  memo fun y => Finset.univ.filter fun z => q z y ≠ 0

def stepT (s : Domain) (q p : Table) : Table :=
  table fun x y => (∑ z ∈ s y, p x z * q z y)/D

def fromM (p : NatM) : Table := table fun x y => p (decode x) (decode y)

theorem index_sum (f : State → ℕ) : ∑ i : Idx, f (decode i) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.ofBijective decode decode_bijective) _ _ (fun _ => rfl)

theorem step_eq (q p : NatM) :
    stepT (support (fromM q)) (fromM q) (fromM p) = fromM (advance q p) := by
  funext x y
  simp only [stepT,support,memo_eq,fromM,table_eq,advance,store_eq,Finset.sum_filter]
  refine congrArg (fun a : ℕ => a / D) ?_
  refine Eq.trans ?_ (index_sum (fun z => p (decode x) z * q z (decode y)))
  apply Finset.sum_congr rfl
  intro i _
  split
  · rfl
  · rename_i h
    rw [not_not.mp h,mul_zero]

def series (s : Domain) (q : Table) : ℕ → Table × Table
 | 0 => (fun x y => if x = y then D else 0,fun _ _ => 0)
 | n+1 =>
   let (u,v) := series s q n
   let c := weightN n
   (stepT s q u,table fun x y => v x y + c * u x y)

theorem series_eq (q : NatM) (n : ℕ) :
    series (support (fromM q)) (fromM q) n =
      (fromM (accum q n).1,fromM (accum q n).2) := by
  induction n with
  | zero =>
    simp only [series,accum,powN,fromM,table_eq,decode_bijective.injective.eq_iff]
  | succ n ih =>
    rw [series,ih,accum]
    simp only [step_eq]
    simp only [fromM,table_eq,store_eq]

def tableKernel (z : Bool) (a : Letter) : Table :=
  let q := fromM (base z a)
  let v := (series (support q) q 33).2
  table fun x y => v x y / D

def unindex (x : State) : Idx := ⟨encode x,valid_index x⟩
theorem decode_unindex (x : State) : decode (unindex x) = x := by
  exact encode_injective (decode_left _)

def unpack (q : Table) : NatM := fun x y => q (unindex x) (unindex y)

theorem tableKernel_eq (z : Bool) (a : Letter) :
    unpack (tableKernel z a) = compute z a := by
  funext x y
  simp only [unpack,tableKernel,series_eq]
  simp only [compute,fromM,table_eq,decode_unindex,store_eq]

def get (z : Bool) : Letter → Table :=
  let a := tableKernel z .A
  let b := tableKernel z .B
  let c := tableKernel z .C
  fun u => match u with | .A => a | .B => b | .C => c

theorem get_eq (z : Bool) (a : Letter) : unpack (get z a) = kernels z a := by
  cases a <;> exact tableKernel_eq z _

def vectorT (M : Letter → Table) (t : Fin 7) : List Letter → Idx → ℕ
 | [] => memo fun x => if tally (decode x) = t.val then D else 0
 | a::w =>
    let v := vectorT M t w
    let q := M a
    memo fun x => (∑ y, q x y * v y)/D

theorem vector_eq (z : Bool) (t : Fin 7) (w : List Letter) (i : Idx) :
    vectorT (get z) t w i = vector (kernels z) t w (decode i) := by
  induction w generalizing i with
  | nil => rw [vectorT,memo_eq,vector]
  | cons a w ih =>
    rw [vectorT,memo_eq,vector,cache_eq,←index_sum]
    refine congrArg (fun a : ℕ => a / D) ?_
    apply Finset.sum_congr rfl
    intro y _
    have E (j : Idx) : unindex (decode j) = j := Fin.ext (decode_left j)
    simp only [ih,← get_eq z a,unpack,E]

end Kinetic.Uniform.Grid.Fast
