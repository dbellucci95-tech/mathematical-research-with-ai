import SampleRuntime
namespace Kinetic.Uniform.Grid.Fast
open Ising
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

structure Holder (α : Type) where
  read : α
  size : ℕ

@[noinline] def gather {α : Type} (f : Idx → α) : Holder (Idx → α) :=
  let v := Array.ofFn f
  ⟨fun i => v[i.val]'(by simp [v]),v.size⟩

theorem gather_eq {α : Type} (f : Idx → α) : (gather f).read = f := memo_eq f

@[noinline] def saveT (q : Table) := gather fun i => (gather (q i)).read

theorem saveT_eq (q : Table) : (saveT q).read = q := by simp only [saveT,gather_eq]

def qBase (z : Bool) (a : Letter) := saveT fun i j =>
  let x := decode i
  let y := decode j
  ⌊(D:ℚ)*((if x = y then 1 else 0) + (1/17)*calcQ z a x y)⌋₊

theorem qBase_eq (z : Bool) (a : Letter) : (qBase z a).read = fromM (base z a) := by
  simp only [qBase,saveT_eq,fromM,table_eq,base,store_eq]

def storable (q : Table) := gather fun y => Finset.univ.filter fun z => q z y ≠ 0

def seriesC (s : Domain) (q : Table) : ℕ → Holder Table × Holder Table
 | 0 => (saveT fun x y => if x = y then D else 0, saveT fun _ _ => 0)
 | n+1 =>
   let (u,v) := seriesC s q n
   let c := weightN n
   (saveT fun x y => (∑ j ∈ s y, u.read x j * q j y)/D,
    saveT fun x y => v.read x y + c * u.read x y)

theorem seriesC_eq (s : Domain) (q : Table) (n : ℕ) :
    ((seriesC s q n).1.read,(seriesC s q n).2.read) = series s q n := by
  induction n with
  | zero => simp only [seriesC,series,saveT_eq]
  | succ n ih =>
    rw [series,←ih,seriesC]
    simp only [stepT,table_eq,saveT_eq]

def kernelC (z : Bool) (a : Letter) :=
  let q := qBase z a
  let s := storable q.read
  let r := (seriesC s.read q.read 33).2
  saveT fun i j => r.read i j / D

theorem kernelC_eq (z : Bool) (a : Letter) : (kernelC z a).read = tableKernel z a := by
  have E (q : Table) : (storable q).read = support q := by
    simp only [storable,gather_eq,support,memo_eq]
  simp only [kernelC,saveT_eq,qBase_eq,E,tableKernel,table_eq]
  rw [←seriesC_eq]

def allC (z : Bool) : Holder (Letter → Table) :=
  let a := kernelC z .A
  let b := kernelC z .B
  let c := kernelC z .C
  ⟨fun u => match u with | .A => a.read | .B => b.read | .C => c.read,3⟩

theorem allC_eq (z : Bool) : (allC z).read = get z := by
  funext a
  cases a <;> exact kernelC_eq z _

def vectorC (M : Letter → Table) (t : Fin 7) : List Letter → Holder (Idx → ℕ)
 | [] => gather fun x => if tally (decode x) = t.val then D else 0
 | a::w =>
    let v := vectorC M t w
    let q := M a
    gather fun x => (∑ y, q x y * v.read y)/D

theorem vectorC_eq (M : Letter → Table) (t : Fin 7) (w : List Letter) :
    (vectorC M t w).read = vectorT M t w := by
  induction w with
  | nil => simp only [vectorC,vectorT,gather_eq,memo_eq]
  | cons a w ih => simp only [vectorC,vectorT,gather_eq,memo_eq,ih]

def blockC (M : Letter → Table) (e : Bool) (m : Fin 7)
    (rows : List Test) (cols : Sample.Rows) : Bool :=
  let v := Array.ofFn fun i : Fin rows.length => vectorC M (rows.get i).2 (rows.get i).1
  decide (∀ i : Fin rows.length, ∀ j : Slot e m,
     |((v[i.val]'(by simp [v])).read ((block e m).get j):ℤ) - stored cols i.val j.val| ≤ 628)

theorem blockC_eq (M : Letter → Table) (e : Bool) (m : Fin 7)
    (rows : List Test) (cols : Sample.Rows) :
    blockC M e m rows cols = compact M e m rows cols := by
  simp only [blockC,compact,Array.getElem_ofFn,Fin.eta,vectorC_eq]

end Kinetic.Uniform.Grid.Fast
