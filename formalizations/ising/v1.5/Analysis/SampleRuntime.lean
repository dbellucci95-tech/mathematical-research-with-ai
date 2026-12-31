import SampleFast
namespace Kinetic.Uniform.Grid.Fast
open Sample
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def compact (M : Letter → Table) (e : Bool) (m : Fin 7)
    (rows : List Test) (cols : Sample.Rows) : Bool :=
  let v := Array.ofFn fun i : Fin rows.length => vectorT M (rows.get i).2 (rows.get i).1
  decide (∀ i : Fin rows.length, ∀ j : Slot e m,
     |((v[i.val]'(by simp [v])) ((block e m).get j):ℤ) - stored cols i.val j.val| ≤ 628)

theorem compact_eq (z e : Bool) (m : Fin 7) (rows : List Test) (cols : Sample.Rows) :
    compact (get z) e m rows cols = compareBlock (kernels z) e m rows cols := by
  simp only [compact,Array.getElem_ofFn,Fin.eta,vector_eq,compareBlock,point]


def batch0 (M : Letter → Table) :=
  compact M false 0 rows0 columns0 &&
  compact M false 1 rows1 columns1 &&
  compact M false 2 rows2 columns2 &&
  compact M false 3 rows3 columns3 &&
  compact M false 4 rows4 columns4 &&
  compact M false 5 rows5 columns5 &&
  compact M false 6 rows6 columns6
theorem batch_eq0 (z : Bool) : batch0 (get z) = check0 (kernels z) := by
  simp only [batch0,check0,compact_eq]
def batch1 (M : Letter → Table) :=
  compact M true 0 rows7 columns7 &&
  compact M true 1 rows8 columns8 &&
  compact M true 2 rows9 columns9 &&
  compact M true 3 rows10 columns10 &&
  compact M true 4 rows11 columns11 &&
  compact M true 5 rows12 columns12 &&
  compact M true 6 rows13 columns13
theorem batch_eq1 (z : Bool) : batch1 (get z) = check1 (kernels z) := by
  simp only [batch1,check1,compact_eq]
def batch2 (M : Letter → Table) :=
  compact M false 0 rows14 columns14 &&
  compact M false 1 rows15 columns15 &&
  compact M false 2 rows16 columns16 &&
  compact M false 3 rows17 columns17 &&
  compact M false 4 rows18 columns18 &&
  compact M false 5 rows19 columns19 &&
  compact M false 6 rows20 columns20
theorem batch_eq2 (z : Bool) : batch2 (get z) = check2 (kernels z) := by
  simp only [batch2,check2,compact_eq]
def batch3 (M : Letter → Table) :=
  compact M true 0 rows21 columns21 &&
  compact M true 1 rows22 columns22 &&
  compact M true 2 rows23 columns23 &&
  compact M true 3 rows24 columns24 &&
  compact M true 4 rows25 columns25 &&
  compact M true 5 rows26 columns26 &&
  compact M true 6 rows27 columns27
theorem batch_eq3 (z : Bool) : batch3 (get z) = check3 (kernels z) := by
  simp only [batch3,check3,compact_eq]
def test (z : Bool) : Bool :=
  let M := get z
  if z then batch2 M && batch3 M else batch0 M && batch1 M

theorem test_eq (z : Bool) : test z = checkAll z := by
  simp only [test,checkAll,batch_eq0,batch_eq1,batch_eq2,batch_eq3]

theorem rank (z : Bool) (b k : ℝ) (nk : k ≠ 0) (p : params z b k)
    (h : test z = true) : endpointRank b k nk false = 40 ∧ endpointRank b k nk true = 64 :=
  sampled_designs z b k nk p ((test_eq z).symm.trans h)
end Kinetic.Uniform.Grid.Fast
