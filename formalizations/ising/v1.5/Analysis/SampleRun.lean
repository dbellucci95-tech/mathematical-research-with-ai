import SampleCached
namespace Kinetic.Uniform.Grid.Fast
open Sample
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

def group0 (M : Letter → Table) :=
  blockC M false 0 rows0 columns0 &&
  blockC M false 1 rows1 columns1 &&
  blockC M false 2 rows2 columns2 &&
  blockC M false 3 rows3 columns3 &&
  blockC M false 4 rows4 columns4 &&
  blockC M false 5 rows5 columns5 &&
  blockC M false 6 rows6 columns6
theorem group_eq0 (M : Letter → Table) : group0 M = batch0 M := by
  simp only [group0,batch0,blockC_eq]
def group1 (M : Letter → Table) :=
  blockC M true 0 rows7 columns7 &&
  blockC M true 1 rows8 columns8 &&
  blockC M true 2 rows9 columns9 &&
  blockC M true 3 rows10 columns10 &&
  blockC M true 4 rows11 columns11 &&
  blockC M true 5 rows12 columns12 &&
  blockC M true 6 rows13 columns13
theorem group_eq1 (M : Letter → Table) : group1 M = batch1 M := by
  simp only [group1,batch1,blockC_eq]
def group2 (M : Letter → Table) :=
  blockC M false 0 rows14 columns14 &&
  blockC M false 1 rows15 columns15 &&
  blockC M false 2 rows16 columns16 &&
  blockC M false 3 rows17 columns17 &&
  blockC M false 4 rows18 columns18 &&
  blockC M false 5 rows19 columns19 &&
  blockC M false 6 rows20 columns20
theorem group_eq2 (M : Letter → Table) : group2 M = batch2 M := by
  simp only [group2,batch2,blockC_eq]
def group3 (M : Letter → Table) :=
  blockC M true 0 rows21 columns21 &&
  blockC M true 1 rows22 columns22 &&
  blockC M true 2 rows23 columns23 &&
  blockC M true 3 rows24 columns24 &&
  blockC M true 4 rows25 columns25 &&
  blockC M true 5 rows26 columns26 &&
  blockC M true 6 rows27 columns27
theorem group_eq3 (M : Letter → Table) : group3 M = batch3 M := by
  simp only [group3,batch3,blockC_eq]
def checked (z : Bool) : Bool :=
  let M := allC z
  if z then group2 M.read && group3 M.read else group0 M.read && group1 M.read

theorem checked_eq (z : Bool) : checked z = test z := by
  simp only [checked,test,allC_eq,group_eq0,group_eq1,group_eq2,group_eq3]

theorem rank_checked (z : Bool) (b k : ℝ) (nk : k ≠ 0) (p : params z b k)
    (h : checked z = true) : endpointRank b k nk false = 40 ∧ endpointRank b k nk true = 64 :=
  rank z b k nk p ((checked_eq z).symm.trans h)
end Kinetic.Uniform.Grid.Fast
