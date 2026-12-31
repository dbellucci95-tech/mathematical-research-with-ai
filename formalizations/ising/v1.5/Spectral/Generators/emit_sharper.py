"""Generate a sharper factor by shifting the OLD integer factor's Gram. Decimal
chooses candidates only. The integer residual and all supports are checked by Lean.
Run with path to the previous certificate.json as the sole argument.
"""
import json,decimal,sys
from pathlib import Path
from decimal import Decimal as F
decimal.getcontext().prec=100
n=64
C=79*(20397**2-20395**2)*10**38
B=json.loads(Path(sys.argv[1]).read_text())['B']
assert len(B)==n and all(len(r)==n and all(type(x)==int for x in r) for r in B)
G=[[sum(x*y for x,y in zip(B[i],B[j]))-C*int(i==j) for j in range(n)] for i in range(n)]
H=[[F(0)]*n for _ in range(n)]
for i in range(n):
 for j in range(i+1):
  d=F(G[i][j])-sum(H[i][k]*H[j][k] for k in range(j))
  H[i][j]=d.sqrt() if j==i else d/H[j][j]
U=[[round(x) for x in h] for h in H]
errs=[(abs(G[i][j]-sum(x*y for x,y in zip(U[i],U[j]))),i,j) for i in range(n) for j in range(n)]
assert max(errs)[0]<=10**38
print('entries',len(errs),'shift',C,'max residual',max(errs))
Path('sharper.json').write_text(json.dumps(dict(C=C,F=U),separators=(',',':'))+'\n')
def tree(x,a,l=0):
 if len(a)==1 or len(set(a))==1:return str(a[0])
 h=len(a)//2
 return f'(if Nat.blt {x}.val {h+l} then {tree(x,a[:h],l)} else {tree(x,a[h:],h+l)})'
head='''
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
'''
s='import VIGram\n'+head
for i in range(n):
 s+=f'def sf{i} (k : Idx) : ℤ := {tree("k",U[i])}\n'
s+=f'def sharper (i : Idx) : Idx → ℤ := {tree("i",["sf"+str(k) for k in range(n)])}\n'
s+="""
def rawLift : ℤ := 79*(20397^2-20395^2)*10^38
def sparseDot (l : List Idx) (u v : Idx → ℤ) := (l.map (fun k => u k * v k)).sum
theorem sparseDot_eq (l : List Idx) (hl : l.Nodup) (u v : Idx → ℤ)
    (hu : ∀ k : Idx, k ∈ l ∨ u k = 0) : (∑ k, u k * v k) = sparseDot l u v := by
  rw [sparseDot, ← List.sum_toFinset _ hl]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro k _ h
  have hk := (hu k).resolve_left (fun h' => h (List.mem_toFinset.mpr h'))
  rw [hk, zero_mul]

def rawSpec (i j : Idx) : Prop :=
  |squareSum i j - ((∑ k, sharper i k * sharper j k) + if i=j then rawLift else 0)| ≤ 10^38

def sparseLift (i j : Idx) (l : List Idx) : Bool :=
  decide (|sparseDot l (fac i) (fac j) -
    (sparseDot l (sharper i) (sharper j) + if i=j then rawLift else 0)| ≤ 10^38)

theorem sparseProof (i : Idx) (l : List Idx) (hl : l.Nodup)
    (hs : ∀ k : Idx, k ∈ l ∨ fac i k = 0 ∧ sharper i k = 0)
    (h : ∀ j : Idx, i.val ≤ j.val → sparseLift i j l = true) :
    ∀ j : Idx, i.val ≤ j.val → rawSpec i j := by
  intro j hj
  rw [rawSpec,squareSum_eq,sparseDot_eq l hl (fac i) (fac j) (fun k => (hs k).imp_right And.left),
    sparseDot_eq l hl (sharper i) (sharper j) (fun k => (hs k).imp_right And.right)]
  exact of_decide_eq_true (h j hj)

theorem rawSwap {i j : Idx} (h : rawSpec j i) : rawSpec i j := by
  simp only [rawSpec,squareSum_eq] at h ⊢
  simpa only [mul_comm (fac j _) (fac i _),mul_comm (sharper j _) (sharper i _),eq_comm (a:=j)] using h
end Kinetic.Uniform.Grid.Fast.VI
"""
Path('VISharperBase.lean').write_text(s)
end='end Kinetic.Uniform.Grid.Fast.VI\n'
def make(i):
 support=[k for k in range(n) if B[i][k] or U[i][k]]
 return f"""
def sl{i} : List Idx := {support}
theorem sharpRow{i} : ∀ j : Idx, ({i} : Idx).val ≤ j.val → rawSpec {i} j :=
  sparseProof {i} sl{i} (by decide +kernel) (by decide +kernel) (by decide +kernel)
"""
for b in range(2):
 s='import VISharperBase\n'+head+''.join(make(i) for i in range(32*b,32*b+32))+end
 Path(f'VISharperPart{b}.lean').write_text(s)
s='import VISharperPart0\nimport VISharperPart1\n'+head+'''
theorem sharper_bound : ∀ i j : Idx, |squareSum i j - ((∑ k, sharper i k * sharper j k) +
    if i=j then 79*(20397^2-20395^2)*10^38 else 0)| ≤ 10^38 := by
  have above : ∀ i j : Idx, i.val ≤ j.val → rawSpec i j :=
    exhaust (fun i => ∀ j, i.val ≤ j.val → rawSpec i j)
      ⟨'''+', '.join('sharpRow'+str(i) for i in range(64))+'''⟩
  intro i j
  rcases le_total i.val j.val with h|h
  · exact above i j h
  · exact rawSwap (above j i h)
'''+end
Path('VISharper.lean').write_text(s)
