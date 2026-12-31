"""Generate an upper factor by shifting the negative old integer factor's Gram. Decimal
chooses candidates only. The integer residual and all supports are checked by Lean.
Run with path to the previous certificate.json as the sole argument.
"""
import json,decimal,sys
from pathlib import Path
from decimal import Decimal as F
decimal.getcontext().prec=100
n=64
C=31665897*10**47
B=json.loads(Path(sys.argv[1]).read_text())['B']
assert len(B)==n and all(len(r)==n and all(type(x)==int for x in r) for r in B)
G=[[C*int(i==j)-sum(x*y for x,y in zip(B[i],B[j])) for j in range(n)] for i in range(n)]
H=[[F(0)]*n for _ in range(n)]
for i in range(n):
 for j in range(i+1):
  d=F(G[i][j])-sum(H[i][k]*H[j][k] for k in range(j))
  H[i][j]=d.sqrt() if j==i else d/H[j][j]
U=[[round(x) for x in h] for h in H]
errs=[(abs(G[i][j]-sum(x*y for x,y in zip(U[i],U[j]))),i,j) for i in range(n) for j in range(n)]
assert max(errs)[0]<=10**38
print('entries',len(errs),'shift',C,'max residual',max(errs))
Path('ceiling.json').write_text(json.dumps(dict(C=C,F=U),separators=(',',':'))+'\n')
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
 s+=f'def tf{i} (k : Idx) : ℤ := {tree("k",U[i])}\n'
s+=f'def topfac (i : Idx) : Idx → ℤ := {tree("i",["tf"+str(k) for k in range(n)])}\n'
s+="""
def upperLift : ℤ := 31665897*10^47
def upperDot (l : List Idx) (u v : Idx → ℤ) := (l.map (fun k => u k * v k)).sum
theorem upperDot_eq (l : List Idx) (hl : l.Nodup) (u v : Idx → ℤ)
    (hu : ∀ k : Idx, k ∈ l ∨ u k = 0) : (∑ k, u k * v k) = upperDot l u v := by
  rw [upperDot, ← List.sum_toFinset _ hl]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro k _ h
  have hk := (hu k).resolve_left (fun h' => h (List.mem_toFinset.mpr h'))
  rw [hk, zero_mul]

def upperSpec (i j : Idx) : Prop :=
  |squareSum i j + (∑ k, topfac i k * topfac j k) - (if i=j then upperLift else 0)| ≤ 10^38

def upperCheck (i j : Idx) (l : List Idx) : Bool :=
  decide (|upperDot l (fac i) (fac j) +
    upperDot l (topfac i) (topfac j) - (if i=j then upperLift else 0)| ≤ 10^38)

theorem upperProof (i : Idx) (l : List Idx) (hl : l.Nodup)
    (hs : ∀ k : Idx, k ∈ l ∨ fac i k = 0 ∧ topfac i k = 0)
    (h : ∀ j : Idx, i.val ≤ j.val → upperCheck i j l = true) :
    ∀ j : Idx, i.val ≤ j.val → upperSpec i j := by
  intro j hj
  rw [upperSpec,squareSum_eq,upperDot_eq l hl (fac i) (fac j) (fun k => (hs k).imp_right And.left),
    upperDot_eq l hl (topfac i) (topfac j) (fun k => (hs k).imp_right And.right)]
  exact of_decide_eq_true (h j hj)

theorem upperSwap {i j : Idx} (h : upperSpec j i) : upperSpec i j := by
  simp only [upperSpec,squareSum_eq] at h ⊢
  simpa only [mul_comm (fac j _) (fac i _),mul_comm (topfac j _) (topfac i _),eq_comm (a:=j)] using h
end Kinetic.Uniform.Grid.Fast.VI
"""
Path('VICeilingBase.lean').write_text(s)
end='end Kinetic.Uniform.Grid.Fast.VI\n'
def make(i):
 support=[k for k in range(n) if B[i][k] or U[i][k]]
 return f"""
def tl{i} : List Idx := {support}
theorem ceilingRow{i} : ∀ j : Idx, ({i} : Idx).val ≤ j.val → upperSpec {i} j :=
  upperProof {i} tl{i} (by decide +kernel) (by decide +kernel) (by decide +kernel)
"""
for b in range(2):
 s='import VICeilingBase\n'+head+''.join(make(i) for i in range(32*b,32*b+32))+end
 Path(f'VICeilingPart{b}.lean').write_text(s)
s='import VICeilingPart0\nimport VICeilingPart1\n'+head+'''
theorem ceiling_bound : ∀ i j : Idx, |squareSum i j + (∑ k, topfac i k * topfac j k) -
    (if i=j then 31665897*10^47 else 0)| ≤ 10^38 := by
  have above : ∀ i j : Idx, i.val ≤ j.val → upperSpec i j :=
    exhaust (fun i => ∀ j, i.val ≤ j.val → upperSpec i j)
      ⟨'''+', '.join('ceilingRow'+str(i) for i in range(64))+'''⟩
  intro i j
  rcases le_total i.val j.val with h|h
  · exact above i j h
  · exact upperSwap (above j i h)
'''+end
Path('VICeiling.lean').write_text(s)
