"""Produce an integer certificate, with Decimal used for witness search only."""
import json,decimal,itertools
from pathlib import Path
from decimal import Decimal as F
decimal.getcontext().prec=100
n=64
C=79*20395**2*10**38+10**41
D=10**26
X=json.loads(Path('rows.json').read_text())
assert [(w,t) for w,t,_,_ in X]==[(''.join(w),t) for m in range(1,5) for w in itertools.product('ABC',repeat=m) if w.count('C')<=1 for t in range(7)]
assert len(X)==553
V=list(zip(*(r[3] for r in X)))
assert len(V)==64
G=[[sum(a*b for a,b in zip(V[i],V[j])) if i.bit_count()==j.bit_count() else 0 for j in range(n)] for i in range(n)]
H=[[F(0)]*n for _ in range(n)]
for i in range(n):
 for j in range(i+1):
  d=F(G[i][j]-C*int(i==j))-sum(H[i][k]*H[j][k] for k in range(j))
  H[i][j]=d.sqrt() if j==i else d/H[j][j]
B=[[round(x) for x in h] for h in H]
errs=[(abs(G[i][j]-C*int(i==j)-sum(x*y for x,y in zip(B[i],B[j]))),i,j) for i in range(n) for j in range(n)]
assert max(errs)[0]<=10**38
print('entries',len(errs),'shift',C,'max residual',max(errs))
Path('certificate.json').write_text(json.dumps(dict(C=C,G=G,B=B),separators=(',',':'))+'\n')
def tree(x,a,l=0):
 if len(a)==1:return str(a[0])
 h=len(a)//2
 return f'(if Nat.blt {x}.val {h+l} then {tree(x,a[:h],l)} else {tree(x,a[h:],h+l)})'
head='''
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
'''
s='import VIEntries\n'+head
for i in range(n):
 s+=f'def fac{i} (k : Idx) : ℤ := {tree("k",B[i])}\n'
s+=f'def fac (i : Idx) : Idx → ℤ := {tree("i",["fac"+str(k) for k in range(n)])}\n'
s+=Path('ground.txt').read_text()
Path('VIGram.lean').write_text(s)
for b in range(8):
 s='import VIGram\n'+head
 for i in range(8*b,8*b+8):s+=f'theorem gram{i} : ∀ j : Idx, safeEntry {i} j = true := by decide +kernel\n'
 Path(f'VIGram{b}.lean').write_text(s+'end Kinetic.Uniform.Grid.Fast.VI\n')
