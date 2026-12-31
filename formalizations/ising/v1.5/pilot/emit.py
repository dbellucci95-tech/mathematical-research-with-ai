"""Generate deterministic row checkpoints, plus a small kernel test on six full base rows.
Run from an empty output directory. Set --all to also stream all rounded powers and accumulators.
No digest here serves as a Lean hypothesis."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import sys,json,hashlib,gzip
D=10**26
u=F(51,20)
weights=[u**j/factorial(j) for j in range(33)]
C=[int(D*v/sum(weights)) for v in weights]
def matrix(z,L):
 a,b=(F(1),F(1340)) if z else (F(3,2),F(400))
 for x in range(64):
  row=[F(0)]*64
  for i in range(6):
   y=x^(1<<i)
   t=((x>>((i-1)%6))&1)+((x>>((i+1)%6))&1)-1
   r=a*b**t
   w=12 if (L,i) in [('B',0),('C',1)] else 1
   row[y]=F(w,17)*(1 if x>>i&1 else r)/(1+r)
  row[x]=1-sum(row)
  assert min(row)>=0 and sum(row)==1
  yield [int(v*D) for v in row]
def data(z,L):
 q=list(matrix(z,L))
 nz=[[(j,v) for j,v in enumerate(row) if v] for row in q]
 for x in range(64):
  p=[0]*64;p[x]=D
  acc=[0]*64
  for j,c in enumerate(C):
   acc=[r+c*v for r,v in zip(acc,p)]
   yield [x,j,p,acc]
   if j==32:break
   new=[0]*64
   for k,r in enumerate(p):
    for y,v in nz[k]:new[y]+=r*v
   p=[t//D for t in new]
with open('Pilot.lean','w') as f:
 print('''import SampleCached
namespace Kinetic.Uniform.Grid.Fast
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
''',file=f)
 for z in [False,True]:
  for L in 'ABC':
   name=('revised' if z else 'base')+L
   v=next(matrix(z,L))
   print(f'''def {name}Row : List ℕ := {v}

theorem {name}Zero : ∀ i : Fin 64, (qBase {str(z).lower()} .{L}).read 0 i = {name}Row[i.val]! := by
  simp only [qBase,saveT_eq]
  decide +kernel
#print axioms {name}Zero
''',file=f)
   H=hashlib.sha256()
   out=gzip.open(name+'.jsonl.gz','wb') if '--all' in sys.argv else None
   for row in data(z,L):
    raw=(json.dumps(row,separators=(',',':'))+'\n').encode()
    H.update(raw)
    if out:out.write(raw)
   if out:out.close()
   print(H.hexdigest(),name+'.jsonl')
 print('end Kinetic.Uniform.Grid.Fast',file=f)
