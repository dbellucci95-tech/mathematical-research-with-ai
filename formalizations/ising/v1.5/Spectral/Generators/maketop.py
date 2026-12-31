"""Verify the second integer direction and emit its complete reduction."""
from pathlib import Path
import json
# A numerical candidate, rounded to one part per million.
x=[0]*64
for k,t in zip([7,11,13,14,19,21,22,25,26,28],
               [243320,210357,222974,243759,209597,204522,217464,218400,217000,244072]):
 x[k]=x[63-k]=t
B=json.loads(Path('certificate.json').read_text())['B']
s=sum(t*t for t in x)
r=sum(sum(x[i]*B[i][k] for i in range(64))**2 for k in range(64))
print('squared norm',s,'squared projection',r,'gap',r-31665895*10**47*s)
assert s>0 and r > 31665895*10**47*s
def tree(a,b):
 if b==a+1:return str(x[a])
 m=(a+b)//2
 return f'(if Nat.blt i.val {m} then {tree(a,m)} else {tree(m,b)})'
t='''import VIRay

namespace Kinetic.Uniform.Grid.Fast.VI
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def topRay (i : Idx) : ℤ := '''+tree(0,64)+'''

theorem top_int :
    31665895 * 10^47 * (∑ i, (topRay i)^2) < (∑ k, (∑ i, fac i k * topRay i)^2) := by
  simp only [← ztotal_eq]
  decide +kernel

end Kinetic.Uniform.Grid.Fast.VI
'''
Path('VITopRay.lean').write_text(t)
