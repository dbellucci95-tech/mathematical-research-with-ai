"""Emit an integer test vector selected numerically. Its certificate is exact."""
from pathlib import Path
import json
# Numerical search with the smallest eigenvector of B B^T, rounded at 10^6.
x=[0]*64
for k,t in zip([7,11,13,14,19,21,22,25,26,28],
               [-4064,412473,-132254,84757,-416051,49169,260728,166836,-182605,-22365]):
 x[k]=t
 x[63-k]=-t
B=json.loads(Path('certificate.json').read_text())['B']
s=sum(t*t for t in x)
r=sum(sum(x[i]*B[i][k] for i in range(64))**2 for k in range(64))
print('squared norm',s,'squared projection',r,'gap',7*10**44*s-r)
assert s>0 and r < 7*10**44*s
def tree(a,b):
 if b==a+1:return str(x[a])
 m=(a+b)//2
 return f'(if Nat.blt i.val {m} then {tree(a,m)} else {tree(m,b)})'
t='''import VIGram

namespace Kinetic.Uniform.Grid.Fast.VI
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def ray (i : Idx) : ℤ := '''+tree(0,64)+'''

def ztotal (f : Idx → ℤ) := zup (fun i => f ⟨i%64, Nat.mod_lt _ (by decide)⟩) 64

theorem ztotal_eq (f : Idx → ℤ) : ztotal f = ∑ i, f i := by
  rw [ztotal, ←zup_eq, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Nat.mod_eq_of_lt k.isLt,Fin.eta]

theorem ray_int :
    (∑ k, (∑ i, fac i k * ray i)^2) < 7*10^44 * (∑ i, (ray i)^2) := by
  simp only [← ztotal_eq]
  decide +kernel

end Kinetic.Uniform.Grid.Fast.VI
'''
Path('VIRay.lean').write_text(t)
