import re,sys
from generate import *
src=Path('../Analysis/SampleWitnesses.lean')
rows=[]
for j,h in re.findall(r'def rows(\d+) : List Test := (.*)',src.read_text()):
 assert len(rows)==int(j)
 rows.append([(''.join(re.findall('[ABC]',w)),int(t)) for w,t in re.findall(r'\(\[([^\]]*)\],(\d)\)',h)])
assert len(rows)==28
def wl(w):return '['+','.join('.'+a for a in w)+']'
hdr='''namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
'''
for v,z in enumerate(['O','R']):
 Z=str(bool(v)).lower()
 kers={L:[[c//D for c in a] for x,j,p,a in data(bool(v),L) if j==32] for L in 'ABC'}
 rng=range(v*14,14+v*14)
 pairs=sorted({(w[i:],t) for j in rng for w,t in rows[j] for i in range(len(w)+1)},key=lambda u:(len(u[0]),u))
 print(z,len(pairs),[len(rows[j]) for j in rng])
 def name(w,t):return f'v{z}{w}_{t}'
 defs=[]; cert=[]
 vals={}
 for w,t in pairs:
  n=name(w,t)
  if not w:
   vals[n]=[D if x.bit_count()==t else 0 for x in I]
   defs.append(f'def {n} := terminalRow {t}')
   cert.append(f'theorem c{n} : vectorT (get {Z}) {t} [] = rd {n} := empty {Z} {t}')
  else:
   a=w[0];prev=name(w[1:],t);q=kers[a]
   vals[n]=[sum(x*y for x,y in zip(r,vals[prev]))//D for r in q]
   defs.append(f'def {n} : Row := '+row(vals[n]))
   defs.append(f'theorem h{n} : ok (step r{z}{a} {prev}) {n} = true := by decide +kernel')
   cert.append(f'theorem c{n} : vectorT (get {Z}) {t} {wl(w)} = rd {n} := extend .{a} exp{z}{a} c{prev} _ h{n}')
 for j in rng:
  b=str((j//7)%2==1).lower();m=j%7
  valsn=','.join(name(w,t) for w,t in rows[j])
  defs.append(f'''def vs{j} : List Row := [{valsn}]
theorem pass{j} : ∀ i : Fin vs{j}.length, ∀ k : Slot {b} {m},
    |(rd (vs{j}.get i) ((block {b} {m}).get k) : ℤ) - stored columns{j} i.val k.val| ≤ 628 := by decide +kernel''')
  link='.nil'
  for w,t in rows[j][::-1]:link=f'(.cons c{name(w,t)} {link})'
  cert.append(f'''theorem block{j} : compact (get {Z}) {b} {m} rows{j} columns{j} = true := by
  refine assemble _ _ _ _ _ vs{j} ?_ pass{j}
  exact {link}''')
 for group in range(v*2,v*2+2):
  cert.append(f'''theorem complete{group} : batch{group} (get {Z}) = true := by
  simp only [batch{group},'''+','.join(f'block{j}' for j in range(7*group,7*group+7))+''',Bool.and_true]''')
 cert.append(f'''theorem checked{z} : checked {Z} = true := by
  rw [checked_eq]
  simp only [test,Bool.false_eq_true,if_false,if_true,complete{2*v},complete{2*v+1},Bool.and_true]''')
 for typ,im,body in [('Vectors',['VICompute'+z+a for a in 'ABC']+['VIEndpoints'],defs),('Final',['VIProof'+z+a for a in 'ABC']+['VIVectors'+z],cert)]:
  Path(f'VI{typ}{z}.lean').write_text(''.join('import '+imp+'\n' for imp in im)+hdr+'\n'.join(body)+'\nend Kinetic.Uniform.Grid.Fast.VI\n')
