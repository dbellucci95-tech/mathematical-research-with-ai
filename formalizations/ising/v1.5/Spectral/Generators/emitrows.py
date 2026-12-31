"""Generate all 79 x 7 chronological endpoint rows for the revised two-clock menu.
Run python3 emitrows.py PATH_TO_ISING where that directory contains pilot/ and Extension/.
"""
from itertools import product
from pathlib import Path
import json,sys
root=Path(sys.argv[1])
exec((root/'pilot'/'emit.py').read_text().split("with open('Pilot")[0])
def wl(w):return '['+','.join('.'+a for a in w)+']'
hdr='''namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
'''
end='end Kinetic.Uniform.Grid.Fast.VI\n'
def imports(mods):return ''.join('import '+m+'\n' for m in mods)
def send(n,im,body):Path(n+'.lean').write_text(imports(im)+hdr+'\n'.join(body)+'\n'+end)
def name(w,t):return f'u{w}_{t}'
def row(v):return '⟨'+','.join(str(x) for x in v)+'⟩'
menu=[''.join(w) for n in range(1,5) for w in product('ABC',repeat=n) if w.count('C')<=1]
assert len(menu)==79
ks={L:[[c//D for c in a] for x,j,p,a in data(True,L) if j==32] for L in 'ABC'}
values={}
defs=[]
for t in range(7):
 n=name('',t)
 values[n]=[D if x.bit_count()==t else 0 for x in range(64)]
 defs.append(f'def {n} := terminalRow {t}')
for w in menu:
 for t in range(7):
  n=name(w,t)
  p=name(w[1:],t)
  values[n]=[sum(x*y for x,y in zip(r,values[p]))//D for r in ks[w[0]]]
  defs.append(f'def {n} : Row := '+row(values[n]))
rows=[[w,t,name(w,t),values[name(w,t)]] for w in menu for t in range(7)]
Path('rows.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
def tree(i,n,fn,key):
 if n==1:return fn(i)
 k=i+n//2
 return f'(if Nat.blt {key} {k} then {tree(i,n//2,fn,key)} else {tree(k,n-n//2,fn,key)})'
defs.append('def rows553 (w : Fin 79) (t : Fin 7) : Row := '+tree(0,79,lambda i:tree(0,7,lambda j:name(menu[i],j),'t.val'),'w.val'))
send('VIEntries',['VIEndpoints'],defs)
for t in range(7):
 cert=[f'theorem c{name("",t)} : vectorT (get true) {t} [] = rd {name("",t)} := empty true {t}']
 for w in menu:
  n=name(w,t)
  a=w[0]
  p=name(w[1:],t)
  cert.extend([f'theorem h{n} : ok (step rR{a} {p}) {n} = true := by decide +kernel',f'theorem c{n} : vectorT (get true) {t} {wl(w)} = rd {n} := extend .{a} expR{a} c{p} _ h{n}'])
 send(f'VIBy{t}',['VIProofR'+a for a in 'ABC']+['VIEntries'],cert)
def distinct(n):
 ty=[f'theorem check{n} (P : Fin {n} → Prop)']+[f'    (h{i} : P {i})' for i in range(n)]+['    : ∀ i, P i := by']
 lines=[f'  refine Fin.forall_fin_succ.mpr ⟨h{i},?_⟩' for i in range(n-1)]+[f'  exact Fin.forall_fin_one.mpr h{n-1}']
 return ty+lines
send('VIByCase',['VIEntries'],distinct(79)+distinct(7))
goal='vectorT (get true) t ((menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩) = rd (rows553 w t)'
for t in range(7):
 statement=goal.replace(' t ',f' {t} ').replace(' t)',f' {t})')
 body=[f'theorem slot_{t} : ∀ w : Fin 79, {statement} :=',
       f'  check79 (fun w => {statement})']+[f'    c{name(w,t)}' for w in menu]
 send(f'VICheck{t}',['VIByCase',f'VIBy{t}'],body)
send('VIPlusVectors',[f'VICheck{t}' for t in range(7)],[f'theorem rows553_eq : ∀ (w : Fin 79) (t : Fin 7), {goal} := by',f'  intro w',f'  exact check7 (fun t => {goal})']+[f'    (slot_{t} w)' for t in range(7)])
