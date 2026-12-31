from pathlib import Path
import sys
pilot=Path('../pilot/emit.py')
text=pilot.read_text()
exec(text.split("with open('Pilot")[0])
I=range(64)
def row(v):return '⟨'+','.join(str(x) for x in v)+'⟩'
def pp(s=''):print(s,file=f)
def begin(name,imps):
 global f
 f=open(name+'.lean','w')
 for imp in imps:pp('import '+imp)
 pp('''namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
''')
def end():
 pp('end Kinetic.Uniform.Grid.Fast.VI')
 f.close()
def tree(i,n,fn,key='i.val'):
 if n==1:return fn(i)
 k=i+n//2
 return f'(if Nat.blt {key} {k} then {tree(i,n//2,fn,key)} else {tree(k,n//2,fn,key)})'
def struct():
 begin('VIStorage',['SampleRun','IsingWeights'])
 pp('structure Row where')
 for i in I:pp(f'  n{i} : Nat')
 pp('def rd (x : Row) (i : Idx) : Nat := '+tree(0,64,lambda j:f'x.n{j}'))
 pp('def tab (f : Idx → Nat) : Row := '+row(f'f {j}' for j in I))
 pp('def ok (x y : Row) := '+' && '.join(f'Nat.beq x.n{i} y.n{i}' for i in I))
 pp('def aadd (c : Nat) (x v : Row) : Row := '+row(f'Nat.add v.n{i} (Nat.mul c x.n{i})' for i in I))
 pp('def finish (x : Row) : Row := '+row(f'Nat.div x.n{i} {D}' for i in I))
 pp('def zero : Row := '+row([0]*64))
 pp('def start (i : Idx) := tab (fun j => if i = j then D else 0)')
 u='0'
 for j in I:u=f'(Nat.add {u} (Nat.mul x.n{j} y.n{j}))'
 pp('def dot (x y : Row) : Nat := Nat.div '+u+' '+str(D))
 pp('def step (q : Idx → Row) (x : Row) : Row := tab fun i => dot x (q i)')
 pp('def runRow (advance : Row → Row) (x : Row) : Row :=')
 pp('  let p0 := x')
 pp('  let a0 := zero')
 for j,c in enumerate(C):
  pp(f'  let a{j+1} := aadd {c} p{j} a{j}')
  if j<32:pp(f'  let p{j+1} := advance p{j}')
 pp('  finish a33')
 end()
def initials():
 for z in [False,True]:
  for L in 'ABC':yield z,L,('R' if z else 'O')+L
def qsrc(z,L,k):
 q=list(matrix(z,L))
 begin('VIBase'+k,['VIStorage'])
 for i in I:pp(f'def q{k}{i} : Row := '+row(q[j][i] for j in I))
 pp(f'def q{k} (i : Idx) : Row := '+tree(0,64,lambda j:f'q{k}{j}'))
 pp(f'''theorem base{k} : (qBase {str(z).lower()} .{L}).read = fun i j => rd (q{k} j) i := by
  funext i j
  have C : ∀ i j : Idx, (qBase {str(z).lower()} .{L}).read i j = rd (q{k} j) i := by
    simp only [qBase,saveT_eq]
    decide +kernel
  exact C i j''')
 def dot(i):
  u='0'
  for j in I:
   if q[j][i]:u=f'(Nat.add {u} (Nat.mul x.n{j} {q[j][i]}))'
  return f'Nat.div {u} {D}'
 pp(f'def sparse{k} (x : Row) : Row := '+row(dot(i) for i in I))
 pp(f'theorem step{k} : step q{k} = sparse{k} := by funext x; rfl')
 end()
def power(z,L,k):
 begin('VIPower'+k,['VIBase'+k])
 for x,j,p,a in data(z,L):
  if j==32:
   pp(f'def r{k}{x} : Row := '+row(v//D for v in a))
   pp(f'theorem run{k}{x} : ok (runRow sparse{k} (start {x})) r{k}{x} = true := by decide +kernel')
 pp(f'def r{k} (i : Idx) : Row := '+tree(0,64,lambda j:f'r{k}{j}'))
 end()
if __name__=='__main__':
 struct()
 for args in initials():qsrc(*args);power(*args)
