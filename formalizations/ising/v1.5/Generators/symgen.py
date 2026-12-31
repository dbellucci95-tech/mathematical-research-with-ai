from generate import *
import re
def pp(s=""):print(s,file=f)
def end():pp("end Kinetic.Uniform.Grid.Fast.VI");f.close()
def perm(a,b,c):
 return [sum(((x>>i&1)^c)<<((a*i+b)%6) for i in range(6)) for x in I]
specs=[('rotate',1,1,0),('mirror',-1,0,0),('complement',1,0,1)]
f=open('VIMaps.lean','w')
pp('''import VISymmetry
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192''')
for n,a,b,c in specs:
 v=perm(a,b,c)
 pp(f'def {n}F (i : Idx) : Idx := '+tree(0,64,lambda j:str(v[j])))
 pp(f'def {n}G (i : Idx) : Idx := '+tree(0,64,lambda j:str(v.index(j))))
 pp(f'''def {n} : Equiv.Perm Idx where
  toFun := {n}F
  invFun := {n}G
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel''')
for z in [0,1]:
 for l in [0,1]:
  t=('R' if z else 'O')+'AB'[l]
  group=[(a,b,c,perm(a,b,c)) for a in [1,-1] for b in range(1 if l else 6) for c in range(z+1)]
  reps=sorted(set(min(v[x] for a,b,c,v in group) for x in I))
  print(t,len(reps),reps)
  assert len(reps)==[[13,40],[8,20]][z][l]
  def expr(a,b,c):
   s='Equiv.refl Idx'
   for g in ['mirror']*int(a==-1)+['rotate']*b+['complement']*c:s=f'({s}).trans {g}'
   return s
  pp('def reps'+t+' : List Idx := ['+','.join(map(str,reps))+']')
  pp('def group'+t+' : List (Equiv.Perm Idx) := ['+','.join(expr(a,b,c) for a,b,c,v in group)+']')
  pp(f'''theorem cover{t} : reps{t}.length = {len(reps)} ∧
    ∀ x : Idx, (group{t}.any (fun e => reps{t}.contains (e x))) = true := by
  decide +kernel''')
end()
for z in ['O','R']:
 Z='true' if z=='R' else 'false'
 f=open('VIMoves'+z+'.lean','w')
 pp('import VIMaps')
 for L in 'ABC':pp('import VIGround'+z+L)
 pp('''namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192''')
 for n,A,B in [('mirror','A','A'),('rotate','A','A'),('mirror','B','B'),('rotate','B','C')]+([('complement','A','A'),('complement','B','B')] if z=='R' else []):
  pp(f'''theorem {n}{z}{A} :
    conjugate {n} (qBase {Z} .{A}).read (qBase {Z} .{B}).read := by
  simp only [base{z}{A}'''+(f',base{z}{B}' if A!=B else '')+''']
  unfold conjugate
  decide +kernel''')
 if z=='O':
  pp('''theorem invalid_flip : ¬ conjugate complement (qBase false .A).read (qBase false .A).read := by
  intro h
  have E := h 0 1
  rw [baseOA] at E
  exact (by decide +kernel : rd (qOA 1) 0 ≠ rd (qOA (complement 1)) (complement 0)) E''')
 end()
 s=Path('VIVectors'+z+'.lean').read_text()
 defs=re.findall(r'theorem pass\d+ : .*?decide \+kernel',s,re.S)
 assert len(defs)==14
 f=open('VISharp'+z+'.lean','w')
 pp('import VIVectors'+z)
 pp('''namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192''')
 for d in defs:pp(d.replace('theorem pass','theorem margin').replace('≤ 628','≤ 38'))
 end()
p=Path('VISharpR.lean')
p.write_text(p.read_text().replace('end Kinetic.Uniform.Grid.Fast.VI','''theorem attained38 :
    |(rd (vs25.get ⟨12,by decide +kernel⟩) 51 : ℤ) - stored columns25 12 9| = 38 ∧
    (block true 4).get ⟨9,by decide +kernel⟩ = 51 ∧ rows25.get ⟨12,by decide +kernel⟩ = ([.B,.B,.B,.B],4) := by
  decide +kernel
end Kinetic.Uniform.Grid.Fast.VI'''))
