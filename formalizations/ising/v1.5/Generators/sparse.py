from generate import *
f=open('VIStencil.lean','w')
def put(s):
 print(s,file=f)
put('''import VILaws
namespace Kinetic.Uniform.Grid.Fast.VI
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
abbrev F := Nat → Nat → Nat → Nat
def skip (f : F) (z x y : Nat) := if Nat.beq y 0 then z else f z x y
def mac (z x y : Nat) := Nat.add z (Nat.mul x y)
theorem skip_eq (z x y : Nat) : skip mac z x y = mac z x y := by
   cases y <;> rfl
''')
def gen(ind,g,fn):
 u='0'
 for j in ind:u=f'({g} {u} x.n{j} {fn(j)})'
 return u
put('def evalFull (f : F) (x y : Row) := '+gen(I,'skip f',lambda j:'y.n'+str(j)))
put('''theorem eval_eq (x y : Row) : evalFull mac x y / D = dot x y := by
  simp only [evalFull,skip_eq]
  rfl

def stencil (f : F) (q : Idx → Row) (x : Row) := tab fun i => evalFull f x (q i)
theorem stencil_step (q : Idx → Row) (x : Row) :
    finish (stencil mac q x) = step q x := by
  apply_fun tab ∘ rd
  · simp only [Function.comp_apply,tab_rd]
    congr 1
    change tab (rd (finish (stencil mac q x))) = tab (rd (step q x))
    congr 1
    funext j
    rw [rd_div,stencil,rd_tab,eval_eq,step,rd_tab]
  · intro x y h
    simpa only [Function.comp_apply,tab_rd] using h
end Kinetic.Uniform.Grid.Fast.VI'''.replace('  apply_fun tab ∘ rd\n  · simp only [Function.comp_apply,tab_rd]\n    congr 1\n    change tab (rd (finish (stencil mac q x))) = tab (rd (step q x))\n    congr 1\n    funext j\n    rw [rd_div,stencil,rd_tab,eval_eq,step,rd_tab]\n  · intro x y h\n    simpa only [Function.comp_apply,tab_rd] using h','  rw [←tab_rd (finish _), ←tab_rd (step _ _)]\n  apply congrArg tab\n  funext j\n  rw [rd_div,stencil,rd_tab,eval_eq,step,rd_tab]'))
f.close()
for z,L,k in initials():
 f=open(f'VIProof{k}.lean','w')
 q=list(matrix(z,L))
 put(f'''import VIStencil
import VIGround{k}
import VICompute{k}
import VISeries
namespace Kinetic.Uniform.Grid.Fast.VI
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def st{k} (f : F) (x : Row) : Row := '''+row(gen([j for j in I if q[j][i]],'f',lambda j:str(q[j][i])) for i in I))
 put(f'''theorem st{k}_ok (f : F) (x : Row) : stencil f q{k} x = st{k} f x := by rfl
theorem step{k} : step q{k} = sparse{k} := by
  funext x
  rw [←stencil_step, st{k}_ok]
  rfl
theorem exp{k} : tableKernel {str(z).lower()} .{L} = fun i => rd (r{k} i) := by
  refine closed _ _ q{k} sparse{k} _ base{k} step{k} ?_
  apply exhaust
  exact ⟨'''+','.join(f'run{k}{i}' for i in I)+'⟩\nend Kinetic.Uniform.Grid.Fast.VI')
 f.close()
