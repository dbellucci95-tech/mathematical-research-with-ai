from generate import *
for z,L,k in initials():
 s=Path(f'VIBase{k}.lean').read_text()
 n='def sparse'+k
 d=s.index(n);a=s.index('theorem base');b=s.index('theorem step')
 ps=Path('VIPower'+k+'.lean').read_text().replace('import VIBase'+k,'import VIStorage')
 ps=ps.replace(f'def r{k}0',s[d:b]+f'def r{k}0')
 Path(f'VICompute{k}.lean').write_text(ps)
 base=s[:a]
 head=f'(qBase {str(z).lower()} .{L}).read'
 for i in I:
  base+=f'''theorem qb{k}_{i} : ∀ j : Idx, {head} {i} j = rd (q{k} j) {i} := by
  simp only [qBase,saveT_eq]
  decide +kernel
'''
 base+=f'''theorem base{k} : {head} = fun i j => rd (q{k} j) i := by
  funext i
  apply funext
  exact exhaust (fun x => ∀ j : Idx, {head} x j = rd (q{k} j) x) ⟨'''+','.join(f'qb{k}_{i}' for i in I)+'''⟩ i
end Kinetic.Uniform.Grid.Fast.VI
'''
 Path(f'VIGround{k}.lean').write_text(base.replace('import VIStorage','import VILaws'))
