import os,subprocess,re,graphlib,resource,time
from pathlib import Path as P
S={p.stem:p for p in P('.').glob('*.lean')}
ds={n:set(re.findall(r'^import (\S+)',p.read_text(),re.M))&S.keys() for n,p in S.items()}
for p in S.values():
 s=re.sub(r'(?m)^\s*#print\s+axioms\b','',p.read_text())
 s=re.sub(r"/-.*?-/|--[^\n]*","",s,flags=re.S)
 if re.search(r'\b(axiom|admit|sorry|sorryAx|native_decide|unsafe|partial|opaque|implemented_by|extern|trustCompiler)\b',s):
  # Distinguish comments by inspection before adding a new module.
  for i,l in enumerate(s.splitlines()):
   if re.search(r'\b(axiom|admit|sorry|sorryAx|native_decide|unsafe|partial|opaque|implemented_by|extern|trustCompiler)\b',l):print('source check',p,i+1,l)
  raise ValueError(p)
root,=[n for n in ['MonoidVIDirect','IsingVI'] if n in S]
def reach(n):
 return {n}.union(*(reach(x) for x in ds[n]))
assert reach(root)==set(S)
def build(n):
 t=time.monotonic()
 print(n,'start',flush=True)
 subprocess.run(['lean','-j1','-s262144','-o',n+'.olean',n+'.lean'],check=True)
 print(n,'ok',round(time.monotonic()-t,3),'seconds',S[n].stat().st_size,P(n+'.olean').stat().st_size,'bytes',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'peak KiB so far',flush=True)

import concurrent.futures,sys
plan=graphlib.TopologicalSorter(ds)
if "--plan" in sys.argv:
 for n in plan.static_order(): print(n)
else:
 plan.prepare()
 with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.environ.get("EXT_JOBS","1"))) as pool:
  pending={}
  while plan.is_active():
   for n in sorted(plan.get_ready(),key=lambda x:(not x.startswith("VIGround"),x)):
    pending[pool.submit(build,n)]=n
   done,_=concurrent.futures.wait(pending,return_when=concurrent.futures.FIRST_COMPLETED)
   for f in done:
    f.result()
    plan.done(pending.pop(f))
print('COMPLETE',len(S))
