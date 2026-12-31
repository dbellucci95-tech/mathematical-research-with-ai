"""Build every local analysis module, using only local sources and the supplied pinned environment."""
import concurrent.futures,graphlib,os,pathlib,re,subprocess,sys,time
from pathlib import Path
assert Path('MonoidRelease.lean').exists()
names={s.stem:s for s in Path().glob('*.lean')}
deps={n:set(re.findall(r'^import (\S+)',s.read_text(),re.M)) for n,s in names.items()}
ext=sorted(set.union(*deps.values())-names.keys())
for d in ext:
 if d.split('.')[0] not in ['Mathlib','MonoidPaper','IsingPaper','Evidence','GraphPaper','Std','Lean']: sys.exit('unregistered '+d)
print('external',*ext,flush=True)
plan=graphlib.TopologicalSorter({n:s & names.keys() for n,s in deps.items()})
plan.prepare()
def build(n):
 t=time.monotonic()
 p=subprocess.run(['lean','-s131072','-j','2','-o',n+'.olean',n+'.lean'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 print(n,p.returncode,round(time.monotonic()-t,2),p.stdout,flush=True)
 if p.returncode: raise RuntimeError(n)
 return n
with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.getenv("JOBS","3"))) as pool:
 work=set()
 while plan.is_active():
  work.update(pool.submit(build,n) for n in sorted(plan.get_ready()))
  done,work=concurrent.futures.wait(work,return_when=concurrent.futures.FIRST_COMPLETED)
  for f in done: plan.done(f.result())
print('BUILD OK',len(names))
