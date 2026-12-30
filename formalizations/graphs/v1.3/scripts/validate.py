"""Compare reviewed claims with theorem inventories produced by Lean."""
import sys,json,copy
from pathlib import Path
here=Path(__file__).resolve().parents[1]
def need(c,msg):
 if not c:raise ValueError(msg)
policy=json.loads((here/'scripts/required.json').read_text())
scopes=json.loads((here/'scripts/scopes.json').read_text())
def readfiles(paths):
 rows=set()
 for path in paths:
  for line in Path(path).read_text().splitlines():
   m,n,a,h=line.split('\t')
   ax=tuple(sorted(a.split(','))) if a else ()
   need(set(ax)<={'Classical.choice','Quot.sound','propext'},'unexpected axiom '+n)
   rows.add((m,n,ax,int(h)))
 return rows
def check(data,rows):
 need(rows==reference,'theorem set, types or axiom sets differ')
 names={t[1] for t in rows}
 items=data['claims']
 need(len(items)==len(policy),'number of claims')
 need(len({c['id'] for c in items})==len(policy),'duplicate claim')
 for c in items:
  k=c['id']
  need(k in policy,'unknown claim '+k)
  status,decls=policy[k]
  need(scopes[k]==c["scope"],"changed claim scope "+k)
  need(c['status']==status and c['declarations']==decls,'status or evidence changed '+k)
  need(bool(c['scope']) and (status!='VERIFIED' or bool(decls)),'no evidence '+k)
  need(status=='VERIFIED' or bool(c['remaining']),'missing qualification '+k)
  need(set(decls)<=names,'missing declaration '+str(set(decls)-names))
 need(data['all_substantive_claims_verified']==all(s=='VERIFIED' for s,_ in policy.values()),'false overall completion')
reference=readfiles([here/'logs/reference.tsv'])
data=json.loads((here/'THEOREM_COVERAGE.json').read_text())
rows=readfiles(sys.argv[1:])
check(data,rows)
print('checked',len(policy),'targets and',len(rows),'distinct module/name/type/axiom records')
def expect_fail(label,d,r):
 try:check(d,r)
 except ValueError as e: print('rejected',label,str(e)[:110]);return
 raise SystemExit('negative control unexpectedly passed '+label)
d=copy.deepcopy(data); d['claims'].pop();expect_fail('omitted target',d,rows)
d=copy.deepcopy(data);d['all_substantive_claims_verified']=not d['all_substantive_claims_verified'];expect_fail('false completion flag',d,rows)
for c in data['claims']:
 if c['status']!='VERIFIED':
  d=copy.deepcopy(data);d['claims'][data['claims'].index(c)]['status']='VERIFIED';expect_fail('false upgrade '+c['id'],d,rows)
r=rows.copy();r.remove(next(t for t in rows if t[1]=='SC.graph_main'));expect_fail('missing theorem',data,r)
r=rows.copy();t=r.pop();r.add((*t[:3],t[3]+1));expect_fail('changed type',data,r)
d=copy.deepcopy(data); d['claims'][5]['scope']='tree-width'; expect_fail('wrong width invariant',d,rows)
d=copy.deepcopy(data); d['claims'][5]['declarations'].remove('SC.Width.tw_partition_iff'); expect_fail('missing twin-width converse',d,rows)
d=copy.deepcopy(data); d['claims'][6]['declarations'].remove('SC.paper_main'); expect_fail('weaker principal claim',d,rows)
