"""Cross-check every word and outcome against the separate high-precision recurrence."""
import sys,json
from pathlib import Path
from fractions import Fraction as F
sys.path.insert(0,str(Path(sys.argv[1])/'Adverse'))
from review_full import all_rows,S,CHECK_BOUND
rows=all_rows(F(1),F(1340))
tested=json.loads(Path('rows.json').read_text())
assert len(tested)==553 and len({(w,t) for w,t,_,_ in tested})==553
diffs=[abs(a*S-b*10**26) for w,t,_,v in tested for a,b in zip(v,rows[w,t])]
assert len(diffs)==35392 and max(diffs)<=CHECK_BOUND*S*10**26
print('Full revised comparison',len(diffs),'maximum absolute error x 10^26',F(max(diffs),S))
c=json.loads(Path('certificate.json').read_text())
G=c['G']
B=c['B']
s=F(20395,10**7)
alpha=79*s*s+F(1,10**11)
assert c['C']==10**52*alpha
states=list(range(64))
def check(g,b):
    mx=0
    for i in states:
        for j in states:
            rem=abs(g[i][j]-sum(b[i][k]*b[j][k] for k in states)-(i==j)*c['C'])
            mx=max(mx,rem)
    return mx
e=check(G,B)
assert e<=10**38
print('integer square residual',e)
actual=[[0]*64 for i in states]
for (word,t),r in rows.items():
    if word:
        for i in states:
            for j in states:
                if i.bit_count()==j.bit_count(): actual[i][j]+=r[i]*r[j]
fullerr=max(abs(F(actual[i][j],S*S)-F(G[i][j],10**52)) for i in states for j in states)
assert fullerr < F(1,10**14)
print('Independent Gram difference',fullerr)
assert alpha-64*F(2,10**14)>79*F(203950001,10**11)**2
assert s-F(48,10)*F(424,10**6)==F(43,10**7)
assert s-F(48,10)*F(212,10**6)>s/2
B[0][0]+=10**17
assert check(G,B)>10**38
print('rejected corrupted integer factor')
