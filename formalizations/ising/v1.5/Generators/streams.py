"""Audit the uncompressed data stream by incoming columns. No imported certificate code."""
from fractions import Fraction as F
import math,sys,gzip,json,hashlib
from pathlib import Path
I=range(64);D=10**26
w=[F(51,20)**j/math.factorial(j) for j in range(33)]
C=[D*v//sum(w) for v in w]
def flips(x,i):return x^(1<<i)
def prob(z,l,x,i):
 edge=lambda j:1 if (x >> (j%6))&1 else -1
 odds=(F(1) if z else F(3,2)) * F(1340 if z else 400)**((edge(i+1)+edge(i-1))//2)
 return F(12 if (l,i) in [('B',0),('C',1)] else 1,17)/(1+odds**edge(i))
def q(z,l,x,y):
 if x==y:return D*(1-sum(prob(z,l,x,i) for i in range(6)))//1
 if (x^y).bit_count()!=1:return 0
 return D*prob(z,l,x,(x^y).bit_length()-1)//1
def run(z,l):
 col=[[(x,q(z,l,x,y)) for x in [y]+[flips(y,i) for i in range(6)]] for y in I]
 assert all(len(js)==7 and all(a>0 for _,a in js) for js in col)
 h=hashlib.sha256()
 rows=[]
 with gzip.open(('revised' if z else 'base')+l+'.jsonl.gz','rb') as f:
  for x in I:
   last=None;total=[0]*64
   for j,c in enumerate(C):
    raw=next(f);h.update(raw)
    i,k,p,a=json.loads(raw)
    assert (i,k)==(x,j) and len(p)==len(a)==64
    if not j:assert p==[D*(x==y) for y in I]
    else:
     for y,v in enumerate(p):
      b=sum(last[t]*r for t,r in col[y])
      assert D*v<=b<D*(v+1)
    assert a==[b+c*r for b,r in zip(total,p)]
    last,total=p,a
   rows.append([t//D for t in total])
  assert f.read()==b''
 assert h.hexdigest() in Path('rows.sha256').read_text()
 print(z,l,64*33,h.hexdigest())
 return rows
def reflect(x):return sum(((x>>i)&1)<<(-i%6) for i in range(6))
def rot(x):return (x<<1)%64+x//32
def flip(x):return 63-x
M=json.load(open(sys.argv[1]))
worst=(-1,)
for z in [0,1]:
 K={l:run(z,l) for l in 'ABC'}
 def same(l,r,e):return all(K[l][x][y]==K[r][e(x)][e(y)] for x in I for y in I)
 assert same('A','A',rot) and same('B','C',rot) and same('A','A',reflect) and same('B','B',reflect)
 assert all(same(l,l,flip)==bool(z) for l in 'ABC')
 assert not same('C','B',rot)
 for k in range(14*z,14*z+14):
  block=M[k]
  ids=[x for x in I if x.bit_count()==k%7 and (k%14>=7 or reflect(x)>=x)]
  for i,tok in enumerate(block['rows'].split()):
   word,num=tok.split(':')
   v=[D*(x.bit_count()==int(num)) for x in I]
   for l in word[::-1]:v=[sum(a*b for a,b in zip(row,v))//D for row in K[l]]
   for j,x in enumerate(ids):worst=max(worst,(abs(v[x]-block['B'][i][j]),k,i,j,x,tok))
print('maximum, block, row, column, state, selector',worst)
assert worst[0]==38
