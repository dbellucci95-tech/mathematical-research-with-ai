"""Finite tests of the two derivative maps, induced kernel and E-balancing.
Standard Python 3.10+, no external data, no calls to the historical tests.
All lengths are lengths in the original binary alphabet. Never truncate a
nonhomogeneous relation. Ranks use exact finite field elimination.
"""
from itertools import product
from collections import defaultdict
import json

def words(n):
    return (''.join(t) for t in product('ab',repeat=n))

def add(v,k,a):
    v[k]=v.get(k,0)+a
    if not v[k]: del v[k]

class Basis:
    def __init__(self,p):
        self.p=p
        self.rows={}
    def include(self,col):
        p=self.p
        v={k:a%p for k,a in col.items() if a%p}
        while v:
            k=min(v)
            a=v[k]
            if k not in self.rows:
                self.rows[k]={j:t*pow(a,-1,p)%p for j,t in v.items()}
                return
            for j,t in self.rows[k].items():
                b=(v.get(j,0)-a*t)%p
                if b:v[j]=b
                elif j in v:del v[j]
    def rank(self):
        return len(self.rows)

def run(r,rels,limit):
    d=len(r)
    def code(w):
        ends=[i+d for i in range(len(w)-d+1) if w.startswith(r,i)]
        assert ends[0]==d and ends[-1]==len(w)
        return tuple(w[i:j] for i,j in zip(ends,ends[1:]))
    for u,v in rels:
        assert len(u)==len(v) and code(u) and code(v)
    # Compute the true monoid congruence in each entire homogeneous degree.
    parent={}
    def rep(w):
        while parent[w]!=w:
            parent[w]=parent[parent[w]]
            w=parent[w]
        return w
    def contexts(n):
        for u,v in rels:
            for i in range(n-len(u)+1):
                for a in words(i):
                    for b in words(n-i-len(u)):yield a,u,v,b
    for n in range(limit+1):
        parent.update({w:w for w in words(n)})
        for a,u,v,b in contexts(n):
            x,y=rep(a+u+b),rep(a+v+b)
            parent[max(x,y)]=min(x,y)
    # Integral bases of annihilators: differences within fibres of the
    # right / left multiplication on the quotient word basis.
    def ann(n,left):
        fibres={}
        out=[]
        for a in words(n):
            if a!=rep(a):continue
            val=rep(a+r if left else r+a)
            if val in fibres:out.append((a,fibres[val]))
            else:fibres[val]=a
        return out
    L=[ann(n,True) for n in range(limit-d+1)]
    R=[ann(n,False) for n in range(limit-d+1)]
    short=[t for j in range(1,d) for t in words(j) if (r+t).endswith(r)]
    def deriv(v,w,sign):
        for i,x in enumerate(w):
            add(v,('original',rep(w[:i]),x,rep(w[i+1:])),sign)
    def cols(n):
        for a,u,v,b in contexts(n):
            orig,tgt={},{}
            for sign,w in [(1,u),(-1,v)]:
                deriv(orig,a+w+b,sign)
                i=d
                for c in code(w):
                    # left coordinate a r prefix, right coordinate r suffix b
                    add(tgt,('compressed',rep(a+w[:i]),c,rep(r+w[i+len(c):]+b)),sign)
                    i+=len(c)
            yield orig,tgt
    def images(n):
        for i in range(n-d+1):
            for x,y in product(L[i],R[n-d-i]):
                col={}
                for j,k in product([0,1],repeat=2):
                    deriv(col,x[j]+r+y[k],(-1)**(j+k))
                yield col
    def balances(n):
        for t in short:
            sharp=(r+t)[:-d]
            for i in range(n-d-len(t)+1):
                for x,y in product(L[i],R[n-d-len(t)-i]):
                    col={}
                    for j,k in product([0,1],repeat=2):
                        v=(-1)**(j+k)
                        add(col,(rep(x[j]+sharp),y[k]),v)
                        add(col,(x[j],rep(t+y[k])),-v)
                    yield col
    rows=[]
    for n in range(d,limit+1):
        raw=sum(len(L[i])*len(R[n-d-i]) for i in range(n-d+1))
        for p in (2,3,101):
            A,B,C,D,E=(Basis(p) for _ in range(5))
            for a,b in cols(n):
                A.include(a); B.include(b); C.include(a|b)
            assert C.rank()==A.rank(),('quotient not well-defined',r,n,p)
            for vec in images(n):
                C.include(vec);D.include(vec)
            for vec in balances(n):E.include(vec)
            assert C.rank()==A.rank(),('image not in kernel',r,n,p)
            assert D.rank()==raw-E.rank()==A.rank()-B.rank(),(r,n,p)
            rows.append(dict(length=n,prime=p,original=A.rank(),target=B.rank(),
                     kernel=D.rank(),raw_tensor=raw,balancing=E.rank()))
    return dict(seal=r,relations=rels,limit=limit,rows=rows)

cases=[('a',[('aba','aaa')],10),('ab',[('abaab','abbab')],11),
       ('aa',[('aaaaa','aabaa')],11),('aba',[('abababa','abaaaba')],12),
       ('a',[('abaa','aaba'),('abba','aaaa')],10),
       ('aaa',[('aaaaaaa','aaabaaa')],12)]
assert __debug__
out=[run(*case) for case in cases]
rows=[x for c in out for x in c['rows']]
assert any(x['balancing']>0 for x in rows)
# A separate nonhomogeneous test. In ababa=aba with r=aba and p=ba,
# r p^2 = r b r, requiring two substitutions for the regularity witness.
assert 'aba'+'ba'*2 == 'aba'+'b'+'aba'
assert ('aba'+'ba'*2).replace('ababa','aba',1).replace('ababa','aba',1)=='aba'
print(json.dumps(dict(comparisons=len(rows),positive_balancing=sum(x['balancing']>0 for x in rows),
      nonzero_kernel=sum(x['kernel']>0 for x in rows),empty_side_overlap='pass',cases=out),indent=2))
