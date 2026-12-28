"""Independent finite tests of the new statements. Synthetic, fixed seed."""
import numpy as np
from itertools import combinations,product
from fractions import Fraction
from math import ceil
rng=np.random.default_rng(20261228)
def rot(q):
    a,b,c,d=q
    return np.array([[a*a+b*b-c*c-d*d,2*(b*c-a*d),2*(b*d+a*c)],
                     [2*(b*c+a*d),a*a-b*b+c*c-d*d,2*(c*d-a*b)],
                     [2*(b*d-a*c),2*(c*d+a*b),a*a-b*b-c*c+d*d]])
def trial(r):
    v=rng.normal(size=(r,4))
    v/=np.linalg.norm(v)
    return v.T@v,sum(rot(q) for q in v)
for r in range(1,5):
    for _ in range(300):
        A,T=trial(r)
        B,S=trial(4)
        assert np.isclose(4*np.trace(A@B),1+np.trace(T.T@S),atol=1.e-11,rtol=0.)
        H=(A+B)/2
        assert np.trace(H@H)>=np.trace(A@B)-1.e-12
        assert 1+np.trace(T.T@T)>=4/r-1.e-12
print('1200 tests of rotation trace, mixing and rank inequalities passed')
# Singular Choi branches from the equal-block construction with arbitrary filters
def adj(x): return x.T.conj()
def G():return rng.normal(size=(2,2))+1j*rng.normal(size=(2,2))
def ptr(x):return x.reshape(2,2,2,2).transpose(2,1,0,3).reshape(4,4)
bell=np.array([1.,0,0,1.])/np.sqrt(2)
for _ in range(500):
    A=G()
    W=G()
    W/=np.linalg.norm(W,ord=2)
    B=A@W@adj(A)
    A=A@adj(A)
    J=np.block([[A,B],[adj(B),A]])
    Z=np.kron(G(),G())
    K=Z@J@adj(Z)
    K/=np.trace(K).real
    assert min(np.linalg.eigvalsh(K))>=-1.e-12
    assert min(np.linalg.eigvalsh(ptr(K)))>=-1.e-12
    assert (bell@K@bell).real<=0.5+1.e-12
print('500 singular-branch filter and Bell tests passed')
for q in [4,5]:
    pairs=list(combinations(range(q),2))
    n=len(pairs)
    span={0}
    for T in combinations(range(q),3):
        for x in T:
            bit=sum(1<<j for j,P in enumerate(pairs) if x in P and set(P)<=set(T))
            span|={u^bit for u in span}
    assert span=={x for x in range(1<<n) if x.bit_count()%2==0}
    misses=[x^1 for x in span]
    assert all(1<<j in misses for j in range(n)) and 0 not in misses
    assert any(x&y==0 for x in misses for y in misses)
    for p in [(4,3,2,1),(3,2,2),(1,)*4]:
        value=min(max(sum(w for w,x in zip(p,a) if x==j) for j in range(n)) for a in product(range(n),repeat=len(p)))
        assert value==max(p) # fewer seeds than bins
    for N in range(1,50):
        assert max(sum(i%n==j for i in range(N)) for j in range(n))==ceil(N/n)
    print(q,'feeds, legal words',len(span),'one-label randomized floor',Fraction(1,n))
# Extremal arrays with every subset of g entries covering. Each request is its
# set of g-1 missed chart indices, hence the maximum block loss is computable.
count=0
for g,m,N in product(range(1,7),range(1,4),range(1,5)):
    p=list(range(N,0,-1))
    L=max(g,N*m)
    cost=max(sum(p[i] for i in range(N) if set(range(i*m,(i+1)*m))<=set(h)) for h in combinations(range(L),g-1))
    assert cost==sum(p[:(g-1)//m])
    count+=1
print(count,'redundant arrays passed')
for m,t in product(range(1,6),repeat=2):
    for _ in range(50):
        a=rng.exponential(size=(m,t))
        a[rng.uniform(size=a.shape)<.5]=0
        if not a.any(): a[0,0]=1.
        a/=a.sum()
        s=a.sum(axis=1)
        w=np.maximum(s-.5/m,0.)
        assert w.sum()>=.5-1.e-12
        w/=w.sum()
        z=a/np.maximum(s[:,None],.5/m)
        z[:,0]+=1-z.sum(axis=1)
        assert np.max(np.abs(w[:,None]*z*(a==0)))<1.e-12
        assert w@(z*z).sum(axis=1)>=1/t-1.e-12
print('1250 continuous label cutoffs passed')
