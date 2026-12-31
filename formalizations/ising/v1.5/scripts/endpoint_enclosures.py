"""External integer certificates. No imports from the supplied experiments or formal project."""
from fractions import Fraction as F
from itertools import product
from math import lcm,factorial
from functools import lru_cache
D=10**24
T=32
u=F(51,20)
delta=u**(T+1)/factorial(T+1)/(1-u/(T+2))
# Maximum singular-value error is <= Frobenius error. Each input state
# contributes exactly one possible initial count, seven terminal levels per word.
err=F(1,10**14)
assert 79*7*64*(4*(2*delta+F(65,D)))**2<err**2
def transition(a,b,tag):
    rows=[]
    for x in range(64):
        v={}
        for i in range(6):
            w=12 if i==tag else 1
            q=a*b**(sum((x>>(j%6))&1 for j in (i-1,i+1))-1)
            v[x^(1<<i)]=F(w,17)*(1 if x>>i&1 else q)/(1+q)
        v[x]=1-sum(v.values())
        assert min(v.values())>=0 and sum(v.values())==1
        rows.append(v)
    J=lcm(*(p.denominator for v in rows for p in v.values()))
    vrows=[[(i,int(p*J)) for i,p in v.items()] for v in rows]
    W=[51**j*20**(T-j)*(factorial(T)//factorial(j)) for j in range(T+1)]
    den=sum(W)*J**T
    # Compute the normalized truncated exponential exactly before a single rounding.
    H=[[int(i==j) for i in range(64)] for j in range(64)]
    S=[[0]*64 for _ in range(64)]
    for j in range(T+1):
        m=W[j]*J**(T-j)
        S=[[x+m*y for x,y in zip(s,h)] for s,h in zip(S,H)]
        H=[[sum(p*H[i][k] for i,p in v) for k in range(64)] for v in vrows]
    assert all(sum(s)==den and min(s)>=0 for s in S)
    return [[x*D//den for x in s] for s in S]
def reflect(x):
    return sum((x>>i&1)<<((-i)%6) for i in range(6))
def blocks(S,extra):
    menu=[w for n in range(1,5) for w in product('ABC',repeat=n) if w.count('C')<=extra]
    assert len(menu)==(79 if extra else 30)
    @lru_cache(None)
    def vector(w,t):
        if not w:return [D*int(y.bit_count()==t) for y in range(64)]
        v=vector(w[1:],t)
        return [sum(x*y for x,y in zip(row,v))//D for row in S[w[0]]]
    cols=list(zip(*(vector(w,t) for w in menu for t in range(7))))
    gram=[]
    for k in range(7):
        X=[cols[x] for x in range(64) if x.bit_count()==k and (extra or x<=reflect(x))]
        gram.append([[sum(x*y for x,y in zip(a,b)) for a in X] for b in X])
    assert [len(g) for g in gram]==([1,6,15,20,15,6,1] if extra else [1,4,9,12,9,4,1])
    return gram
def exact_div(x,y):
    q,r=divmod(x,y)
    assert r==0
    return q
def positive(A):
    # Fraction-free leading minors. A nonpositive minor rules out positive definiteness.
    prev=1
    while A:
        z=A[0][0]
        if z<=0:return False
        A=[[exact_div(z*b-x[0]*y,prev) for b,y in zip(x[1:],A[0][1:])] for x in A[1:]]
        prev=z
    return True
def boundary(G,x,low):
    sign=1 if low else -1
    n,d=x.numerator,x.denominator
    return all(positive([[sign*(v*d-int(i==j)*n*D**2) for j,v in enumerate(row)] for i,row in enumerate(g)]) for g in G)
def certify(G,target,low,num=1):
    # Compare eigenvalues of Gram to num * squared endpoints. Shrink the
    # rounding bin by twice the proved error bound for the unnormalized matrix.
    x=F(target,10**6)
    r=F(1,2*10**6)-2*err
    assert x>r
    assert boundary(G,num*(x-r)**2,low)==low
    assert boundary(G,num*(x+r)**2,low)!=low
    print('PASS',('least' if low else 'largest'),('normalized' if num!=1 else 'raw'),f'{target/1e6:.6f}',flush=True)
for rev,(a,b) in enumerate([(F(3,2),F(400)),(F(1),F(1340))]):
    S={l:transition(a,b,k-1) for k,l in enumerate('ABC')}
    for e in [0,1]:
        G=blocks(S,e)
        print('Revised' if rev else 'Baseline', 'extra pulse' if e else 'ordinary',flush=True)
        certify(G,((2928,3042),(2761,2040))[rev][e],True,(30,79)[e])
        if rev:
            certify(G,(15122,18129)[e],True)
            certify(G,(8883113,17794923)[e],False)
