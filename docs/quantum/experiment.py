"""Independent design checks. Python 3.10+ and NumPy. No optimizer or random inputs."""
from functools import lru_cache
from itertools import product, permutations
from math import ceil, log, isqrt, sqrt, cosh, sinh, hypot
import numpy as np

# Directed interval arithmetic on multiples of 10^-24. No floats in the proofs.
S=10**24
class Interval:
    def __init__(self,l,h=None):
        self.l=l
        self.h=l if h is None else h
        assert type(self.l) is int and type(self.h) is int and self.l<=self.h
    def __neg__(self):return Interval(-self.h,-self.l)
    def __add__(self,b):
        b=I(b)
        return Interval(self.l+b.l,self.h+b.h)
    __radd__=__add__
    def __sub__(self,b):return self+(-I(b))
    def __rsub__(self,b):return (-self)+b
    def __mul__(self,b):
        b=I(b)
        ts=[self.l*b.l,self.l*b.h,self.h*b.l,self.h*b.h]
        return Interval(min(ts)//S,-((-max(ts))//S))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=I(b)
        assert b.l>0
        return self*Interval(S*S//b.h,-((-S*S)//b.l))
    def root(self):
        return Interval(isqrt(self.l*S),isqrt(self.h*S)+1)
    def mid(self):return (self.l+self.h)/(2*S)
def I(x):return x if isinstance(x,Interval) else Interval(S*int(x))
def hundred(x):return Interval(x*(S//100))

@lru_cache(None)
def series(X,odd):
    # cosh(sqrt(x)) or sinh(sqrt(x))/sqrt(x), x=X/10000 in [0,10]
    assert 0<=X<=100000
    a=b=l=h=S
    for j in range(1,33):
        D=10000*(2*j+odd)*(2*j-1+odd)
        a=a*X//D
        b=-((-b*X)//D)
        l+=a;h+=b
    # every ratio beyond this point is below 1/2
    return Interval(l,h+b)
def polar(t,a,b,g):
    # all four inputs given in hundredths
    u=a+b;v=a-b
    X=lambda w:(t*w)**2//10000
    assert (t*u)%100==0 and (t*v)%100==0 and (t*g)%100==0
    d=series(X(g),0)-hundred(t*g//100)*series(X(g),1)/2
    ss=X(v)+X(g)
    f=d*hundred(t*u//100)*series(X(u),1)-hundred(t*v//100)*series(ss,1)
    C=d*series(X(u),0)+series(ss,0)
    return f/C
lo_best=-S;hi_runner=-S;total=0
for a,b,g in product(range(10,101),range(2,11),range(80,121)):
    if b>=a or g<a+b+5:continue
    total+=1
    short=-polar(100,a,b,g);long=polar(200,a,b,g)
    low=min(short.l,long.l);high=min(short.h,long.h)
    if low>lo_best:
        if lo_best!=-S:hi_runner=max(hi_runner,best_high)
        lo_best=low;best_high=high;best=(a,b,g)
    else:hi_runner=max(hi_runner,high)
assert best==(90,2,97) and lo_best>hi_runner and total==29044
print('grid size, best (hundredths), margin and lead floor',total,best,lo_best//(S//10**9), (lo_best-hi_runner)//(S//10**9),'in 1e-9')
for aa,bb,gg in [(900,20,970),(200,8,1000),(350,28,1000)]:
    a=aa/1000;b=bb/1000;g=gg/1000
    X=np.diag([1.,1.,-1.,-1.]);Id=np.eye(4)
    W=np.eye(16).reshape(4,4,4,4).transpose(0,1,3,2).reshape(16,16)
    H=-a*np.kron(X,Id)-b*np.kron(Id,X)+g*W
    eigen,V=np.linalg.eigh(H);u=a+b;v=a-b;s=hypot(g,v)
    for t in [.125,1.,2.]:
        vals=np.exp(-t*eigen)
        rho=(V*vals)@V.T/vals.sum()
        M=np.trace(np.kron(Id,X)@rho);w=np.trace(W@rho)
        C=(cosh(g*t)-.5*sinh(g*t))*cosh(u*t)+cosh(s*t)
        p=((cosh(g*t)-.5*sinh(g*t))*sinh(t*u)-v/s*sinh(t*s))/C
        q=((.5*cosh(g*t)-sinh(g*t))*cosh(t*u)-g/s*sinh(t*s))/C
        assert max(abs(p-M),abs(q-w),abs(vals.sum()-8*C))<1e-11
        if aa==900 and t in [1.,2.]:
            assert abs(M-polar(int(100*t),*best).mid())<1.e-12
        if aa==900 and t==1.:
            print('short pair acceptance and polarization %.10f %.10f'%((1+p*p)/2,2*p/(1+p*p)))
        print('a b g t m W',a,b,g,t,'%.10f %.10f'%(M,w))
# Precision needed when the decision requires two signs and negative SWAP.
for allowance in [0.,.015]:
    print('one-sided 3-test budget',allowance,[ceil(2*log(60)/(v-allowance)**2) for v in [.04702,.08414,.54099]])
    print("simultaneous 95% intervals, detect signs",allowance,[ceil(8*log(120)/(v-2*allowance)**2) for v in [.04702,.08414,.54099]])
print('selected four Pauli means, radius .003',ceil(2*log(160)/.003**2))

# Independent algebraic check on every lifted root in one chart.
def det4(A):
    n=len(A)
    out=I(0)
    for p in permutations(range(n)):
        b=I((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n)))
        for i,j in enumerate(p):b=b*A[i,j]
        out=out+b
    return out
def rot(x):
    w,a,b,c=x
    return np.array([[w*w+a*a-b*b-c*c,2*(a*b-w*c),2*(a*c+w*b)],
                     [2*(a*b+w*c),w*w-a*a+b*b-c*c,2*(b*c-w*a)],
                     [2*(a*c-w*b),2*(b*c+w*a),w*w-a*a-b*b+c*c]],object)
def s_mul(A,x):
    return np.array([[y*x for y in row] for row in A],object)
eps=hundred(12)
u=4*eps/(1+(1-16*eps*eps).root())
c=2*(1-16*eps*eps)/(4+(16-64*eps*eps*(1-16*eps*eps)).root())
assert 0<u.l and u.root().h<506*S//1000 and 0<c.l and c.h<S
D=np.diag([eps,2*eps,3*eps]);zero=I(0);one=I(1)
for sx,sz in product([1,-1],repeat=2):
    q=np.array([zero,sx*(u*(1+c)/2).root(),zero,sz*(u*(1-c)/2).root()],object)
    R=rot(q)
    G=R+D+R@D@R
    # At the analytic rank-one point G is symmetric and positive semidefinite
    assert np.trace(G).l>51*S//100
    v=G[:,2];norm=sum(a*a for a in v).root()
    A=v[0]/norm;B=v[2]/norm
    P=np.array([[zero,one,zero],[B,zero,-A]],object)
    J=[]
    for basis in np.eye(4,dtype=int):
        basis=np.array([I(int(z)) for z in basis],object)
        dR=s_mul(rot(q+basis)-rot(q-basis),I(1)/2)
        J.append((P@(dR+dR@D@R+R@D@dR)@P.T).ravel())
    J=np.array(J,object).T
    H=J.T@J
    for i in range(4):H[i,i]-=hundred(35)*hundred(35)
    mins=[det4(H[:i,:i]).l for i in range(1,5)]
    assert min(mins)>0
    print('axes signs, Sylvester floors (1e-6), surviving contrast',sx,sz,[x//(S//10**6) for x in mins],
          '%.10f'%((np.trace(G)*hundred(21)/(8*(1+u)*(1+u))).mid()))
r=I(25)/1000;L=hundred(128);d=hundred(51);K=hundred(322)
gap=d-L*r
margin=hundred(35)*r-K*r*r/I(2).root()-L*L*r*r/gap
clear=margin/I(2).root()/((1+L*r/gap)*(1+L*r/gap))
scale=(I(21)/800)/((1+I(531*531)/1000000)*(1+I(531*531)/1000000))
assert (scale*clear).l>50*S//1000000
print('sigma_2 enclosure floor on r=.025, in 1e-9',(scale*clear).l//(S//10**9))
print('PASS')
