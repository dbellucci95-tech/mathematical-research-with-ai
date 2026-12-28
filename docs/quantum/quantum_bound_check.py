"""Small algebraic and numerical checks of the strengthened memory proof."""
import sympy as s
import numpy as np
from numpy.linalg import norm, svd
h,r,t=s.symbols('h r t')
g=t*(3*h/2+r-t)
end=h+r-s.Rational(1,2)
assert s.simplify(s.diff(g,t).subs(t,end)-(1-r-h/2))==0
q=s.expand(g.subs(t,end)-(1-r-h)*h)
assert s.diff(q,h,2)==3
assert s.simplify(q.subs(h,0)-(r/2-s.Rational(1,4)))==0
assert s.simplify(q.subs(h,r)-(3*r*r-r/4-s.Rational(1,4)))==0
assert s.factor(q.subs(h,r))==(3*r-1)*(4*r+1)/4
print("exact algebra after normalizing lambda to 1: PASS")
rng=np.random.default_rng(20261228)
def rand(m,n):return rng.normal(size=(m,n))+1j*rng.normal(size=(m,n))
def scalar(X):
    # Hilbert--Schmidt projection to scalar 2x2 blocks
    m,n=np.array(X.shape)//2
    return np.kron(X.reshape(m,2,n,2).trace(axis1=1,axis2=3)/2,np.eye(2))
for k in range(1,6):
    for _ in range(200):
        # model matrix rank <= 2k as in the actual reshaping
        M=rand(2*(k+3),2*k)@rand(2*k,2*(k+2))
        M/=norm(M)
        P=scalar(M)
        left,sigm,righth=svd(P[::2,::2])
        M=np.kron(left.conj().T,np.eye(2))@M@np.kron(righth.conj().T,np.eye(2))
        P=scalar(M)
        X=M-P
        A,B=M[:2*k,:2*k],M[:2*k,2*k:]
        C,G=M[2*k:,:2*k],M[2*k:,2*k:]
        G0=P[2*k:,2*k:]
        hh=norm(G0)**2
        eta=norm(X)**2
        assert hh<=eta+1e-10
        assert norm(G-C@np.linalg.solve(A,B))<1e-9
        assert abs(np.vdot(G0,G)-hh)<1e-10
        assert hh<=np.sqrt(hh/2)*svd(G,compute_uv=False).sum()+1e-10
        assert abs(norm(B)**2+norm(G)**2-(eta+hh-norm(X[:,:2*k])**2))<1e-10
        # Separate stress test of the traceless-block perturbation bound
        weights=np.exp(rng.random(k)); base=np.kron(np.diag(weights),np.eye(2))
        perturb=rand(2*k,2*k);perturb-=scalar(perturb)
        perturb*=rng.random()*weights.min()/norm(perturb)
        assert svd(base+perturb,compute_uv=False)[-1]>=weights.min()-np.sqrt(.75)*norm(perturb)-1e-10
        w=rand(2*k,1);w/=norm(w);v=base@w;v/=norm(v)
        rw=w.reshape(k,2).T;rv=v.reshape(k,2).T
        assert abs(norm(scalar(v@w.conj().T))**2-np.trace((rw@rw.conj().T)@(rv@rv.conj().T))/2)<1e-10
print("1000 low-rank and traceless-block checks: PASS")
