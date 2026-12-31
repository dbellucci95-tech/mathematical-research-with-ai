"""Exact rational endpoint tests made from the printed heat-bath law.
No imports from the certificate generator or rank checker.
"""
from fractions import Fraction as F
from math import lcm, factorial
from pathlib import Path
from itertools import product

T = 32
N = 6
U = F(51, 20)
DELTA = U**(T+1)/factorial(T+1)/(1-U/(T+2))
WEIGHTS = [51**j*20**(T-j)*(factorial(T)//factorial(j)) for j in range(T+1)]

def transitions(a0, b0):
    odds = [a0/b0, a0, a0*b0]
    up = [x/(1+x) for x in odds]
    d = 17*lcm(*(x.denominator for x in up))
    matrices = {}
    for letter, site in [('A',None),('B',0),('C',1),('M',5)]:
        rows = []
        for x in range(64):
            row = []
            for i in range(6):
                m = ((x>>((i-1)%6))&1) + ((x>>((i+1)%6))&1)
                flip = 1-up[m] if (x >> i) & 1 else up[m]
                u = (12 if site==i else 1)*flip*d/17
                assert u.denominator==1 and u > 0
                row.append((x^(1<<i),int(u)))
            row.append((x, d-sum(w for _,w in row)))
            assert row[-1][1] >= 0
            rows.append(row)
        matrices[letter] = rows
    return d,matrices

def endpoint(d,matrices,word,x):
    v=[1]+[0]*63
    for letter in reversed(word):
        rows=matrices[letter]
        z=[0]*64
        for j in range(T,-1,-1):
            c=WEIGHTS[j]*d**(T-j)
            z=[c*v[i]+sum(w*z[y] for y,w in row) for i,row in enumerate(rows)]
        v=z
    return F(v[x],(sum(WEIGHTS)*d**T)**len(word))

def interval(v,err):
    scale=10**14
    def fixed(n):
        return ('-' if n<0 else '')+str(abs(n)//scale)+'.'+str(abs(n)%scale).zfill(14)
    return fixed(int((v-err)*scale//1)),fixed(-int(-(v+err)*scale//1))

def check():
    words=[''.join(w) for k in range(1,5) for w in product('ABC',repeat=k)]
    for extra in [False,True]:
        menu=[w for w in words if w.count('C')<=extra]
        assert len(menu)==(79 if extra else 30)
        assert sorted(menu)==sorted(w[::-1] for w in menu)
    lines=['instance\ttest\tlower\tupper']
    for name,a,b in [('baseline',F(3,2),F(400)),('revised',F(1),F(1340))]:
        d,M=transitions(a,b)
        def p(w,i):
            return endpoint(d,M,w,1<<i)
        AB, BA, cp, cm, mp, mm=p('AB',0),p('BA',0),p('C',1),p('C',5),p('M',1),p('M',5)
        assert cp==mm and cm==mp
        assert BA-AB>4*DELTA and cp-cm>2*DELTA
        for test,value,radius in [('AB_from_0',AB,2),('BA_from_0',BA,2),
           ('AB_minus_BA',AB-BA,4),('C_from_1',cp,1),('C_from_5',cm,1),
           ('C_contrast',cp-cm,2),('mirrored_C_contrast',mp-mm,2)]:
            lines.append('\t'.join([name,test,*interval(value,radius*DELTA)]))
    text='\n'.join(lines)+'\n'
    Path(__file__).with_suffix('.tsv').write_text(text)
    print(text)
    print('Poisson tail upper bound',DELTA,'< 1/10^23:',DELTA<F(1,10**23))

if __name__=='__main__':
    check()
