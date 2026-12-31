"""Independent numerical audit from the paper. All certification arithmetic is rational.
Use --vectors DIRECTORY to compare the exported nonempty Lean vector declarations.
"""
from pathlib import Path
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product
import re
from review_endpoints import transitions, DELTA, T, WEIGHTS

P=Path(__file__).parent
S=10**30
RADIUS=4*(DELTA+F(65,S))
D=10**26
CHECK_BOUND=F(19372,D)+RADIUS

def reflect(x):
    return sum(((x>>i)&1)<<(-i%6) for i in range(6))

def apply(rows,v):
    return [sum(a*b for a,b in zip(row,v))//S for row in rows]

def normalized_step(d,rows):
    # Evaluate the integer polynomial by exact Horner evaluation on all basis columns.
    B=[[0]*64 for _ in range(64)]
    for j in range(T,-1,-1):
        c=WEIGHTS[j]*d**(T-j)
        C=[[sum(w*B[k][z] for k,w in row) for z in range(64)] for row in rows]
        for i in range(64):
            C[i][i]+=c
        B=C
    denom=sum(WEIGHTS)*d**T
    assert all(sum(row)==denom and min(row)>=0 for row in B)
    return [[v*S//denom for v in row] for row in B]

def all_rows(a,b):
    d,M=transitions(a,b)
    K={l:normalized_step(d,M[l]) for l in 'ABC'}
    rows={('',m):[int(x.bit_count()==m)*S for x in range(64)] for m in range(7)}
    for t in range(1,5):
        for p in product('ABC',repeat=t):
            w=''.join(p)
            if w.count('C')<=1:
                for m in range(7):
                    rows[w,m]=apply(K[w[0]],rows[w[1:],m])
    assert len(rows)==7*80
    for (w,_),v in rows.items():
        if 'C' not in w:
            assert all(v[x]==v[reflect(x)] for x in range(64))
    return rows

def inv_trace(G):
    # Full rational Gauss-Jordan on each small Gram matrix.
    n=len(G)
    A=[[F(v) for v in row]+[F(i==j) for j in range(n)] for i,row in enumerate(G)]
    for i in range(n):
        diag=A[i][i]
        assert diag>0
        A[i]=[x/diag for x in A[i]]
        for j in range(n):
            if j!=i:
                c=A[j][i]
                A[j]=[x-c*y for x,y in zip(A[j],A[i])]
    # Validate that the exact right inverse is indeed an inverse.
    assert all(sum(G[i][k]*A[k][n+j] for k in range(n))==int(i==j)
               for i in range(n) for j in range(n))
    return sum(A[i][n+i] for i in range(n))

def blocks(name,vals):
    out=[]
    for extra,widths in [(0,[1,4,9,12,9,4,1]),(1,[1,6,15,20,15,6,1])]:
        for m,width in enumerate(widths):
            xs=[x for x in range(64) if x.bit_count()==m and (extra or x<=reflect(x))]
            assert len(xs)==width
            vectors=[v for (w,t),v in vals.items() if w and w.count('C')<=extra]
            assert len(vectors)==7*(79 if extra else 30)
            G=[[sum(v[x]*v[y] for v in vectors) for y in xs] for x in xs]
            trace=inv_trace(G)*S**2
            # ||B^+||_2^2 <= ||B^+||_F^2 = trace((B^T B)^-1)
            # ||B-true||_2^2 <= (#entries) RADIUS^2
            bound=trace*len(xs)*len(vectors)*RADIUS**2
            assert bound<1
            ceiling=1
            while bound*ceiling*10<1:
                ceiling*=10
            out.append((name,extra,m,width,len(vectors),-(-trace.numerator//trace.denominator),
                        len(str(ceiling))-1))
    return out

def compare(path,tag,vals):
    source=(path/f'VIVectors{tag}.lean').read_text()
    decls=re.findall(r'^def v'+tag+r'([ABC]+)_([0-6]) : Row := ⟨([0-9,]+)⟩$',source,re.M)
    assert len(decls)==len(re.findall(r'^def v'+tag+r'[ABC]+_',source,re.M))>0
    worst=0
    reversed_disagreements=0
    mirrored_disagreements=0
    for w,t,row in decls:
        row=list(map(int,row.split(',')))
        assert len(row)==64
        for x,mass in enumerate(row):
            diff=abs(mass*S-vals[w,int(t)][x]*D)
            worst=max(worst,diff)
            assert F(diff,D*S)<=CHECK_BOUND
            if F(abs(mass*S-vals[w[::-1],int(t)][x]*D),D*S)>CHECK_BOUND:
                reversed_disagreements+=1
            if F(abs(mass*S-vals[w,int(t)][reflect(x)]*D),D*S)>CHECK_BOUND:
                mirrored_disagreements+=1
    assert reversed_disagreements and mirrored_disagreements
    return (tag,len(decls),64*len(decls),-(-worst//S),reversed_disagreements,mirrored_disagreements)

def write(name,rows):
    out=''.join('\t'.join(map(str,row))+'\n' for row in rows)
    (P/name).write_text(out)
    print(out,end='')

if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--vectors',type=Path)
    opt=parser.parse_args()
    rs=[('parameter','extra','count','width','rows','inverse_trace_ceiling','p_with_product_sq_lt_10_to_minus_p')]
    cs=[('tag','vector_count','cells','max_abs_diff_ceiling_1e-26','failed_cells_reversed','failed_cells_mirrored')]
    for name,tag,a,b in [('baseline','O',F(3,2),F(400)),('revised','R',F(1),F(1340))]:
        vals=all_rows(a,b)
        rs+=blocks(name,vals)
        if opt.vectors:
            cs.append(compare(opt.vectors,tag,vals))
    write('review_full.tsv',rs)
    if opt.vectors:
        write('review_vectors.tsv',cs)
