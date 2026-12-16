"""Finite arithmetic checks, not an implementation of the worst-case precision schedule."""
from pathlib import Path
from math import factorial
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'lazy'))
import check_lazy as chk
la=chk.ld.l
stats=Counter()

def interp(B,k):
    # coefficient list low first by forward differences on 1,..,n+1
    n=len(B);p=[F(0)]*(n+1);d=[];v=[1]
    for x in range(1,n+2):
        a=la.det_column(la.evaluate(B,k,x,n))
        d.append(F(a[0],x**(n*n)) if a else F(0))
    for j in range(n+1):
        for i,b in enumerate(v):p[i]+=d[0]*b/factorial(j)
        d=[y-x for x,y in zip(d,d[1:])]
        v=[x-(j+1)*y for x,y in zip([0]+v,v+[0])]
    return p

def signs(p,x):
    # coefficients of f(x+T), scaled by the appropriate denominator powers
    m=x.numerator;d=x.denominator;cs=[p[-1]];D=1
    for c in p[-2::-1]:
        D*=d
        cs=[c*D+m*cs[0]]+[a+m*b for a,b in zip(cs,cs[1:])]+[cs[-1]]
    return [(v>0)-(v<0) for v in cs]

def adj_sample(B,k,b):
    n=len(B);x=b.numerator;y=b.denominator
    # M(b) times x^n y^n, common positive denominator
    A=[[int(i==j)*(x+y)*x**n*y**(n-1) for j in range(n)] for i in range(n)]
    for (i,j),z in k.items():
        w=B[i][j] if z%2 else -B[i][j]
        A[i][j]=w*x**(n+z)*y**(n-z)
        A[j][i]=w*x**(n+1-z)*y**(n-1+z)
    # All cofactors for little examples; use minors rather than rational inverse here.
    def minor(j,i):
        R=[v[:i]+v[i+1:] for u,v in enumerate(A) if j!=u]
        tau=la.det_column(R)
        return 0 if not tau else tau[0]*(-1)**(i+j)
    assert la.det_column(A)
    cols=[[minor(j,i) for i in range(n)] for j in range(n)]
    p=max(range(n),key=lambda j:max(map(abs,cols[j])))
    stats['pivot_not_first']+=int(p!=0)
    return [(a>0)-(a<0) for a in cols[p]]

def verify(B):
    k=la.cochain(B)
    if la.branch(la.evaluate(B,k,1))[0]!='indefinite':return
    n=len(B);p=interp(B,k);f,cols=la.polynomials(B,k);assert p==f
    R=la.ma.ExactOrder._spectral(f,dominance=False);expected=[R.sign(g) for g in cols];assert 0 not in expected
    a=F(1);b=F(2**(n*(1+max(map(abs,la.ma.upper(B))).bit_length())+2))
    for _ in range(n*128+b.numerator.bit_length()):
        t=(a+b)/2
        if min(signs(f,t))>0:b=t
        else:a=t
    assert signs(f,a)==[-1]+[1]*n and signs(f,b)==[1]*(n+1)
    got=adj_sample(B,k,b);assert got==expected or got==[-x for x in expected]
    stats['positive checks']+=1

def laplacians():
    rng=Random(948)
    for n in range(2,7):
        for _ in range(12):
            C=[[0 if i==j else rng.randrange(1,11) for j in range(n)] for i in range(n)]
            L=[[sum(C[i]) if i==j else -C[i][j] for j in range(n)]for i in range(n)]
            for r in range(n):
                nodes=[i for i in range(n) if i!=r];tree=0
                for js in product(*[[j for j in range(n) if i!=j] for i in nodes]):
                    f=dict(zip(nodes,js));w=1
                    for i,j in f.items():
                        w*=C[i][j];x=i
                        for _ in range(n):
                            if x==r:break
                            x=f[x]
                        if x!=r:w=0;break
                    tree+=w
                assert tree==la.det_column([[L[i][j] for j in nodes]for i in nodes])[0]
                stats['tree cofactors']+=1
for B in chk.corpus():verify(B)
for n in [1,5,7,122,2**48]:verify(la.ma.from_upper([2*n+2,-2*n,2]))
laplacians();print(stats)
