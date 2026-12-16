"""Exact checks on acyclic systems, separate from the descent driver.

Run with python3 -I -B check_mass.py. All comparisons use Z[rho].
"""
from collections import Counter
from itertools import product, combinations
from pathlib import Path
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from uncapped import ma as m, la

add,sub,mul,lin=m.padd,m.psub,m.pmul,m.lin
cnt=Counter()
rng=Random(1754)


def power(p,k):
    z=[1]
    for _ in range(k):z=mul(z,p)
    return z


def check(E):
    n=len(E);V=range(n)
    if not m.is_connected(m.sym(E)) or la.branch(m.sym(E))[0]!='indefinite':return
    cnt['systems']+=1
    f,aux=m.fl_adjugate(m.coxeter(E))
    R=m.ExactOrder._spectral(f,dominance=False)
    assert not isinstance(R,str)
    sg=R.sign
    inv=m.inv_unitri(E)
    # Direct cofactor polynomials of E+t E^T via E^(-T) adj(tI-Phi)^T.
    aux=[m.transpose(m.mat_mul(C,inv)) for C in reversed(aux)]
    J=[[[W[i][j] for W in aux] for j in V] for i in V]
    assert all(sg(u)>0 for row in J for u in row)
    neighbors=[[j for j in V if j!=i and (E[i][j] or E[j][i])] for i in V]
    deg=[sum(abs(E[i][j]+E[j][i]) for j in neighbors[i]) for i in V]
    # All proper principal minors for n<=5, and all single deletions otherwise.
    for l in range(1,n if n<=5 else 2):
        for S in combinations(V,l):
            H=[[E[i][j] for j in V if j not in S] for i in V if i not in S]
            minor=m.fl_adjugate(m.coxeter(H))[0]
            b=sum(any(j not in S for j in neighbors[i]) for i in S)
            assert sg(sub([0]*b+minor,power([-1,1],b)))>=0
            if l==1:
                i=S[0]; assert not m.ptrim(sub(minor,J[i][i]))
                assert sg(sub(m.pscale(minor,2**(n-1)),[1]))>=0
                assert sg(sub(power([1,1],n-1),minor))>=0
            cnt['deletions']+=1
    # Every chain with only bivalent internal vertices. Weight exponent
    # counts steps against the arrows. Include cycles attached at one end.
    for i in V:
        for j in neighbors[i]:
            a,h,z=i,j,int(j<i)
            while True:
                assert sg(sub([0,0]+J[i][h],[0]*z+[1,-2,1]))>=0
                cnt['corridors']+=1
                if h==i:
                    cnt['closed corridors']+=1;break
                if deg[h]!=2:break
                nxt=next((k for k in neighbors[h] if k!=a),a)
                z+=int(nxt<h);a,h=h,nxt
    def strong(K): # K >= e^2 t^2 / r
        assert sg(sub(mul([0,0,0,1,2,1],K),power([-1,1],4)))>=0
    # Check the short-level criterion directly on every reachable pair.
    out=[0]*n;incoming=[0]*n
    for i in V:
        for j in range(i+1,n):
            if not inv[i][j]:continue
            if sg(sub(mul([-1,2,-1,1],J[j][i]),[0]*3+J[i][j]))>=0:continue
            cnt['short paths']+=1
            assert deg[i]==deg[j]==2 and inv[i][j]==1
            if E[i][j]:
                out[i]+=1;incoming[j]+=1
            K=sub(add(J[i][j],J[j][i]),add(J[i][i],J[j][j]))
            if sg(K)>0:
                cnt['short timelike']+=1;strong(K)
    assert max(out+incoming)<=1
    def kappa(v):
        z=[sum(a*b for a,b in zip(row,v)) for row in E]
        return m.pscale(lin(z,[lin(z,row) for row in J]),-1)
    factor=R.reduce(power([1,1],4*n+4))
    def mass(v,iso=False):
        K=kappa(v);s=sg(K)
        assert s and (not iso or s>0)
        assert sg(sub(mul(m.pscale(K,s),factor),[1,-2,1]))>=0
        if s>0:
            assert sg(sub(m.pscale([0]*7+K,16),power([-1,1],5)))>=0
        else:
            assert sg(add([0]+K,[-1,1]))<=0
            assert sg(add(K,power([1,1],n-1)))>=0
        return s
    G=m.sym(E)
    X=m.identity(n)
    for i,row in enumerate(X):
        if mass(row)>0:
            cnt['timelike simples']+=1;strong(kappa(row))
        for j in neighbors[i]:
            if j<i and G[i][j]==-2:
                mass([x+y for x,y in zip(row,X[j])],True)
                cnt['isotropic']+=1
    # Sample roots of both types by reflecting the simple basis.
    v=X[rng.randrange(n)][:]
    for _ in range(25):
        j=rng.randrange(n)
        v[j]-=sum(x*y for x,y in zip(G[j],v))
        mass(v);cnt['word steps']+=1


def suite():
    for n in range(2,6):
        for w in product(range(4 if n<=4 else 2),repeat=n*(n-1)//2):
            check(m.companion(m.from_upper(w),range(n)))
    # A long directed path and a shortcut back to the same branch point;
    # short levels concentrate on the interior of the directed path.
    for n in (6,8,10,12,16,24):
        for b in (1,2,5):
            E=m.identity(n)
            for i in range(n-2):E[i][i+1]=-1
            E[0][n-2]=-1; E[0][-1]=-b
            check(E)
            E[0][n-2]=0; E[n-2][-1]=-1; E[0][-1]=-b
            if b>1:check(E)
    print(cnt)
    assert cnt['short paths'] and cnt['short timelike'] and cnt['closed corridors']

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    suite()
