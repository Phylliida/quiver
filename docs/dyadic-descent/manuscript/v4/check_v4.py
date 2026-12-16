"""Exact checks of the v4 prototype. See README.md for scope."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
from random import Random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import laurent as l
ma = l.ma


def direct(B,k,t):
    # Independently evaluate the formula with rational (possibly negative) powers.
    A=ma.identity(len(B))
    for i in range(len(B)):
        A[i][i]=1+t
    for (i,j),e in k.items():
        A[i][j]=-B[i][j]*F(-t)**e
        A[j][i]=-B[i][j]*t*F(-t)**(-e)
    return A


def verify_polys(B,k,expected=None):
    n=len(B)
    data=l.polynomials(B,k)
    if expected is not None:
        assert data and data[0]==expected
    if data:
        f,col=data
        shift=max([0]+[-e for e in k.values()]+[e-1 for e in k.values()])
        for t in (2,-3):
            A=direct(B,k,t)
            assert ma.frac_det(A)==ma.qeval(f,t)
            # column 0 of adj = signed minors deleting row 0, column i
            for i,c in enumerate(col):
                minor=ma.frac_det([row[:i]+row[i+1:] for row in A[1:]])
                assert ma.qeval(c,t)==(-1)**i*minor*t**(shift*(n-1))
    return data


def verify_mutation(B,u,counters):
    # BFS from the pivot makes every incident exponent zero. For the
    # representative after mutation give the new OUTGOING arrows exponent 1.
    V=ma.mutate(B,u)
    k=l.cochain(B,u)
    h=l.cochain(V,u)
    # BFS trees coincide: only edges within the first layer can change.
    # Shift an entire branch for each new outgoing neighbour.
    height={u:0}
    queue=l.deque([u])
    while queue:
        x=queue.popleft()
        for y,a in enumerate(V[x]):
            if a and y not in height:
                height[y]=-int(a>0) if x==u else height[x]
                queue.append(y)
    for i,j in h:
        h[i,j]+=height[i]-height[j]
    n=len(B)
    for t in (2,-3):
        A=ma.identity(n)
        A[u]=[max(x,0) for x in B[u]]
        A[u][u]=-1
        left=direct(V,h,t)
        M=direct(B,k,t)
        right=ma.mat_mul(ma.transpose(A),ma.mat_mul(M,A))
        assert left==right,(B,u,t,k,h)
        A[u]=[max(-x,0) for x in B[u]]
        A[u][u]=-1
        other=ma.mat_mul(ma.transpose(A),ma.mat_mul(M,A))
        assert all(left[i][j]==other[i][j]*F(-t)**(int(i==u)-int(j==u))
                   for i in range(n) for j in range(n))
    counters['local mutation']+=1
    if any(B[i][j] and not V[i][j] for i in range(n) for j in range(n)):
        counters['with cancellation to zero']+=1
    return V


def affirmative():
    stats=Counter()
    rng=Random(1732)
    for n,kind in product(range(3,8),('finite','affine','wild')):
        for _ in range(20):
            B=[[0]*n for _ in range(n)]
            for i in range(n-1):
                B[i][i+1]=1
            if kind=='affine':
                B[0][-1]=1
            if kind=='wild':
                B[0][1]=3
                for i in range(n):
                    for j in range(i+2,n):
                        B[i][j]=rng.randrange(3)
            B=ma.from_upper(ma.upper(B))
            f=ma.fl_adjugate(ma.coxeter(ma.companion(B,range(n))))[0]
            for _ in range(5):
                B=verify_mutation(B,rng.randrange(n),stats)
            for r in (0,n-1):
                k=l.cochain(B,r)
                assert l.evaluate(B,k,-1)==[[-x for x in row] for row in B]
                verify_polys(B,k,f)
                if any(e not in (0,1) for e in k.values()):
                    stats['non-polynomial representatives']+=1
                trace={}
                assert l.connected(B,trace,r),(ma.upper(B),trace)
                if kind=='wild':
                    o=l.select(B,k,l.evaluate(B,k,1),{})
                    assert o and o.order==l.dy._select(B).order
                else:
                    form,last=l.branch(l.evaluate(B,k,1))
                    assert form==('definite' if kind=='finite' else 'corank-one')
                    assert l.extension(B,last,trace)
            stats[kind]+=1
    print('Known YES, two BFS roots:',dict(stats))


def triangles():
    # Beineke--Bruestle--Hille criterion, independent of both implementations.
    cnt=Counter()
    for x,y,z in product(range(1,11),repeat=3):
        expected=min(x,y,z)<2 or x*x+y*y+z*z-x*y*z>4
        B=ma.from_upper([x,-z,y])
        assert l.decide(B)==expected,(x,y,z)
        cnt[expected]+=1
    print('Cyclic rank 3, multiplicities 1..10:',dict(cnt))


def compare():
    # Cross-check with the earlier decision procedure (shared back end).
    stats=Counter()
    for q in product(range(-2,3),repeat=6):
        B=ma.from_upper(q)
        trace=[]
        result=l.decide(B,trace)
        assert result==l.dy.decide(B),(q,trace)
        stats[result]+=1
        stats[trace[-1]['stop']]+=1
    print('All labelled rank 4, |b| <= 2:',dict(stats))
    rng=Random(2314)
    counts=Counter()
    for n in range(5,9):
        for _ in range(80):
            B=ma.from_upper([rng.choice([-2,-1,0,0,0,1,2]) for _ in range(n*(n-1)//2)])
            t=[]
            result=l.decide(B,t)
            assert result==l.dy.decide(B),(B,t)
            counts[result]+=1
            counts[t[-1]['stop']]+=1
    print('Random ranks 5..8:',dict(counts))


def examples():
    assert l.decide([])
    try:
        l.decide([[0,1],[1,0]])
    except ValueError:
        pass
    else:
        raise AssertionError('non-skew accepted')
    for q,expected,stop in [([12,-10,2],True,'endpoint'),([2,-2,2],False,'excess-corank'),
                           ([4,-3,10],True,'endpoint'),([0,1,1,-1,1,-1],True,'extension'),
                           ([1,2,-2,0,-2,2],False,'obstruction'),([1,-1,1],True,'extension')]:
        B=ma.from_upper(q)
        t=[]
        assert l.decide(B,t)==expected and t[0]['stop']==stop,(q,t)
        if tuple(q)==(0,1,1,-1,1,-1):
            assert (t[0]['last'],t[0]['pivot'])==(3,2)
        if q[0]==12:
            assert t[0]['kernel_signs']==[1,1,-1]
            assert l.polynomials(B,l.cochain(B))==([1,-5,-5,1],[[1,-2,1],[0,-8,12],[10,-14]])
        if q[0]==4:
            assert t[0]['kernel_signs']==[-1,-1,-1] and t[0]['order']==(2,0,1)
        for order in permutations(range(len(B))):
            assert l.decide([[B[i][j] for j in order] for i in order])==expected
    # The spanning path 1,4,3,2 in the negative-exponent example is
    # not the selector's BFS tree; use its cycle and gauge explicitly.
    B=ma.from_upper([-1,1,-1,1,0,1])
    assert l.winding_sum(B,[1,0,3,2])==-1
    k={(1,0):-1,(1,2):0,(0,2):1,(2,3):0,(3,0):0}
    assert ma.is_acyclic(ma.mutate(B,3))
    assert verify_polys(B,k)[0]==l.polynomials(B,l.cochain(B))[0]
    # The congruence at the worked endpoint, independent of the sign test.
    U=[[1,-12,10],[0,1,-2],[0,0,1]]
    P=[[1,0,0],[0,-5,6],[0,-6,7]]
    assert ma.mat_mul(ma.transpose(P),ma.mat_mul(U,P))==[[1,0,-2],[0,1,-2],[0,0,1]]
    B=ma.from_upper([4,-3,10])
    data=l.polynomials(B,l.cochain(B))
    assert data[0]==[1,-2,-2,1]
    R=ma.ExactOrder._spectral(data[0],dominance=False)
    for b in (10,3,4):
        assert R.sign([1,2-b*b,1])==-1
    for i in (0,2,1,0):
        B=ma.mutate(B,i)
    assert ma.upper(B)==(2,-1,0)
    k=2**128
    assert l.decide(ma.from_upper([k+2,-k,2]))
    # Algebraic subroutine including row swaps, arbitrary signs, singular inputs.
    rng=Random(493)
    for n in range(1,8):
        for _ in range(60):
            A=[[rng.randrange(-2,3) for _ in range(n)] for _ in range(n)]
            d=ma.frac_det(A)
            ans=l.det_column(A)
            if d:
                assert ans and ans[0]==d and [sum(a*b for a,b in zip(r,ans[1])) for r in A]==[d]+[0]*(n-1)
            else:
                assert ans is None
    print('Paper examples, relabellings, large triangle and 420 elimination checks passed.')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    examples()
    triangles()
    affirmative()
    compare()
