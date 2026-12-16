"""Checks for the v5 paper and its one-row implementation. Run without -O."""
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import one_row as v
ma, l = v.ma, v.l


def paper():
    n=3
    B=ma.from_upper([12,-10,2])
    U=ma.companion(B,range(n))
    f=[1,-5,-5,1]
    root=ma.ExactOrder._spectral(f,dominance=False)
    A,F=v.factors(U,root)
    assert A==[[0,-4],[12,-16],[-10,14]]
    assert F==[[0,4],[12,-56],[-10,46]]
    assert not ma.padd(A[0],F[0])
    log=[]
    assert v.decide(B,log)
    t=log[0]
    assert t['P']==[[-2,0,1],[4,-5,0],[5,-6,0]]
    assert t['V']==[[1,-2,-2],[0,1,0],[0,0,1]]
    assert t['steps']==[['reflect',0,1,12,1],['reflect',0,2,10,1],['divide',2,1,4]]
    print('Triangle, bits:',t['max_bits'],'; steps:',t['steps'])
    assert v.decide([])
    try:
        v.decide([[0,1],[1,0]])
        assert False
    except ValueError:
        pass
    for tup,expected,stop in [([4,-3,10],True,'endpoint'),([0,3,-1,1,0,3],True,'endpoint'),
           ([1,2,-2,0,-2,2],False,'route'),([2,-2,2],False,'excess-corank'),
           ([0,1,1,-1,1,-1],True,'game'),([1,-1,1],True,'game')]:
        log=[]
        assert v.decide(ma.from_upper(tup),log)==expected
        assert log[0]['stop']==stop
    k=1<<1024
    # An arbitrarily long string of double-edge reflections in one step.
    info={}
    _,V=v.descend([[1,2],[0,1]],[2*k+1,2*k+3],info)
    assert info['steps']==[['divide',0,1,k]] and V==[[1,-2],[0,1]]
    print('Branch examples, input validation and 1025-bit quotient passed.')


def arithmetic():
    # Independent cofactor expansion at rational t for the matrix identity
    # K(t) = -adj(tI-c)^T U. Then compare signs and rounding at a real zero.
    rng=Random(51)
    checked=0
    for n in range(3,7):
        for trial in range(10):
            U=ma.identity(n)
            for j in range(1,n):
                for i in range(j):
                    U[i][j]=-rng.randrange(3,7) if i+1==j else -rng.randrange(3)
            Ut=ma.transpose(U)
            f,ad=ma.fl_adjugate(ma.coxeter(U))
            r=ma.ExactOrder._spectral(f,dominance=False)
            assert not isinstance(r,str)
            t=2+trial
            pencil=[[U[i][j]+t*Ut[i][j] for j in range(n)] for i in range(n)]
            adj=[[(-1)**(i+j)*ma.frac_det([row[:i]+row[i+1:] for k,row in enumerate(pencil) if k!=j])
                 for j in range(n)] for i in range(n)]
            rhs=[[sum(t**k*B[j][i] for k,B in enumerate(ad[::-1])) for j in range(n)] for i in range(n)]
            assert ma.mat_mul(Ut,adj)==rhs
            A,F=v.factors(U,r)
            b=112
            w=v.rounded(A,F,r,b)
            for a,g,x in zip(A,F,w):
                p=ma.padd(ma.pscale(ma.padd(a,g),1<<(2*b)),ma.pscale(g,1<<b))
                assert r.sign(ma.padd(p,[1-x]))>=0 and r.sign(ma.padd(p,[-1-x]))<=0
                checked+=1
    print('Adjugate checks: 40. Checked rounded components by exact signs:',checked)


def valid_orders():
    # Generated positive instances. Exercise the proof-size row where the
    # selected wild branch requires it. The v4 comparison shares selection.
    rng=Random(52)
    count=Counter()
    for n in (3,4,5):
        for kind in ['finite','affine','wild']:
            for trial in range(10):
                B=ma.identity(n)
                for i in range(n-1):
                    B[i][i+1]=1
                if kind=='affine': B[0][-1]=1
                if kind=='wild':
                    B[0][1]=3
                    if n==5: B[0][4]=1
                B=ma.from_upper(ma.upper(B))
                for i in range(5):
                    B=ma.mutate(B,rng.randrange(n))
                assert v.decide(B) and l.decide(B)
                count[kind]+=1
    print('Generated positive cases:',dict(count))


def triples():
    # Independent rank-three criterion, Beineke--Brüstle--Hille, math/0612213.
    count=Counter()
    stages=Counter()
    for a,b,c in product(range(1,11),repeat=3):
        B=ma.from_upper([a,-c,b])
        expected=min(a,b,c)<2 or a*a+b*b+c*c-a*b*c>4
        logs=[]
        assert v.decide(B,logs)==expected,(a,b,c,logs)
        count[expected]+=1
        stages[logs[0]['stop']]+=1
    print('Cyclic rank-three cases:',dict(count),'; final stages:',dict(stages))


if __name__=='__main__':
    if not __debug__: raise RuntimeError('This test needs assertions enabled')
    paper()
    arithmetic()
    if '--quick' not in sys.argv:
        triples()
        valid_orders()
