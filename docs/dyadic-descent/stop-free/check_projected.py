"""Checks for PROJECTION.md. python3 -I -B check_projected.py [--full]"""
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
from fractions import Fraction
import argparse
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import projected as p
import check
from check import m, expect, check_lazy, plane


def direct():
    # Synthetic rational scalar stand-in for testing the exact comparisons.
    # Set rho=2 and normalization q=f'=1. The resulting test bounds are:
    # timelike >= (1/9)/(n^2*2^(2n+2)*D*Z); spacelike in [1/Z,3^(n-1)].
    class Fake:
        @staticmethod
        def reduce(poly):
            return [sum(x*2**k for k,x in enumerate(poly))]
    def sign(poly):
        v=Fake.reduce(poly)[0]
        return (v>0)-(v<0)
    class P(p.Projected):
        def run(self,h,sign,*args,**kwargs):
            self.test=sign
    for n in (2,3,4,9):
        D=Fraction(9,2);Z=sum(D**j for j in range(n))
        lower=Fraction(1,9)/(n*n*2**(2*n+2)*D*Z)
        v=P(m.identity(n),{'comparisons':0},False)
        v.start([],[],[1],[1,1],Fake(),sign)
        def probe(a,b,gap=False):
            v.A=[[a]]+[[]]*(n-1);v.F=[[b]]+[[]]*(n-1)
            return v.check_projection([1]+[0]*(n-1),gap)
        probe(1,lower);probe(1,lower,True)
        expect('small timelike mass',probe,1,lower/2)
        expect('projection on axis',probe,0,3)
        expect('gap is not timelike',probe,-1,1,True)
        probe(1,-1/Z);probe(-1,3**(n-1))
        expect('small spacelike mass',probe,-1,1/(2*Z))
        expect('large spacelike mass',probe,1,-3**(n-1)-1)
        assert not probe(2,-1) and not probe(-2,1)
        assert probe(-1,2) and probe(1,-2)
        # Rank-free tests use f'(rho) R(v,v) at the same root rho=2.
        v.start([],[],[1],[1,1],Fake(),sign,uniform=True)
        lo=Fraction(1,16*2**7)
        assert not probe(1,lo) and not probe(1,lo,True)
        expect('small timelike mass',probe,1,lo/2)
        assert probe(Fraction(-1,2),1)
        expect('small spacelike mass',probe,-1,Fraction(1,3))
        # Short proof, rho=2: (1+rho)^(-4n-4), both signs.
        v.start([],[],[1],[1,1],Fake(),sign,simple=True)
        lo=Fraction(1,3**(4*n+4))
        probe(1,lo);probe(1,-lo);probe(1,lo,True)
        expect('small timelike mass',probe,1,lo/2)
        expect('small spacelike mass',probe,1,-lo/2)
        expect('gap is not timelike',probe,1,-lo,True)
    # Synthetic rho=2. Three projected slopes inside the central window:
    # h=(0,1/4), c=1, v has (1,-1), w has (2,-7/4).
    # w'=w-v has (1,-3/4); all masses are within the rank-four bounds.
    U=m.identity(4); U[0][1]=1
    v=p.Projected(U,{'comparisons':0},False)
    expect('three walls in one plane',v.start,[[1],[2],[1],[1]],
           [[-1],[Fraction(-7,4)],[1],[1]],[1],[1,1],Fake(),sign)
    print('Window, local dependence, signs and normalized mass bounds passed')


counts=Counter()
uniform_counts=Counter()
simple_counts=Counter()

def compare(B, expected=None, **kwargs):
    if expected is None: expected=check.u.old.dy.decide(B)
    ref=[]
    assert plane.decide(B,ref,detail=True,bits=4,**kwargs)==expected
    for rank_free,simple,stats in ((False,True,simple_counts),(True,False,uniform_counts),(False,False,counts)):
        logs=[]
        verdict=p.decide(B,logs,bits=4,detail=True,uniform=rank_free,simple=simple,**kwargs)
        assert verdict==expected,(m.upper(B),expected,kwargs,rank_free,simple,logs)
        for t in logs:
            check_lazy.replay(B,t)
            stats[t['stop']]+=1
            if t.get('strict',0):
                stats['strict moves']+=t['strict']
                stats['gap checks']+=t['gap_checks']
        if verdict:
            assert [t.get('steps') for t in logs]==[t.get('steps') for t in ref]
    return logs


def main(full):
    direct()
    compare([],True)
    compare(m.from_upper([0,1,1,-1,1,-1]),True)
    compare(m.from_upper([2,2,-2,1,2,0]),False)
    for rev in [False,True]:compare(m.from_upper([0,0,1,1,-2,2]),True,reverse_ties=rev)
    for k in [3,5,14,10**12+1,2**256]:
        B=m.from_upper([2*k+2,-2*k,2])
        t=compare(B,True)[0]
        assert t['divisions']==[k] and t['gap_checks']==1
        assert p.decide(B,shadow=True)
    B=m.from_upper([2,-2,1,-1,-1,0,-1,-2,0,0,1,0,0,2,-2])
    t=compare(B,False)[0];assert t['stop']=='gap is not timelike' and not t['divisions']
    assert not p.decide(B,shadow=True)
    t=compare(m.from_upper([-2,-2,0,-1,2,-1]),False)[0]
    assert t['stop']=='three walls in one plane'
    for a,b,c in product(range(1,11),repeat=3):
        compare(m.from_upper([a,-c,b]),min(a,b,c)<2 or a*a+b*b+c*c-a*b*c>4)
    print('Fixtures and 1000 triples passed')
    n=0
    for B in check_lazy.corpus():
        for j,rev in product(range(len(B)) if full else [0],(False,True)):
            compare(B,True,anchor=j,reverse_ties=rev);n+=1
    print('Generated positive trials:',n)
    if full:
        for vals in product(range(-2,3),repeat=6): compare(m.from_upper(vals))
        print('All 15625 rank-4 inputs passed')
        rng=Random(2314)
        for n in range(5,9):
            for _ in range(80):
                B=m.from_upper([rng.choice([-2,-1,0,0,0,1,2]) for _ in range(n*(n-1)//2)])
                compare(B)
        print('320 higher-rank inputs passed')
    print('rank-dependent:',counts)
    print('rank-free:',uniform_counts)
    print('simplified:',simple_counts)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true')
    main(parser.parse_args().full)
