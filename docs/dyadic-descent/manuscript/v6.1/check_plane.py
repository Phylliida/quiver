"""Finite checks of the one-height algorithm. Standard library, enable assertions."""
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import argparse, sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import plane
import check_lazy
m=plane.ma


def test(B,answer,stats=None,**kwargs):
    before=[row[:] for row in B]
    traces=[]
    result=plane.decide(B,traces,detail=True,bits=4,**kwargs)
    assert result==answer and before==B,(m.upper(B),result,answer,traces,kwargs)
    for t in traces:
        check_lazy.replay(B,t)
        if 'zeros' not in t: continue
        z=t['zeros']+t['initial_zeros']
        assert len(z)==len(set(z))
        if stats is not None and result:
            stats.update(runs=1, on_wall=bool(z), new_zero=bool(t['zeros']),
                         stationary=t['stationary'], ties=t['unit_ties'],
                         divisions=len(t['divisions']))
    return traces


def elementary():
    assert plane.decide([])
    t=test(m.from_upper([12,-10,2]),True)[0]
    assert t['initial_zeros']==[0] and t['zeros']==[2] and t['divisions']==[5]
    assert t['P']==[[0,-2,1],[5,-6,0],[6,-7,0]]
    assert t['V']==[[1,-2,0],[0,1,-2],[0,0,1]]
    assert test(m.from_upper([0,1,1,-1,1,-1]),True)[0]['pivot']==2
    test(m.from_upper([2,2,-2,1,2,0]),False)
    B=m.from_upper([0,0,1,1,-2,2])
    lhs,rhs=[test(B,True,reverse_ties=tie)[0] for tie in (False,True)]
    assert lhs['unit_ties']==rhs['unit_ties']==1 and lhs['V']!=rhs['V']
    assert lhs['zeros']==[3] and rhs['zeros']==[1]
    def sign(t):return (t[0]>0)-(t[0]<0)
    assert plane.quotient([20],[4],sign,3)==5
    try:
        plane.quotient([32],[1],sign,4)
    except plane.Stop as err:
        assert str(err)=='division range'
    else:
        raise AssertionError('missing division cap')
    for k in (3,5,14,10**12+1,2**256):
        test(m.from_upper([2*k+2,-2*k,2]),True)
    print('Examples, both unit ties, quotient cap, empty input and large weights passed.')


def triples():
    counts=Counter()
    for a,b,c in product(range(1,11),repeat=3):
        ok=min(a,b,c)<2 or a*a+b*b+c*c-a*b*c>4
        test(m.from_upper([a,-c,b]),ok)
        counts[ok]+=1
    print('Independent rank-three criterion:',dict(counts))


def generated():
    stats=Counter(); count=attempts=0
    for B in check_lazy.corpus():
        count+=1
        for j,reverse in product(range(len(B)),(False,True)):
            test(B,True,stats,anchor=j,reverse_ties=reverse)
            attempts+=1
    print('Generated positives, all anchors and both tie orders:',count,attempts,dict(stats))


def differential():
    counts=Counter();stats=Counter()
    for entries in product(range(-2,3),repeat=6):
        B=m.from_upper(entries)
        answer=plane.old.dy.decide(B)
        test(B,answer,stats);counts[answer]+=1
    print('Rank 4 vs supplied solver:',dict(counts),dict(stats))
    counts=Counter();stats=Counter();rng=Random(2314)
    for n in range(5,9):
        for _ in range(80):
            B=m.from_upper([rng.choice([-2,-1,0,0,0,1,2]) for _ in range(n*(n-1)//2)])
            answer=plane.old.dy.decide(B)
            test(B,answer,stats);counts[answer]+=1
    print('Random ranks 5 through 8 vs supplied solver:',dict(counts),dict(stats))


if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true');options=parser.parse_args()
    elementary();triples();generated()
    if options.full:differential()
