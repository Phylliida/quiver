"""Differential and direct tests. python3 -I -B check.py [--full]."""
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import argparse, sys
here=Path(__file__).resolve().parent
sys.path[:0]=[str(here),str(here.parent/'manuscript'/'v6.1')]
import uncapped as u, plane, check_lazy
m=u.ma


def expect(reason, call, *args):
    try:
        call(*args)
    except u.Stop as err:
        assert str(err)==reason,(reason,err)
    else:
        raise AssertionError(reason)


def local_tests():
    sign=lambda p: (p[0]>0)-(p[0]<0) if p else 0
    assert u.quotient([2**300+1],[1],sign)==2**300+1
    # Height ratio 7/4, contact 3: the flip yields 5, still larger than 7/2.
    expect('nonhalving flip',u.OnWall([[1,3],[0,1]],{'comparisons':0},False).run,[[4],[7]],sign,lambda p:p,3,True)
    expect('non-Dynkin insertion',u.insert,m.from_upper([2,0,0]),[0,1],2)
    expect('nonpositive shadow energy',u.shadow,[[1,2],[0,1]],[[1],[1]],sign,lambda p:p)
    expect('negative shadow trace',u.shadow,[[1,3,3],[0,1,4],[0,0,1]],[[1],[1],[1]],sign,lambda p:p)
    # (3,3,6) gives b=0 and P_13=3 conflicts with w=0.
    expect('shadow path inequality',u.shadow,[[1,3,6],[0,1,3],[0,0,1]],[[2],[0],[2]],sign,lambda p:p)
    # An already frozen pair must not be tested as if it had positive energy.
    f=u.OnWall(m.identity(3),{'comparisons':0},False)
    f.h=[[],[],[2]]; f.test=sign; f.priority=f.order; f.frozen={0,1}; f.log['shadow_tests']=0
    f.shadows(lambda p:p)
    assert f.log['shadow_tests']==1
    # A nontrivial energy failure in the actual Laurent driver.
    t=[]
    B=m.from_upper([2,-2,1,-1,-1,0,-1,-2,0,0,1,0,0,2,-2])
    assert not u.decide(B,t)
    assert t[0]['stop']=='nonpositive shadow energy' and t[0]['sweeps']==0
    print('Direct tests passed')


def check(B, expected=None, **kw):
    if expected is None: expected=u.old.dy.decide(B)
    stats=Counter()
    for mode in [None,True,False]:
        trace=[]
        fn=plane.decide if mode is None else u.decide
        answer=fn(B,trace,detail=True,bits=4,**kw,**({} if mode is None else {'box':mode}))
        assert answer==expected,(m.upper(B),mode,expected,trace)
        for t in trace:
            check_lazy.replay(B,t)
            if mode is False:stats[t['stop']]+=1
        if answer:
            history=[t.get('steps') for t in trace]
            if mode is None: ref=history
            else: assert ref==history
    return stats


def main(full):
    local_tests()
    check([],True)
    check(m.from_upper([0,1,1,-1,1,-1]),True)
    check(m.from_upper([2,2,-2,1,2,0]),False)
    for rev in [False,True]:check(m.from_upper([0,0,1,1,-2,2]),True,reverse_ties=rev)
    for k in [3,5,14,10**12+1,2**256]:check(m.from_upper([2*k+2,-2*k,2]),True)
    for a,b,c in product(range(1,11),repeat=3):
        check(m.from_upper([a,-c,b]),min(a,b,c)<2 or a*a+b*b+c*c-a*b*c>4)
    print('Fixtures and 1000 triples passed')
    n=0
    for B in check_lazy.corpus():
        for j,rev in product(range(len(B)) if full else [0],(False,True)):
            check(B,True,anchor=j,reverse_ties=rev);n+=1
    print('Generated positive trials:',n)
    if full:
        stats=Counter()
        for vals in product(range(-2,3),repeat=6): stats.update(check(m.from_upper(vals)))
        print('All 15625 rank-4 inputs passed. Component counts:',stats)
        rng=Random(2314);stats=Counter()
        for n in range(5,9):
            for _ in range(80):
                B=m.from_upper([rng.choice([-2,-1,0,0,0,1,2]) for _ in range(n*(n-1)//2)])
                stats.update(check(B))
        print('320 higher-rank inputs passed. Component counts:',stats)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true')
    main(parser.parse_args().full)
