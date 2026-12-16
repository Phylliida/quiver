"""Regression, exact replay, and differential checks. Run with assertions on."""
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lazy_descent as ld
m, dy = ld.ma, ld.dy
METHODS = ('adaptive','laurent')


def replay(B, log):
    """Verify an independent transcript, including the slot order at each move."""
    if 'steps' not in log: return
    vs = log['vertices']
    U = m.companion([[B[i][j] for j in vs] for i in vs],log['order'])
    n=len(U)
    # Columns stored as vectors in slot order for this check, not label order.
    slots=list(range(n)); cols=m.identity(n)
    strict = swaps = 0
    for op in log['steps']:
        ix = slots.index(op[1])
        if op[0]=='negate':
            cols[ix]=[-x for x in cols[ix]]
            continue
        iy = slots.index(op[2]); assert abs(ix-iy)==1
        V=m.mat_mul(m.mat_mul(cols,U),m.transpose(cols))
        c=V[min(ix,iy)][max(ix,iy)]
        if op[0]=='swap':
            assert c==0
            swaps+=1
        else:
            assert op[0]=='cross' and c>0
            p,q,r,s=op[3:]
            if q:
                k=-q
                assert k>0 and c==2 and (p,r,s)==(1+k,-k-2,1+k)
            else:
                assert p==1 and abs(s)==1 and r==-c*s
            a,b=cols[ix],cols[iy]
            cols[ix]=[p*x+q*y for x,y in zip(a,b)]
            cols[iy]=[r*x+s*y for x,y in zip(a,b)]
            strict+=1
        slots[ix],slots[iy]=slots[iy],slots[ix]
        cols[ix],cols[iy]=cols[iy],cols[ix]
    assert (strict,swaps)==(log['strict'],log['swaps'])
    V=m.mat_mul(m.mat_mul(cols,U),m.transpose(cols))
    assert all(V[i][j]==int(i==j) for i in range(n) for j in range(i+1))
    if log['stop']=='endpoint':
        assert log['P']==m.transpose(cols) and V==log['V']
        assert all(V[i][j]<=0 for i in range(n) for j in range(i+1,n))


def test(B,answer,method,bits=None):
    before=[row[:] for row in B]
    traces=[]
    got=ld.decide(B,traces,method=method,bits=bits,detail=True)
    assert got==answer,(method,m.upper(B),traces)
    assert B==before
    for trace in traces: replay(B,trace)
    return traces


def examples():
    for mode in METHODS:
        assert ld.decide([],method=mode)
        for A in ([[0,1],[1,0]], [[2]]):
            try: ld.decide(A,method=mode)
            except ValueError: pass
            else: raise AssertionError('invalid matrix accepted')
        for tup,answer in [([0,1,1,-1,1,-1],True),([2,-2,2],False),
                           ([1,2,-2,0,-2,2],False),([4,-3,10],True),
                           ([12,-10,2],True),([0,3,-1,1,0,3],True)]:
            test(m.from_upper(tup),answer,mode)
        B=m.from_upper([12,-10,2]); C=m.from_upper([2,-2,2]); O=[0]*3
        assert len(test([r+O for r in B]+[O+r for r in C],False,mode))==2
    log=test(m.from_upper([12,-10,2]),True,'laurent')[0]
    assert log['P']==[[-2,0,1],[4,-5,0],[5,-6,0]]
    assert log['steps'][-1][3:]==(5,-4,-6,5)
    log=test(m.from_upper([4,-41,11]),True,'adaptive',8)[0]
    assert [(s['kept'],s['new']) for s in log['stages']]==[(0,2),(2,1)]
    print('8-bit adaptive start:',log['stages'])
    B=m.from_upper([1,3,-3,5,1,16]); m.ExactOrder._spec_cache.clear()
    low=test(B,True,'laurent',1)[0];high=test(B,True,'laurent',160)[0]
    assert low['steps']==high['steps'] and low['P']==high['P']
    assert any(i for i,_,_ in low['refinements'])
    print('In-comparison refinements (committed,old,new):',low['refinements'])


def edge_cases():
    # Squarefree but reducible polynomial: a zero not detected by trimming.
    h=m.pmul([1,-3,1],[1,-4,1]);R=m.Rho(h,*m.largest_root_above_one(h))
    log={'strict':0,'refinements':[]}
    sign=ld.Signs(R,1,log)
    assert sign(([1,-4,1],[-1]))==-1 and sign(([1,-4,1],[]))==0
    assert ld.quotient(([5],[-1]),([1],[]),sign,30)==4
    assert ld.quotient(([5],[1]),([1],[]),sign,30)==5
    assert ld.quotient(([],[(1<<1024)+1]),([],[2]),sign,2000)==1<<1023
    for a,d in [(([3],[]),([1],[])), (([1],[]),([],[1]))]:
        try:ld.quotient(a,d,sign,20)
        except ld.Stop:pass
        else:raise AssertionError('expected singular division')
    # Force an uncertainty at the end of a division: every component of
    # the state, including the two slots, must remain unmodified.
    U=[[1,2],[0,1]];state=ld.Adaptive(U,{},True)
    state.reweight([20,23],False,200)
    try:state.sweep(0,1)
    except dy._MorePrecision:pass
    else:raise AssertionError('should have requested more precision')
    assert state.order==[0,1] and state.X==m.identity(2) and state.G==m.sym(U)
    assert state.h==[20,23] and state.log['steps']==[]
    state.reweight([2000,2300],False,1)
    try:state.sweep(0,1)
    except ld.ToLimit:pass
    else:raise AssertionError('guard did not trip')
    assert state.order==[0,1] and state.X==m.identity(2)
    state.reweight([2000,2300],True,1)
    state.reduce();assert state.finish()
    print('Exact zeros, near-wall and large quotients, interrupted updates and guard passed.')


def triples():
    # Independent BBH criterion for three directed edges.
    cnt=Counter()
    for a,b,c in product(range(1,11),repeat=3):
        B=m.from_upper([a,-c,b]); yes=min(a,b,c)<2 or a*a+b*b+c*c-a*b*c>4
        for mode in METHODS:test(B,yes,mode,4)
        cnt[yes]+=1
    print('Cyclic triples (both modes):',dict(cnt))


def corpus():
    r=Random(113)
    for n in [3,4,5]:
        for _ in range(120):
            B=m.from_upper([r.randint(1,4) for _ in range(n*(n-1)//2)])
            for _ in range(20):
                B=m.mutate(B,r.randrange(n))
                if max(abs(x).bit_length() for x in m.upper(B))>=24: break
            if not m.is_acyclic(B): yield B


class Count(dy._Frame):
    """Unchanged old solver, with a counter for successfully committed moves."""
    strict=0
    def cross(self,i,j):
        halved=super().cross(i,j)
        self.strict+=1
        return halved


def original(B):
    order=dy._select(B)
    assert order
    bits=64;stages=[]
    while bits<=1024:
        state=None
        try:
            state=Count(order.U,dy._heights(order,bits),1)
            state.reduce()
            return stages+[state.strict]
        except dy._MorePrecision:
            stages.append(0 if not state else state.strict)
            bits*=2
    raise AssertionError('test corpus exceeded 1024 bits')


def generated():
    data=Counter()
    for B in corpus():
        a=test(B,True,'adaptive')[0]
        m.ExactOrder._spec_cache.clear()
        lex=test(B,True,'laurent')[0]
        if a['stop']=='game':
            assert lex['stop']=='game'
            data['game']+=1
            continue
        old=original(B)
        assert lex['stop']=='endpoint' and a['stop']=='endpoint'
        data['count']+=1
        data['old_total']+=sum(old);data['new_total']+=a['strict']
        if sum(old[:-1]):
            data['old_repeating']+=1
            data['old_on_subset']+=sum(old);data['new_on_subset']+=a['strict']
        data['resumed_after_work']+=int(a['stages'][-1]['kept']>0)
    print('Generated positive inputs (64-bit adaptive start):',dict(data))


def compare():
    counts=Counter()
    for tup in product(range(-2,3),repeat=6):
        B=m.from_upper(tup); yes=dy.decide(B)
        for mode in METHODS:test(B,yes,mode,5)
        counts[yes]+=1
    print('Differential, all rank 4, max multiplicity 2:',dict(counts))
    counts=Counter();r=Random(2314)
    for n in range(5,9):
        for _ in range(80):
            B=m.from_upper([r.choice([-2,-1,0,0,0,1,2]) for _ in range(n*(n-1)//2)])
            yes=dy.decide(B)
            for mode in METHODS:test(B,yes,mode,5)
            counts[yes]+=1
    print('Differential, random ranks 5..8:',dict(counts))


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--full',action='store_true');args=p.parse_args()
    examples();edge_cases();triples();generated()
    if args.full:compare()
