"""Finite checks of THRESHOLD-LATTICE.md §1. Run with python3 -I -B check_threshold.py.

Heights and the threshold are in common units; only their ratios matter.
Verify preservation of the auxiliary list on each possible strict block,
not validity of the input as a real-root basis or the global rate proof.
"""
from itertools import product
from collections import Counter
if not __debug__: raise RuntimeError('enable assertions')
stats=Counter()
def probe(a,b,c):
    if not 0<=a<=b or not b or (a==b and c!=1):return
    div=c==2 and b<2*a
    if div:
        k=a//(b-a)
        p,q,r,s=k+1,-k,-k-2,k+1
        typ='division'
    else:
        if b<c*a and 2*(c*a-b)>b:return
        s=-1 if b<c*a else 1
        p,q,r=1,0,-s*c
        typ='flip' if s<0 else 'subtract'
    u,v=p*a+q*b,r*a+s*b
    assert 0<=u<=a and 0<=v<=b and abs(p*s-q*r)==1
    # After crossing/swap, the two possible slot orders both give the following forbidden entry.
    assert p*r+q*s+c*p*s==0
    for t in range(1,22):
        x,y=max(a,t),max(b,t)
        X,Y=max(u,t),max(v,t)
        if max(u,v)<t:
            C=(1,0,0,1); case='store-old-pair'
        elif a<t:
            assert u==a and q==0 and abs(s)==1 and not div
            C=(1,0,0,s);case='small-pivot'
        else:
            case='apply';C=p,q,r,s
        P,Q,R,S=C
        assert abs(P*S-Q*R)==1
        # actual block relative to new auxiliary basis has a unimodular restriction to small labels and identity on quotient
        f=P*S-Q*R
        co=(f*(p*S-q*R),f*(q*P-p*Q),f*(r*S-s*R),f*(s*P-r*Q))
        if u>=t:assert co[0]==1 and co[2]==0
        if v>=t:assert co[3]==1 and co[1]==0
        added = int(u<t)+int(v<t)>int(a<t)+int(b<t)
        # Multiply through by 2 to check the extra factor 5/2 exactly.
        for num,den in ((abs(P)*x+abs(Q)*y,X),(abs(R)*x+abs(S)*y,Y)):
            assert 2*num*(X*Y)**4<=(5 if added else 2)*den*(x*y)**4
        stats[typ,case]+=1
for args in product(range(32),range(1,32),range(1,17)): probe(*args)
for d in [1,2,13,27]:
    for v in [0,d//2,d-1]:
        a=d*(2**4096+111)+v;probe(a,a+d,2)
print(sum(stats.values()),stats)
