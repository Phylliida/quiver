"""Small exact checks of the v4 inequalities. Not a certification of an implementation."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import comb
from random import Random

out=Counter()

def weight_tests():
    # Normalized input heights on a lattice of mesh 1/8. Include threshold ties.
    for N in [1,73]:
        R=12
        def w(t):return N*R*t if t>=1 else 1
        for a in range(0,8*R+1):
            for b in range(max(8,a),8*R+1):
                x,y=F(a,8),F(b,8)
                for c in range(1,R+1):
                    t=y-c*x; z=abs(t)
                    if t<0 and 2*z>y: continue
                    inc=F(w(y)+c*w(x),w(z));G=F(w(y),w(z))
                    assert inc <= (1+F(1,N))*G**4
                    out['small pivot' if x<1 else 'flip' if t<0 else 'subtract']+=1
                d=y-x
                if d>=1 and d<x:
                    m=x//d; u=x-m*d; v=d-u
                    G=F(w(x)*w(y),w(u)*w(v))
                    assert max(F((m+1)*w(x)+m*w(y),w(u)), F((m+2)*w(x)+(m+1)*w(y),w(v)))<=G**4
                    out['division, exact' if not u else 'division, remainder']+=1

def probes():
    def levels(x):return x.bit_length()
    for d in [1,3,11,80,257,2**108+1]:
        for j in [0,1,2,4,10,36,71,164,513]:
            for k in sorted(set([max(1,2**j-1),2**j,2**j+1])):
                for t in sorted(set([0,1%d,d-1])):
                    x=d*k+t;y=x+d
                    if x<=d:continue
                    lo=0;hi=1;cost=1
                    while hi*d<=x:lo,hi=hi,2*hi;cost+=1
                    while hi>lo+1:
                        z=(hi+lo)//2;cost+=1
                        if z*d<=x:lo=z
                        else:hi=z
                    assert lo==k and cost<=2*k.bit_length()+1
                    assert levels(d-t)+k.bit_length()<=levels(y)+1
                    out['division probe runs']+=1

def sign(x):return (x>0)-(x<0)
def exact(co):
    # r=3+2 sqrt(2). Compute sign of A+B sqrt(2) over integers only.
    a=b=0
    for c in reversed(co):a,b=3*a+4*b+c,2*a+3*b
    if a*b>=0:return sign(a+b)
    return sign(a)*sign(a*a-2*b*b)
def horner(c,t):
    y=0
    for z in c[::-1]:y=y*t+z
    return y
def sample(power):
    lo=5;den=1
    for _ in range(power):
        x=2*lo+1;den*=2
        lo=x if x*x-6*x*den+den*den<0 else x-1
    return F(2*lo+1,2*den)

def queries():
    rng=Random(501726);g=[1,-6,1]
    assert horner(g,sample(5))==F(-7,4096)
    for i in range(9,19):
        t=sample(i);assert 0<abs(horner(g,t))<F(1,82) and 6*t-35 < -F(1,82)
    # Test the uniform bound with reducible cubic characteristic polynomial
    # (t+1)g, a root field of degree two, shifts and exact cancellations.
    for d in (6,12,24):
        Q=2**33;V=2+(d+1)*Q*7**d;cut=F(1,2*V**2)
        t=sample((4*V**3).bit_length());cache=[t**k for k in range(d+1)]
        for repeat in range(128):
            c=[rng.randrange(-3000,3001)for _ in range(d-1)]
            u=[0]*(d+1)
            for i,b in enumerate(c):
                for j,a in enumerate(g):u[i+j]+=a*b
            if repeat%2:u[rng.randrange(d+1)]+=rng.choice([-1,1])
            assert sum(map(abs,u))<=Q
            y=sum(x*z for x,z in zip(u,cache))
            assert y==horner(u,t)
            sg=0 if abs(y)<cut else sign(y)
            assert sg==exact(u)
            out['decodes zero' if sg==0 else 'decodes nonzero']+=1
        # Actual cached integer transformations on 2 components; residuals
        # remain exact dyadics and never get replaced with decoded signs.
        v=[g+[0]*(d-2),[1]+[0]*d];u=[horner(cv,t) for cv in v]
        for m in [1,3,9,29,0,7,2,1]:
            # close pair with m, now considered only as a column combination
            a,b=v;aa,bb=u
            v=[[x-m*(y-x) for x,y in zip(a,b)],[(m+1)*(y-x)-x for x,y in zip(a,b)]]
            u=[aa-m*(bb-aa),(m+1)*(bb-aa)-aa]
            assert u==[horner(cv,t) for cv in v]
            assert max(sum(map(abs,cv)) for cv in v)<=Q
            assert [0 if abs(x)<cut else sign(x) for x in u]==[exact(cv) for cv in v]
            out['cache updates']+=1
if __name__=='__main__':
    weight_tests();probes();queries();print(dict(sorted(out.items())))
