"""Exact sanity checks for the one-chamber route. Run with python3 -I -B check-orbit.py.
Uses tiny determinant routines and quadratic ring operations from the v6.1 example checker.
No tests of correctness are inferred from these examples.
"""
from itertools import combinations_with_replacement
from math import isqrt
from pathlib import Path
from collections import Counter
import runpy
m=runpy.run_path(str(Path(__file__).resolve().parent.parent/'manuscript/v6.1/check_geometry.py'))
Q,mat,eye,T,dot,action,times,pull,scale,add,adj,det=[m[x] for x in 'Q mat eye T dot action times pull scale add adj det'.split()]

def sign(x):
    # 2x = a + b sqrt(s²−4); compare integer squares, preserving the signs.
    x=Q(0)+x
    a,b=2*x.a+Q.m*x.b,x.b
    if a<0:return -sign(-x)
    if b>=0:return int(a+b>0)
    d=a*a-b*b*(Q.m*Q.m-4)
    return (d>0)-(d<0)

def powq(x,n):
    assert n>=0
    y=Q(1)
    for _ in range(n):y=y*x
    return y

def km(V,r):return scale(-1,times(T(V),times(adj(add(V,T(V),r)),V)))

def check(w):
    n=len(w)+1;s=isqrt(dot(w,w));I=eye(n)
    assert s*s==dot(w,w) and s>2
    Q.m=s;t=Q(0,1);r=t*t;ri=(s-t)*(s-t);p=1+r
    E=mat(n,lambda i,j: int(i==j)-(w[j-1] if i==0 and j else 0))
    G=add(E,T(E));Phi=scale(-1,times(adj(E),T(E)))
    eta=[p]+[r*j for j in w];xi=[p,*w]
    assert action(Phi,xi)==[r*x for x in xi] and action(Phi,eta)==[ri*x for x in eta]
    # The adjugate factor in this natural (unscaled) normalization is p^(n−3).
    # Multiply both sides by p to avoid any field division for n=2.
    a,b=action(T(E),eta),action(T(E),xi);K=km(E,r)
    assert scale(p,K)==mat(n,lambda i,j:-powq(p,n-2)*a[i]*b[j])
    assert times(T(Phi),K)==scale(r,K) and times(K,Phi)==scale(ri,K)
    assert K==scale(-1,times(T(adj(add(scale(r,I),Phi,-1))),E))
    # Congruences below need not even be triangular, and include negative determinant.
    for k in range(n):
        L=mat(n,lambda i,j:(-1 if i==j==k else int(i==j))+ (k+2)*int(i==k and j==(k+1)%n))
        U=pull(E,L);assert det(U)==1 and km(U,r)==pull(K,L)
        ct['basis changes']+=1
    # Wall levels are t^(-4) for the centre, t^(-2) for the leaves (mod t^4).
    # The original chamber is (1/r,1); the other equal gap needs all leaf sinks reversed.
    u=s-t;g=[a[i]-u*b[i] for i in range(n)]
    other=powq(s-t,3);shift=[a[i]-other*b[i] for i in range(n)]
    assert all(sign(x)==-1 for x in shift[1:])
    gs=[shift[0]+dot(w,shift[1:]), *[-v for v in shift[1:]]]
    assert all(sign(x)==1 for x in g+gs)
    floor_num=(r-1)*(r-1)
    hden=powq(2,n-1)*n*n*p*p*powq(r,2*n+1)
    for param,vals in ((u,g),(other,gs)):
        for z in vals:assert sign(z*z*powq(p,n-2)*hden-param*p*floor_num)>=0
    prod_den=powq(2,n-1)*n*n*powq(r,2*n)*powq(p,4)
    assert sign(powq(p,4*n+4)-prod_den)>=0
    def ref(v,i):
        x=list(v);x[i]-=dot(G[i],x);return tuple(x)
    roots=set(map(tuple,I))
    for _ in range(4):roots.update({ref(v,i) for v in roots for i in range(n)})
    diffs=set()
    for v in roots:
        y=action(G,v)
        for z in roots:
            if z!=v and dot(z,y)==2:diffs.add(tuple(x-j for x,j in zip(z,v)))
    ct['real roots']+=len(roots);ct['division differences']+=len(diffs)
    for v in roots|diffs:
        mass=dot(v,action(K,v));sg=sign(mass)
        assert sg!=0 and (v not in diffs or sg>0)
        assert sign(mass*sg*prod_den-floor_num)>=0
        assert sign(mass+powq(p,n-1))>=0
        # Choose the balancing integer without a logarithm.
        x,y=dot(a,v),dot(b,v)*u;x=sign(x)*x;y=sign(y)*y
        j=0
        while sign(x-r*y)>0:x=x*ri;y=y*r;j-=1
        while sign(y-r*x)>0:x=x*r;y=y*ri;j+=1
        assert sign(x-r*y)<=0 and sign(y-r*x)<=0
        assert sign(p*p*x*y-r*(x+y)*(x+y))>=0
        ct['nontrivial k']+=int(j!=0)
        ct['balanced translates']+=1
    ct['stars']+=1

ct=Counter()
for length in range(1,5):
    for w in combinations_with_replacement(range(1,7),length):
        S=dot(w,w)
        if S>4 and isqrt(S)**2==S:check(w)
assert ct['nontrivial k'] and ct['division differences']
print(ct)
