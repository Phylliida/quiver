"""Exact examples for two-rays.tex. Run python3 -I -B check_two_rays.py."""
from itertools import product
from fractions import Fraction


class Q:
    # u+v*r with r^2=m*r-1 (m fixed for each example)
    def __init__(self,u,v=0): self.u,self.v=u,v
    def __eq__(self,w):
        t = self-w
        return t.u==0 and t.v==0
    def __add__(self,w):
        if not isinstance(w,Q): w=Q(w)
        return Q(self.u+w.u,self.v+w.v)
    __radd__ = __add__
    def __neg__(self): return Q(-self.u,-self.v)
    def __sub__(self,w): return self+(-w)
    def __rsub__(self,w): return w+(-self)
    def __mul__(self,w):
        if not isinstance(w,Q): w=Q(w)
        return Q(self.u*w.u-self.v*w.v,self.u*w.v+self.v*w.u+self.m*self.v*w.v)
    __rmul__ = __mul__


def tr(V): return list(map(list,zip(*V)))
def prod(A,B): return [[sum(x*y for x,y in zip(a,b)) for b in tr(B)] for a in A]
def scale(x,A): return [[x*y for y in a] for a in A]
def add(A,B,t=1): return [[x+t*y for x,y in zip(a,b)] for a,b in zip(A,B)]
def skew(A): return add(A,tr(A),-1)
def sub(A,i,j): return [a[:j]+a[j+1:] for a in A[:i]+A[i+1:]]
def det(A):
    if not A:return 1
    return sum((-1)**j*x*det(sub(A,0,j)) for j,x in enumerate(A[0]))
def adj(A):
    return [[(-1)**(i+j)*det(sub(A,j,i)) for j in range(len(A))] for i in range(len(A))]
def K(V,r):
    M=add(V,tr(V),r)
    assert det(M)==0
    return scale(-1,prod(prod(tr(V),adj(M)),V))


def triangle():
    Q.m=6
    r=Q(0,1)
    U=[[1,-12,10],[0,1,-2],[0,0,1]]
    P=[[-2,0,1],[4,-5,0],[5,-6,0]]
    E=prod(prod(tr(P),U),P)
    B=skew(tr(E))
    J=K(U,r); H=K(E,r)
    assert J[0][0]==-4*r
    X,Y=prod([tr(J)[0],[-x for x in J[0]]],P)
    assert X==[14*r-2,-4*r,-4*r] and Y==[-2*r-2,4*r,4*r]
    C=prod(tr([X]),[Y]); assert C==scale(4*r,H)
    d=[row[1]-row[0] for row in skew(C)]
    assert d==[4*r*(12*r-4)]*3
    assert scale(1+r,skew(H))==scale(r*(r+1)*(2*r-6),B)
    print('Triangle: mixed products, boundary rays, height and projection passed')


def rank_four():
    # Arrow block [[k,1],[1,k]]: Perron plane is constant on each part.
    # The antisymmetric block sees k-1; this part is not generally radical.
    for k in range(2,31):
        Q.m=(k+1)**2-2
        r=Q(0,1)
        V=[[1,0,-k,-1],[0,1,-1,-k],[0,0,1,0],[0,0,0,1]]
        twiceP=[[int(i//2==j//2) for j in range(4)] for i in range(4)]
        d=(2*r-Q.m)*4*k*r
        B=skew(tr(V)); H=K(V,r)
        assert prod(B,twiceP)!=scale(2,B)
        assert scale(2*(1+r),skew(H))==scale(r*d,prod(B,twiceP))
    print('29 rank-four examples: projected arrow form passed')


def planes():
    S=[(x,y) for x,y in product([-3,-2,-1,1,2,3],repeat=2) if (x+y,y)>(0,0)]
    n=0
    for seq in product(S,repeat=3):
        x,y=tr(seq)
        if min(x)>=0 or min(y)>=0:continue
        i=max((k for k in range(3) if y[k]>0),key=lambda k:Fraction(-x[k],y[k]))
        j=min((k for k in range(3) if y[k]<0),key=lambda k:Fraction(-x[k],y[k]))
        omega=skew(prod(tr([x]),[y]))
        assert all(row[i]>=0>=row[j] and row[i]>row[j] for row in omega)
        assert abs(x[i])<=y[i] and abs(y[j])<x[j]
        n+=1
    print(n,'small planar triples passed')


if __name__=='__main__':
    if not __debug__:raise ValueError('enable assertions')
    triangle();rank_four();planes()
