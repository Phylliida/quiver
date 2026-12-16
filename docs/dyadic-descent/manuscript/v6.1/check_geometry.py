"""Small, exact checks of draft 6.1. No calls to the solver or its backend.

Represent u+v*r by a pair of integers, with r^2=m*r-1, m>2. Matrices
are tiny here, so even the adjugates use the permutation definition.
"""
from itertools import permutations


class Q:
    def __init__(self, a, b=0):
        self.a, self.b = a,b

    def __add__(self, t):
        if isinstance(t,int): t=Q(t)
        return Q(self.a+t.a, self.b+t.b)

    __radd__=__add__

    def __neg__(self): return Q(-self.a,-self.b)
    def __sub__(self,t): return self+(-t)
    def __rsub__(self,t): return -self+t

    def __mul__(self,t):
        if isinstance(t,int): t=Q(t)
        return Q(self.a*t.a-self.b*t.b, self.a*t.b+self.b*t.a+self.m*self.b*t.b)

    __rmul__=__mul__

    def __eq__(self,t):
        diff=self-t
        return diff.a==0 and diff.b==0

    def __repr__(self): return f'({self.a},{self.b})'


def mat(n, fn): return [[fn(i,j) for j in range(n)] for i in range(n)]
def eye(n): return mat(n,lambda i,j: int(i==j))
def T(M): return [list(r) for r in zip(*M)]
def dot(x,y): return sum(a*b for a,b in zip(x,y,strict=True))
def action(M,x): return [dot(row,x) for row in M]
def times(M,N): return [[dot(row,col) for col in T(N)] for row in M]
def pull(M,X): return times(T(X),times(M,X))
def scale(k,M): return [[k*x for x in row] for row in M]
def add(M,N,t=1): return mat(len(M),lambda i,j:M[i][j]+t*N[i][j])
def plus(M): return add(M,T(M))
def skew(M): return add(M,T(M),-1)
def arrow(M): return skew(T(M))


def det(M):
    total=0
    for p in permutations(range(len(M))):
        inv=sum(a>b for i,a in enumerate(p) for b in p[i+1:])
        x=(-1)**inv
        for i,j in enumerate(p): x=x*M[i][j]
        total += x
    return total


def adj(M):
    def entry(i,j):
        minor=[row[:i]+row[i+1:] for row in M[:j]+M[j+1:]]
        return (-1)**(i+j)*det(minor)
    return mat(len(M),entry)


def check_plane(V,m,deriv):
    Q.m=m
    r=Q(0,1); ri=m-r; I=eye(len(V))
    c=scale(-1,times(adj(V),T(V)))
    assert det(V)==1 and pull(V,c)==V
    # Scaled spectral projectors R_+=f'(rho)P_+ and R_-=f'(1/rho)P_-.
    d,e=deriv(r),deriv(ri)
    D,E=adj(add(scale(r,I),c,-1)),adj(add(scale(ri,I),c,-1))
    assert d!=0 and e!=0 and times(c,D)==scale(r,D) and times(c,E)==scale(ri,E)
    assert times(D,D)==scale(d,D) and times(E,E)==scale(e,E)
    P=add(scale(e,D),scale(d,E))
    assert times(P,P)==scale(d*e,P)
    K=scale(-1,times(T(D),V))
    assert K==scale(-1,pull(adj(add(V,T(V),r)),V))
    assert pull(plus(V),P)==scale(-(1-ri)*d*e*e,plus(K))
    assert pull(arrow(V),P)==scale((1+ri)*d*e*e,skew(K))
    return r,K,P,d*e


def triangle_family():
    """Independent integer and quadratic checks of the worked family in 6.1."""
    E=[[1,-2,0],[0,1,-2],[0,0,1]]
    minus_phi=times(adj(E),T(E))
    Q.m=6
    r=Q(0,1)
    for m in [*range(1,202),10**100]:
        U=[[1,-2*m-2,2*m],[0,1,-2],[0,0,1]]
        G=plus(U); B=arrow(U)
        h=[0,-m-1,m]
        assert action(B,[1,0,0])==[2*x for x in h]
        w,v=[-2*m-2,-1,0],[-2*m,0,1]
        assert dot(w,action(G,v))==2 and dot(h,w)==m+1 and dot(h,v)==m
        delta=[y-x for x,y in zip(v,w)]
        vp=[x-m*y for x,y in zip(v,delta)]
        wp=[y-x for x,y in zip(vp,delta)]
        W=T([vp,wp,[1,0,0]])
        assert W==[[0,-2,1],[m,-m-1,0],[m+1,-m-2,0]]
        assert det(W)==1 and pull(U,W)==E and times([h],W)==[[0,1,0]]
        shifted=times(minus_phi,adj(W))
        assert shifted==[[4,m+4,-m-3],[2,m+3,-m-2],[1,0,0]]
        assert pull(E,shifted)==U
        for t in [0,1,2,3]:
            assert det(add(U,T(U),t))==(t+1)*(t*t-6*t+1)
        K=scale(-1,pull(adj(add(U,T(U),r)),U))
        A,F=T(K)[0],[-x for x in K[0]]
        assert A==[-4*r,2*(m+1)-(2*m+6)*r,(2*m+4)*r-2*m]
        assert [a+b for a,b in zip(A,F)]==[(12*r-4)*x for x in h]
        assert times([A,F],W)==[[4*r,6*r-2,-4*r],[-4*r,6*r-2,4*r]]
    print('Ordered triangle family: 202 exact examples through m=10^100 passed.')


def triangle():
    U=[[1,-12,10],[0,1,-2],[0,0,1]]
    def M(t):return [[1+t,-12,-10*t],[-12*t,1+t,2*t],[-10,2,1+t]]
    for t in range(4):
        f=(t+1)*(t*t-6*t+1)
        assert det(M(t))==f==det(add(U,T(U),t))
        assert T(adj(M(t)))[0]==[(1-t)**2,12*t*t-8*t,10-14*t]
    assert M(-1)==skew(U)
    J=[[1,0,0],[0,1,0],[0,0,-1]]
    assert add(pull(M(1),J),arrow(U),-1)==scale(2,U)
    deriv=lambda t:(t+1)*(2*t-6)
    r,K,P,s=check_plane(U,6,deriv)
    assert pull(arrow(U),P)==scale(s*s,arrow(U))
    A=T(K)[0]; F=[-x for x in K[0]]
    assert A==[-4*r,12-16*r,14*r-10]
    assert F==[4*r,12-56*r,46*r-10]
    h=[a+b for a,b in zip(A,F)]; m=12*r-4
    assert h==[0,-6*m,5*m]
    v,w=[-10,0,1],[-12,-1,0]
    delta=[b-a for a,b in zip(v,w)]
    assert dot(v,action(plus(U),w))==2
    assert dot(h,v)==5*dot(h,delta)==5*m
    assert dot(F,v)==6*r-10 and dot(F,w)==8*r-12
    assert 5*dot(F,delta)-dot(F,v)==4*r
    def jump(k):
        x=[a-k*b for a,b in zip(v,delta)]; y=[b-a for a,b in zip(x,delta)]
        return T([x,y,[1,0,0]])
    W,Wp=jump(5),jump(4)
    assert W==[[0,-2,1],[5,-6,0],[6,-7,0]]
    assert Wp==[[-2,0,1],[4,-5,0],[5,-6,0]]
    assert times(W,[[2,-1,0],[1,0,0],[0,0,1]])==Wp
    assert abs(det(W))==abs(det(Wp))==1
    assert pull(U,W)==[[1,-2,0],[0,1,-2],[0,0,1]]
    E=pull(U,Wp); assert E==[[1,-2,-2],[0,1,0],[0,0,1]]
    X,Y=times([A,F],Wp)
    assert X==[14*r-2,-4*r,-4*r] and Y==[-2*r-2,4*r,4*r]
    assert X[0]+r*Y[0]==0 and X[1]+Y[1]==0
    C=times(T([X]),[Y]); assert C==scale(4*r,check_plane(E,6,deriv)[1])
    assert action(skew(C),[-1,1,0])==[4*r*m]*3
    print('Triangle: pencil, projection, both divisions, two rays and both endpoints passed.')


def forbidden():
    U=[[1,-2,-2,2],[0,1,-1,-2],[0,0,1,0],[0,0,0,1]]
    for t in range(5):
        assert det(add(U,T(U),t))==(t-1)**2*(t*t-7*t+1)
    r,K,P,_=check_plane(U,7,lambda t:(t-1)*(t-1)*(2*t-7))
    assert K[0][0]==-(1+r)*(r*r-3*r+1)==4-32*r
    row=[16*r-2,23*r-4,1-11*r,2-10*r]
    c=scale(-1,times(adj(U),T(U)))
    assert times([row],c)==scale(r,[row])
    G=plus(U)
    assert det([a[:3] for a in G[:3]])<0
    def refl(x,y):
        k=dot(x,action(G,y))
        return [b-k*a for a,b in zip(x,y)]
    e,b,_,d=eye(4)
    v,w=refl(e,d),refl(e,[-a for a in b])
    z=[-a for a in refl(v,refl(w,v))]
    assert z==[2,-2,0,-3] and action(G,z)==action(G,e)
    assert action(P,z)==action(P,e) and dot(z,action(G,e))==2
    print('Rank four: expanding row, projection, radical and forbidden contact passed.')


def bipartite():
    # Known two-plane: vectors constant on each part. A timelike test vector
    # here need not be a root. The antisymmetric modes lie in the complement.
    for k in range(2,31):
        V=[[1,0,-k,-1],[0,1,-1,-k],[0,0,1,0],[0,0,0,1]]
        m=(k+1)**2-2
        r,K,P,s=check_plane(V,m,lambda t:4*k*t*(2*t-m))
        P2=mat(4,lambda i,j:int(i//2==j//2))
        assert scale(2,P)==scale(s,P2)
        assert times(arrow(V),P2)!=scale(2,arrow(V))
        # (1,0,1,0) projects to half of (1,1,1,1), which is timelike.
        u=[1,0,1,0]
        assert dot(u,action(pull(plus(V),P2),u))==4*(1-k)
    print('29 bipartite examples: plane projector and the two pairing identities passed.')


def semidefinite():
    S=[[2,0,-1,-1],[0,2,-1,1],[-1,-1,2,-1],[-1,1,-1,2]]
    assert [det([a[:k] for a in S[:k]]) for k in range(1,5)]==[2,4,4,0]
    B=[[0,0,1,1],[0,0,-1,1],[-1,1,0,-1],[-1,-1,1,0]]
    def mut2(B):
        def entry(i,j):
            if 1 in (i,j): return -B[i][j]
            a,b=B[i][1],B[1][j]
            return B[i][j]+max(a,0)*max(b,0)-min(a,0)*min(b,0)
        return mat(4,entry)
    C=mut2(B)
    assert C[3][:3]==[-1,1,0] and mut2(C)==B and B[3][:3]==[-1,-1,1]
    assert [B[2][i] for i in (0,1,3)]==[-1,1,-1]
    assert [C[2][i] for i in (0,1,3)]==[-1,-1,0]
    order=[0,3,1,2]
    assert all(C[u][v]>=0 for i,u in enumerate(order) for v in order[i+1:])
    print('Semidefinite change of pivot passed.')


if __name__=='__main__':
    if not __debug__: raise RuntimeError('enable assertions')
    triangle_family(); triangle(); forbidden(); bipartite(); semidefinite()
