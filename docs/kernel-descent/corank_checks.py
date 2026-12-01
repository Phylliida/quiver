# Checks for improved-gadget-3.txt lines 3148-4300 and collatz quiver.txt lines 2696-3041.
import random, itertools, sys
sys.path.insert(0, 'docs/kernel-descent')
from flat_coverage import mut
def bud(B,v,k): return sum(max(B[k][j],0)*v[j] for j in range(len(B)))
def cyc(n,w=2):
    B=[[0]*n for _ in range(n)]
    for i in range(n): B[i][(i+1)%n]=w; B[(i+1)%n][i]=-w
    return B
# (1) flat orbit sizes of the weight-2 directed n-cycle vs Lucas numbers F_{n-1}+F_{n+1}
def flat_orbit(B,v):
    seen={tuple(map(tuple,B))}; todo=[B]
    while todo:
        X=todo.pop()
        for k in range(len(X)):
            if bud(X,v,k)==2*v[k]:
                Y=mut(X,k); t=tuple(map(tuple,Y))
                if t not in seen: seen.add(t); todo.append(Y)
    return len(seen)
F=[0,1]
for _ in range(20): F.append(F[-1]+F[-2])
print("(1) flat orbit sizes n=4..9:", [flat_orbit(cyc(n),[1]*n) for n in range(4,10)], " Lucas:", [F[n-1]+F[n+1] for n in range(4,10)])
# (2) four-cycle T = 1324: pair sums (x,y) -> (3x+2y, -2x-y); zero-charge invariant H_M
P=cyc(4)
def apply(word,P,qs):
    n=len(P); m=len(qs); B=[P[i][:]+[-q[i] for q in qs] for i in range(n)]
    for a,q in enumerate(qs): B.append(q[:]+[0]*m)
    for k in word: B=mut(B,k)
    return [r[:n] for r in B[:n]], [B[n+a][:n] for a in range(m)], [r[n:] for r in B[n:]]
ok2=okH=True
for a,b,c,d in itertools.product(range(-3,4),repeat=4):
    P1,(q,),_=apply([0,2,1,3],P,[[a,b,c,d]])
    x,y=a+c,b+d; x1,y1=q[0]+q[2],q[1]+q[3]
    ok2&=(P1==P and (x1,y1)==(3*x+2*y,-2*x-y))
for _ in range(3000):
    x=random.randint(-6,6); a=random.randint(-9,9); b=random.randint(-9,9); q=[a,b,x-a,-x-b]
    M=abs(x); s=1 if x>=0 else -1
    H=lambda q: max(abs((q[0]-q[2])-(-s*(q[1]-q[3]))), abs((q[0]-q[2])+(-s*(q[1]-q[3])))-2*M)
    _,(q1,),_=apply([0,2,1,3],P,[q]); okH&=(H(q1)==H(q))
print("(2) 4-cycle T=1324 restores P, pair-sum matrix [[3,2],[-2,-1]]:", ok2, " zero-charge H_M invariant:", okH)
_,_,Fb=apply([0,2,1,3]*5,P,[[2,-2,2,-2],[0,2,-2,0]]); print("    Tang rows after T^5: F_fg =", Fb[0][1])
# (3) corank-2 strict example: weight-4 four-cycle, transport of (a,b,a,b) under T
P4=cyc(4,4); v=[1,1,1,1]; seq=[]
for rep in range(4):
    for k in [0,2,1,3]:
        S=bud(P4,v,k); P4=mut(P4,k); v=v[:]; v[k]=S-v[k]
    seq.append((v[0],v[1]))
print("(3) weight-4 4-cycle, T^n (a,b):", seq, " P restored:", P4==cyc(4,4))
# (4) corank-3 free-group representation on Sym2: R_g v >= v and trivial stabilizer (random words)
def mm(X,Y): return [[sum(X[i][k]*Y[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
U=[[1,4],[0,1]]; V=[[1,0],[4,1]]; Ui=[[1,-4],[0,1]]; Vi=[[1,0],[-4,1]]
ok4=True; minv=None
for _ in range(3000):
    g=[[1,0],[0,1]]; w=[random.choice((0,1,2,3)) for _ in range(random.randint(1,12))]
    for l in w: g=mm(g,[U,Ui,V,Vi][l])
    (p,q),(r,s)=g; t=(p*p+q*q, r*r+s*s, (p+r)**2+(q+s)**2)
    ok4&= t[0]>=1 and t[1]>=1 and t[2]>=2
print("(4) Sym2 rep of <U,V>: R_g v >= (1,1,2) on 3000 random words:", ok4)
# (5) Collatz: free-group identity [UA,VB] k^-1 = U[A,V]U^-1 [UV,k] k [U,VB] k^-1, k=[A,B], U=[Y,A], V=[Y,B], [x,y]=xyx^-1y^-1
def red(w):
    out=[]
    for x in w:
        if out and out[-1]==-x: out.pop()
        else: out.append(x)
    return out
inv=lambda w:[-x for x in reversed(w)]
com=lambda x,y: red(x+y+inv(x)+inv(y))
A,B,Y=[1],[2],[3]
k=com(A,B); Uw=com(Y,A); Vw=com(Y,B)
lhs=red(com(red(Uw+A),red(Vw+B))+inv(k))
rhs=red(Uw+com(A,Vw)+inv(Uw)+com(red(Uw+Vw),k)+k+com(Uw,red(Vw+B))+inv(k))
print("(5) commutator identity holds in the free group:", lhs==rhs, "; inverse equals [[A,B],Y]:", red(inv(lhs))==com(k,Y))
