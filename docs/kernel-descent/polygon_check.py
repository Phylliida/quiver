# improved-gadget-3.txt: rank-two "polygon-area" invariant
#   Q_P(u) = sum_i u_i^2 - sum_{i<j in angular order of z} P_ij u_i u_j,   P_ij = det(z_i, z_j),
# claimed invariant under mutation + kernel transport (arbitrary real kernel vectors).
import random, math, sys
sys.path.insert(0,'docs/kernel-descent')
from flat_coverage import mut, kernel
def det(a,b): return a[0]*b[1]-a[1]*b[0]
def Q(z,u):
    n=len(z); order=sorted(range(n), key=lambda i: math.atan2(z[i][1],z[i][0])); A=0
    for a in range(n):
        for b in range(a+1,n):
            i,j=order[a],order[b]; A+=det(z[i],z[j])*u[i]*u[j]
    return sum(x*x for x in u)-A
random.seed(7); byn={}; okreal=tot=0
for trial in range(6000):
    n=random.randint(3,7)
    z=[(random.randint(-4,4),random.randint(-4,4)) for _ in range(n)]
    if any(p==(0,0) for p in z): continue
    P=[[det(z[i],z[j]) for j in range(n)] for i in range(n)]
    if all(x==0 for r in P for x in r): continue          # rank 0: z collinear, excluded (theorem assumes rank 2)
    K=kernel(P); coef=[random.randint(-6,6) for _ in K]
    u=[sum(c*vec[i] for c,vec in zip(coef,K)) for i in range(n)]
    k=random.randrange(n); S=sum(max(P[k][j],0)*u[j] for j in range(n)); u2=u[:]; u2[k]=S-u[k]
    z2=[(-z[k][0],-z[k][1]) if i==k else (z[i][0]+max(P[i][k],0)*z[k][0], z[i][1]+max(P[i][k],0)*z[k][1]) for i in range(n)]
    tot+=1; okreal+= all(mut(P,k)[i][j]==det(z2[i],z2[j]) for i in range(n) for j in range(n))
    c=byn.setdefault(n,[0,0]); c[1]+=1; c[0]+=(Q(z,u)==Q(z2,u2))
print(f"realization reproduces mu_k(P): {okreal}/{tot}; Q invariant by n: {byn}")
