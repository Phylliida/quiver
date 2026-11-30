import random
def pos(x): return max(x,0)
def mutate(B,k):
    n=len(B); C=[row[:] for row in B]
    for i in range(n):
        for j in range(n):
            if i==k or j==k: C[i][j]=-B[i][j]
            else: C[i][j]=B[i][j]+pos(B[i][k])*pos(B[k][j])-pos(-B[i][k])*pos(-B[k][j])
    return C
random.seed(1)
# pair move check: K = range(nK), Kp index (s,e) -> 2s+e, markers then data rows
nK=4; r=2
for trial in range(200):
    E=[[0]*nK for _ in range(nK)]
    for s in range(nK):
        for t in range(s+1,nK):
            v=2*random.randint(-3,3); E[s][t]=v; E[t][s]=-v
    X=[[random.randint(-5,5) for _ in range(nK)] for _ in range(r)]
    n=2*nK+nK+r
    def build(d,sigma):  # sigma: Kp-index -> Kp-index (perm); entries B(a,b)=B0(sigma a, sigma b)
        B=[[0]*n for _ in range(n)]
        def B0(a,b):
            s,e=divmod(a,2); t,h=divmod(b,2); return (-1)**(e+h)*E[s][t]
        for a in range(2*nK):
            for b in range(2*nK): B[a][b]=B0(sigma[a],sigma[b])
        for s in range(nK):
            f=2*nK+s
            for a in range(2*nK):
                t,h=divmod(sigma[a],2)
                val=(4*(-1)**h if t==s else 0)
                B[f][a]=val; B[a][f]=-val
        for c in range(r):
            f=3*nK+c
            for a in range(2*nK):
                t,h=divmod(sigma[a],2); val=4*d[c][t]
                B[f][a]=val; B[a][f]=-val
        return B
    sigma=list(range(2*nK)); random.shuffle(sigma)
    B=build(X,sigma)
    # random ff entries
    for f in range(2*nK,n):
        for g in range(f+1,n):
            v=random.randint(-9,9); B[f][g]=v; B[g][f]=-v
    s=random.randrange(nK)
    inv=[0]*(2*nK)
    for a in range(2*nK): inv[sigma[a]]=a
    k=inv[2*s]; j=inv[2*s+1]
    B2=mutate(mutate(B,k),j)
    D=lambda s_,t_: 2 if s_==t_ else -abs(E[s_][t_])
    d2=[[ (-x[s] if t==s else x[t]-D(s,t)*x[s]) for t in range(nK)] for x in X]
    tau=lambda a: a^1 if a//2==s else a
    sigma2=[tau(sigma[a]) for a in range(2*nK)]
    B3=build(d2,sigma2)
    # compare all entries except ff
    good=all(B2[a][b]==B3[a][b] for a in range(n) for b in range(n) if a<2*nK or b<2*nK)
    if not good: print("FAIL",trial); break
else: print("pair move Shape lemma OK on 200 random trials")
