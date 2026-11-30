import random
random.seed(2)
def mm(a,b): return [[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def adj(a): return [[a[1][1],-a[0][1]],[-a[1][0],a[0][0]]]
U=[[1,4],[0,1]]; V=[[1,0],[4,1]]
def Upow(n): return [[1,4*n],[0,1]]
def conj(j): return mm(mm(Upow(j),V),Upow(-j))
gs=[[[1,0],[0,1]],conj(1),conj(2),conj(3),mm(conj(1),conj(2)),mm(conj(3),adj(conj(1)))]
m=len(gs)
vec=lambda g:[g[0][0],g[0][1],g[1][0],g[1][1]]
J=[[0,0,0,1],[0,0,-1,0],[0,-1,0,0],[1,0,0,0]]
def bil(x,y): return sum(x[i]*J[i][j]*y[j] for i in range(4) for j in range(4))
v=[vec(g) for g in gs]
A=[[bil(v[i],v[j]) for j in range(m)] for i in range(m)]
assert all(A[i][j]%4==2 for i in range(m) for j in range(m)), "A mod 4"
M=max(abs(A[i][j]) for i in range(m) for j in range(m)); L=2*M+3
K=[(i,b) for i in range(m) for b in (True,False)]
def D(s,t):
    (i,b),(j,c)=s,t
    if i==j: return 2 if b==c else 0
    return -L+A[i][j]//2 if b==c else -L-A[i][j]//2
def rr(k,x):  # row reflection
    return {t:(-x[k] if t==k else x[t]-D(k,t)*x[k]) for t in K}
def f(z):
    return {(i,b):(1 if b else -1)*bil(z,v[i]) for (i,b) in K}
def refl(i,z):
    c=bil(v[i],z); return [z[a]-v[i][a]*c for a in range(4)]
# c_i acts as r_i
for i in range(m):
    for _ in range(5):
        z=[random.randint(-9,9) for _ in range(4)]
        x=rr((i,False),rr((i,True),f(z)))
        assert x==f(refl(i,z))
print("c_i on f(z) = f(r_i z): OK")
# ping-pong invariant
x0={t:-sum(D(s,t) for s in K) for t in K}
assert all(val>0 for val in x0.values())
def apply_syl(x,i,p):
    if p[0]: x=rr((i,True),x)
    if p[1]: x=rr((i,False),x)
    return x
bad=0
for trial in range(2000):
    n=random.randint(1,6); word=[]; prev=None
    for _ in range(n):
        i=random.choice([j for j in range(m) if j!=prev]); p=random.choice([(1,0),(0,1),(1,1)])
        word.append((i,p)); prev=i
    x=dict(x0)
    for (i,p) in word: x=apply_syl(x,i,p)
    i,p=word[-1]
    # invariant: block i signs: fired negative, unfired positive; outside block positive >= sum of |negatives|
    R=sum(-x[(i,b)] for b in (True,False) if x[(i,b)]<0)
    okb=(x[(i,True)]<0)==bool(p[0]) and (x[(i,False)]<0)==bool(p[1]) and all(x[(i,b)]!=0 for b in (True,False))
    oko=all(x[t]>=R and x[t]>0 for t in K if t[0]!=i)
    if not(okb and oko): bad+=1
print("ping-pong invariant failures:",bad)
# adjointness: (rowAct ks (y^T D)) . y' = (rowAct rev ks (y'^T D)) . y
def rowD(y): return {t:sum(y[s]*D(s,t) for s in K) for t in K}
for trial in range(200):
    ks=[random.choice(K) for _ in range(random.randint(0,6))]
    y={s:random.randint(-3,3) for s in K}; y2={s:random.randint(-3,3) for s in K}
    x=rowD(y)
    for k in ks: x=rr(k,x)
    x2=rowD(y2)
    for k in reversed(ks): x2=rr(k,x2)
    assert sum(x[t]*y2[t] for t in K)==sum(x2[t]*y[t] for t in K)
print("adjointness OK")
# c_i preserves symmetric rows
for i in range(m):
    x={t:0 for t in K}
    for j in range(m):
        val=random.randint(-5,5); x[(j,True)]=val; x[(j,False)]=val
    y=rr((i,False),rr((i,True),x))
    assert all(y[(j,True)]==y[(j,False)] for j in range(m))
print("c_i preserves symmetric rows OK")
