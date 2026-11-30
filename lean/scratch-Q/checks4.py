import random
random.seed(3)
def mm(a,b): return [[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def adj(a): return [[a[1][1],-a[0][1]],[-a[1][0],a[0][0]]]
def vec(g): return [g[0][0],g[0][1],g[1][0],g[1][1]]
def unvec(x): return [[x[0],x[1]],[x[2],x[3]]]
def Upow(n): return [[1,4*n],[0,1]]
V=[[1,0],[4,1]]
def conj(j): return mm(mm(Upow(j),V),Upow(-j))
def randSL():
    g=[[1,0],[0,1]]
    for _ in range(random.randint(1,5)):
        j=random.randint(1,4); e=random.choice([1,-1])
        c=conj(j); g=mm(g, c if e==1 else adj(c))
    return g
J=[[0,0,0,1],[0,0,-1,0],[0,-1,0,0],[1,0,0,0]]
def bil(x,y): return sum(x[i]*J[i][j]*y[j] for i in range(4) for j in range(4))
def Lam(a,b): return lambda X: mm(mm(a,X),adj(b))
def S(X): return [[-e for e in r] for r in adj(X)]
def rg(g): return lambda X: unvec([vec(X)[i]-vec(g)[i]*bil(vec(g),vec(X)) for i in range(4)])
for _ in range(200):
    a,b,g=randSL(),randSL(),randSL()
    X=[[random.randint(-9,9) for _ in range(2)] for _ in range(2)]
    assert S(Lam(a,b)(S(X)))==Lam(b,a)(X)
    assert rg(g)(X)==Lam(g,adj(g))(S(X))
    assert S(S(X))==X
    assert bil(vec(g),vec(g))==2
print("Lambda/S/r_g identities OK")
# ping-pong regions for g_j acting on (p,q)
def inX(j,p,q):
    pp=p-4*j*q; return q!=0 and pp*q>=0 and abs(pp)<abs(q)
def inY(j,p,q):
    pp=p-4*j*q; return pp*q<0 and abs(pp)<abs(q)
bad=0
for _ in range(20000):
    j=random.randint(1,5); p=random.randint(-60,60); q=random.randint(-20,20)
    if p==0 and q==0: continue
    g=conj(j); gi=adj(g)
    np_,nq=g[0][0]*p+g[0][1]*q, g[1][0]*p+g[1][1]*q
    if not inY(j,p,q) and not inX(j,np_,nq): bad+=1
    np_,nq=gi[0][0]*p+gi[0][1]*q, gi[1][0]*p+gi[1][1]*q
    if not inX(j,p,q) and not inY(j,np_,nq): bad+=1
    for j2 in range(1,6):
        if j2!=j and (inX(j,p,q) or inY(j,p,q)) and (inX(j2,p,q) or inY(j2,p,q)): bad+=1
print("ping-pong region failures:",bad)
