import random
from fractions import Fraction
exec(open(__import__('os').path.join(__import__('os').path.dirname(__file__),'rigid.py')).read().split('def run')[0])
def setup(normals):
    v=[vec(g) for g in normals]; m=len(v)
    K=[(i,b) for i in range(m) for b in (0,1)]; idx={k:n for n,k in enumerate(K)}
    A=[[bil(v[i],v[j]) for j in range(m)] for i in range(m)]
    kap=lambda i,j: m*min(i,j)+max(i,j)
    def D(s,t):
        (i,b),(j,c)=s,t
        if i==j: return 2 if b==c else 0
        L=abs(A[i][j])//2+4+2*kap(i,j)
        return (-L+A[i][j]//2) if b==c else (-L-A[i][j]//2)
    Dm=[[D(s,t) for t in K] for s in K]
    return v,m,K,idx,A,Dm
def solve_z(v,a):
    # find z in Q^4 with bil(z,v_i)=a_i for all i (least: use first 4 independent eqs then verify)
    m=len(v)
    rows=[[Fraction(v[i][3]),Fraction(-v[i][2]),Fraction(-v[i][1]),Fraction(v[i][0]),Fraction(a[i])] for i in range(m)]
    # gaussian elimination on 4 unknowns
    r=0; piv=[]
    for c in range(4):
        p=None
        for k in range(r,m):
            if rows[k][c]!=0: p=k;break
        if p is None: continue
        rows[r],rows[p]=rows[p],rows[r]
        for k in range(m):
            if k!=r and rows[k][c]!=0:
                f=rows[k][c]/rows[r][c]; rows[k]=[x-f*y for x,y in zip(rows[k],rows[r])]
        piv.append(c); r+=1
    if any(rows[k][4]!=0 for k in range(r,m)): return None
    z=[Fraction(0)]*4
    for k,c in enumerate(piv): z[c]=rows[k][4]/rows[k][c]
    return z
for normals,ml,trials in [(N4,7,20000),(N12,6,20000)]:
    v,m,K,idx,A,Dm=setup(normals)
    def refl(x,s):
        xs=x[s]; return x if xs==0 else [x[t]-xs*Dm[s][t] for t in range(len(K))]
    def syl(x,i,k):
        if k==0: return refl(x,idx[(i,0)])
        if k==1: return refl(x,idx[(i,1)])
        return refl(refl(x,idx[(i,0)]),idx[(i,1)])
    x0=[-sum(Dm[s][t] for s in range(len(K))) for t in range(len(K))]
    random.seed(2); iso=0; notinf=0; tot=0; sgns={}
    for _ in range(trials):
        L=random.randint(1,ml); word=[]; last=None
        for _ in range(L):
            i=random.choice([j for j in range(m) if j!=last]); k=random.randint(0,2); word.append((i,k)); last=i
        if all(k==2 for _,k in word): continue
        x=x0
        for (i,k) in word: x=syl(x,i,k)
        a=[(x[idx[(i,0)]]-x[idx[(i,1)]])//2 if (x[idx[(i,0)]]-x[idx[(i,1)]])%2==0 else Fraction(x[idx[(i,0)]]-x[idx[(i,1)]],2) for i in range(m)]
        z=solve_z(v,a); tot+=1
        if z is None: notinf+=1; continue
        q=bil(z,z); iso+= (q==0); sgns[(q>0)-(q<0)]=sgns.get((q>0)-(q<0),0)+1
    print("m=",m,tot,"iso",iso,"signs",sgns)
