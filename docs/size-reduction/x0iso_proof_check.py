"""Check the proof of x0-isotropy: (1) increment identity bil(z_{r h}) - bil(z_h) = x_(j,0) x_(j,1) / 2 for any single
reflection r = r_(j,e); (2) along a reduced syllable word built by left multiplication, before each single syllable in
a new block j both mate coordinates are > 0 (positivity), and full syllables contribute 0."""
import random, sys
from fractions import Fraction
src=open(sys.argv[1]).read()
exec(src.split('def run')[0])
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
    return v,m,K,idx,A,[[D(s,t) for t in K] for s in K]
def zpart(v,x,idx,m):
    # z with bil(z,v_i) = (x_(i,0)-x_(i,1))/2 ; check bil(z,z) via Gram: solve on first 4 independent normals
    a=[Fraction(x[idx[(i,0)]]-x[idx[(i,1)]],2) for i in range(m)]
    rows=[[Fraction(v[i][3]),Fraction(-v[i][2]),Fraction(-v[i][1]),Fraction(v[i][0]),a[i]] for i in range(m)]
    r=0;piv=[]
    for c in range(4):
        p=next((k for k in range(r,m) if rows[k][c]!=0),None)
        if p is None: continue
        rows[r],rows[p]=rows[p],rows[r]
        for k in range(m):
            if k!=r and rows[k][c]!=0:
                f=rows[k][c]/rows[r][c]; rows[k]=[x1-f*y1 for x1,y1 in zip(rows[k],rows[r])]
        piv.append(c); r+=1
    assert all(rows[k][4]==0 for k in range(r,m)), "anti part not in f(V)"
    z=[Fraction(0)]*4
    for k,c in enumerate(piv): z[c]=rows[k][4]/rows[k][c]
    return z
bad_inc=bad_pos=bad_full=0; tested=0
for normals,ml,trials in [(N4,8,3000),(N12,6,3000)]:
    v,m,K,idx,A,Dm=setup(normals)
    x0=[-sum(Dm[s][t] for s in range(len(K))) for t in range(len(K))]
    refl=lambda x,s: [x[t]-x[s]*Dm[s][t] for t in range(len(K))]
    random.seed(7)
    for _ in range(trials):
        L=random.randint(1,ml); x=x0; last=None; zb=Fraction(0)
        for _ in range(L):
            j=random.choice([i for i in range(m) if i!=last]); kind=random.randint(0,2); last=j
            p0,p1=x[idx[(j,0)]],x[idx[(j,1)]]
            if p0<=0 or p1<=0: bad_pos+=1
            before=bil(zpart(v,x,idx,m),zpart(v,x,idx,m))
            if kind<2:
                s=idx[(j,kind)]; x=refl(x,s)
                after=bil(zpart(v,x,idx,m),zpart(v,x,idx,m))
                if after-before!=Fraction(p0*p1,2): bad_inc+=1
            else:
                x=refl(refl(x,idx[(j,0)]),idx[(j,1)])
                after=bil(zpart(v,x,idx,m),zpart(v,x,idx,m))
                if after!=before: bad_full+=1
            tested+=1
print("steps tested:",tested,"increment-identity failures:",bad_inc,"positivity failures:",bad_pos,"full-syllable changes:",bad_full)
