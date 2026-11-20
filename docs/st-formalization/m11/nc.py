from seeds import *
def chi(B0,x,y):
    n=len(B0)
    return sum(x[i]*y[i] for i in range(n)) - sum(B0[i][j]*x[i]*y[j] for i in range(n) for j in range(i+1,n))
def family(B0,C):
    """return list of (sign, dimvec) and Hom/Ext matrices between modules (underlying)."""
    n=len(C)
    fam=[]
    for a in range(n):
        col=[C[i][a] for i in range(n)]
        s=1 if all(x>=0 for x in col) else -1
        assert all(s*x>=0 for x in col)
        fam.append((s,[abs(x) for x in col]))
    hom=[[0]*n for _ in range(n)]; ext=[[0]*n for _ in range(n)]
    for a in range(n):
        for b in range(n):
            if a==b: continue
            sa,xa=fam[a]; sb,xb=fam[b]
            c=chi(B0,xa,xb)
            if sa==sb:
                assert c<=0, ("samesign chi>0",a,b,c)
                ext[a][b]=-c
            elif sa==1 and sb==-1:
                hom[a][b]=max(c,0); ext[a][b]=max(-c,0)
            else:
                assert c==0, ("N->X chi!=0",c)
    return fam,hom,ext
def tot(v): return sum(v)
def leq(u,v): return all(a<=b for a,b in zip(u,v))
def termwise_desc(B,C):
    n=len(C); res=[]
    for k in range(n):
        C2=mutate(B,C,k)[1]; ok=True; strict=False
        for a in range(n):
            u=[abs(C2[i][a]) for i in range(n)]; v=[abs(C[i][a]) for i in range(n)]
            if not leq(u,v): ok=False;break
            if u!=v: strict=True
        if ok and strict: res.append(k)
    return res
