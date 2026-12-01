import sys, itertools
from fractions import Fraction
N4=[[[1,0],[0,1]],[[-7,-16],[4,9]],[[-15,-64],[-56,-239]],[[17,64],[-4,-15]]]
N12=N4+[[[-271,-1696],[-120,-751]],[[25,144],[-4,-23]],[[-447,1024],[-1984,4545]],[[34873,-79888],[-19644,45001]],
 [[133681,-306240],[499208,-1143599]],[[-134575,308288],[31548,-72271]],[[3486001,-7985824],[1543624,-3536175]],[[-296871,680080],[47420,-108631]]]
def vec(g): return (g[0][0],g[0][1],g[1][0],g[1][1])
def bil(x,y): return x[0]*y[3]-x[1]*y[2]-x[2]*y[1]+x[3]*y[0]
def run(normals, maxlen):
    v=[vec(g) for g in normals]; m=len(v)
    K=[(i,b) for i in range(m) for b in (0,1)]; idx={k:n for n,k in enumerate(K)}
    A=[[bil(v[i],v[j]) for j in range(m)] for i in range(m)]
    def kap(i,j): return m*min(i,j)+max(i,j)
    def D(s,t):
        (i,b),(j,c)=s,t
        if i==j: return 2 if b==c else 0
        L=abs(A[i][j])//2+4+2*kap(i,j)
        return (-L+A[i][j]//2) if b==c else (-L-A[i][j]//2)
    Dm=[[D(s,t) for t in K] for s in K]
    sg=lambda b: -1 if b else 1
    def f(z): return [sg(b)*bil(z,v[i]) for (i,b) in K]
    def refl(x,s):
        xs=x[s]
        if xs==0: return x
        return [x[t]-xs*Dm[s][t] for t in range(len(K))]
    # syllables: (i,kind) kind 0: rho_f, 1: rho_t, 2: pi
    def apply_syl(x,i,kind):
        if kind==0: return refl(x,idx[(i,0)])
        if kind==1: return refl(x,idx[(i,1)])
        return refl(refl(x,idx[(i,0)]),idx[(i,1)])
    x1=f((1,0,0,0)); x2=f((0,0,1,0))
    basisS=[f(e) for e in [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]]
    def anti(x): return all(x[idx[(i,1)]]==-x[idx[(i,0)]] for i in range(m))
    # rank test for membership in span(basisS) over Q
    import copy
    def inS(x):
        M=[list(map(Fraction,r)) for r in basisS]+[list(map(Fraction,x))]
        # rank of 5 rows
        rows=M; r=0; cols=len(K)
        rows=[row[:] for row in rows]
        for c in range(cols):
            piv=None
            for k in range(r,len(rows)):
                if rows[k][c]!=0: piv=k;break
            if piv is None: continue
            rows[r],rows[piv]=rows[piv],rows[r]
            for k in range(len(rows)):
                if k!=r and rows[k][c]!=0:
                    fac=rows[k][c]/rows[r][c]
                    rows[k]=[a-fac*b for a,b in zip(rows[k],rows[r])]
            r+=1
        return r==4
    cnt=0; bad=[]
    # DFS over reduced words: apply letters right-to-left? h acts on x by applying syllables in sequence (word order)
    def dfs(word,y1,y2,last):
        nonlocal cnt
        if word:
            nonC=any(k!=2 for (_,k) in word)
            if nonC and anti(y1) and anti(y2):
                ok = inS(y1) and inS(y2)
                bad.append((list(word),ok))
        if len(word)==maxlen: return
        for i in range(m):
            if i==last: continue
            for kind in range(3):
                cnt+=1
                dfs(word+[(i,kind)],apply_syl(y1,i,kind),apply_syl(y2,i,kind),i)
    dfs([],x1,x2,None)
    return cnt,bad
for normals,ml in [(N4,6),(N12,4)]:
    cnt,bad=run(normals,ml)
    print("m=",len(normals),"words tried",cnt,"non-C words with hL in Anti:",len(bad),"of which hL in S:",sum(1 for _,ok in bad if ok))
    print(bad[:5])
