import itertools, sys, random
def mutate_seed(B, C, k):
    # B: n x n exchange (skew-symmetrizable), C: c-vectors as columns (n x n), principal coeffs
    n=len(B)
    Bn=[row[:] for row in B]; Cn=[row[:] for row in C]
    for i in range(n):
        for j in range(n):
            if i==k or j==k: Bn[i][j]=-B[i][j]
            else:
                Bn[i][j]=B[i][j]+ (abs(B[i][k])*B[k][j]+B[i][k]*abs(B[k][j]))//2
    # c-vectors: column k negated, column j += [sign(c_k) b_kj]_+ c_k
    ck=[C[r][k] for r in range(n)]
    sgn=1 if all(x>=0 for x in ck) else -1
    for j in range(n):
        if j==k:
            for r in range(n): Cn[r][k]=-C[r][k]
        else:
            m=max(sgn*B[k][j],0)
            for r in range(n): Cn[r][j]=C[r][j]+m*ck[r]
    return Bn,Cn
def analyze(B0,d,depth=6):
    n=len(B0)
    A=[[2 if i==j else -abs(B0[i][j]) for j in range(n)] for i in range(n)]
    U=[[d[a] if a==b else (-d[a]*B0[a][b] if a<b else 0) for b in range(n)] for a in range(n)]
    S=[[d[i]*A[i][j] for j in range(n)] for i in range(n)]
    chi=lambda x,y: sum(x[a]*U[a][b]*y[b] for a in range(n) for b in range(n))
    sym=lambda x,y: sum(x[a]*S[a][b]*y[b] for a in range(n) for b in range(n))
    seen=set(); res={'R1':0,'R2':0,'R3':0,'tot':0}; bad={}
    start=(tuple(map(tuple,B0)), tuple(tuple(1 if r==c else 0 for c in range(n)) for r in range(n)))
    frontier=[start]
    for dep in range(depth):
        nf=[]
        for (Bt,Ct) in frontier:
            key=tuple(sorted(tuple(Ct[r][c] for r in range(n)) for c in range(n)))
            if key in seen: continue
            seen.add(key)
            cs=[tuple(Ct[r][c] for r in range(n)) for c in range(n)]
            check(cs,n,d,chi,sym,res,bad,B0)
            for k in range(n):
                Bn,Cn=mutate_seed([list(r) for r in Bt],[list(r) for r in Ct],k)
                nf.append((tuple(map(tuple,Bn)),tuple(map(tuple,Cn))))
        frontier=nf
    return res,bad
def check(cs,n,d,chi,sym,res,bad,B0):
    pos=[all(x>=0 for x in c) for c in cs]
    absd=[tuple(abs(x) for x in c) for c in cs]
    # hom pairs: a pos, b neg, chi(|a|,|b|)>0
    H=set()
    for a in range(n):
        for b in range(n):
            if pos[a] and not pos[b] and chi(absd[a],absd[b])>0: H|={a,b}
    if not H: return
    res['tot']+=1
    def dlen(v): return sym(v,v)//2
    def size1(cl): return sum(sum(abs(x) for x in c) for c in cl)
    def cohgt(v):
        v=tuple(abs(x) for x in v); dv=dlen(v)
        return sum(d[i]*v[i] for i in range(n))//dv
    def size2(cl): return sum(cohgt(c) for c in cl)
    def kdim(v): return sum(d[i]*abs(v[i]) for i in range(n))
    def size3(cl): return sum(kdim(c) for c in cl)
    def mut(k):
        ck=cs[k]; dk=dlen(ck); new=[]
        for j in range(n):
            if j==k: new.append(tuple(-x for x in ck)); continue
            # class change: s_{c_k} c_j if in passSet (approximate: use formula c_j + [eps w/d]_+ c_k)
            om=chi(cs[j],ck)-chi(ck,cs[j])  # omega(c_k,c_j)= chi(c_j,c_k)-chi(c_k,c_j)
            eps=1 if pos[k] else -1
            m=max(eps*om//dk,0) if (eps*om)%dk==0 else None
            if m is None: m=max((eps*om)//dk,0)
            new.append(tuple(cs[j][r]+m*ck[r] for r in range(n)))
        return new
    oks={}
    for name,meas,sz in [('R1',lambda a:sum(absd[a]),size1),('R2',lambda a:cohgt(cs[a]),size2),('R3',lambda a:kdim(cs[a]),size3)]:
        mval=min(meas(a) for a in H)
        ok=False
        for k in H:
            if meas(k)==mval:
                if sz(mut(k))<sz(cs): ok=True
        oks[name]=ok
        if ok: res[name]+=1
        else: bad.setdefault(name,(cs,B0,d))
    # combined: R1 with size1 or R2 with size2 -- different measures, so test R1 with size1 or R2 with size1
    mv=min(sum(absd[a]) for a in H); mv2=min(cohgt(cs[a]) for a in H)
    c1=any(size1(mut(k))<size1(cs) for k in H if sum(absd[k])==mv)
    c2=any(size1(mut(k))<size1(cs) for k in H if cohgt(cs[k])==mv2)
    if not (c1 or c2): print("BOTH FAIL",cs,B0,d)
for n in [2,3]:
    for dvec in itertools.product([1,2,3],repeat=n):
        for ent in itertools.product(range(0,4),repeat=n*(n-1)//2):
            B=[[0]*n for _ in range(n)]; ok=True; k=0
            for i in range(n):
                for j in range(i+1,n):
                    B[i][j]=ent[k]; k+=1
                    if (dvec[i]*B[i][j])%dvec[j]: ok=False
                    else: B[j][i]=-(dvec[i]*B[i][j])//dvec[j]
            if not ok: continue
            res,bad=analyze(B,dvec,depth=7 if n==2 else 5)
            if any(res[r]<res['tot'] for r in ['R1','R2','R3']):
                print(n,dvec,[row for row in B],res,{k:v[0] for k,v in bad.items()})
