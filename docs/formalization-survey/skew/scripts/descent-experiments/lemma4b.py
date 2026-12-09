import itertools, sys
def roots(A, n, maxh=40, maxit=12):
    simple=[tuple(1 if j==i else 0 for j in range(n)) for i in range(n)]
    R=set(simple); frontier=list(simple)
    for it in range(maxit):
        new=[]
        for v in frontier:
            for i in range(n):
                Av_i=sum(A[i][j]*v[j] for j in range(n))
                w=list(v); w[i]-=Av_i; w=tuple(w)
                if all(c>=0 for c in w) and sum(w)<=maxh and w not in R:
                    R.add(w); new.append(w)
        frontier=new
    return R
def test(B, d):
    n=len(B)
    A=[[2 if i==j else -abs(B[i][j]) for j in range(n)] for i in range(n)]
    # companionS: U_ab = d_a if a==b, -d_a b_ab if a<b, 0 if a>b (upper labelled)
    U=[[d[a] if a==b else (-d[a]*B[a][b] if a<b else 0) for b in range(n)] for a in range(n)]
    S=[[d[i]*A[i][j] for j in range(n)] for i in range(n)]
    R=roots(A,n)
    chi=lambda x,y: sum(x[a]*U[a][b]*y[b] for a in range(n) for b in range(n))
    sym=lambda x,y: sum(x[a]*S[a][b]*y[b] for a in range(n) for b in range(n))
    bad=[]
    for x in R:
        dx=sym(x,x)//2
        for nn in R:
            if x==nn: continue
            h=chi(x,nn)
            if h<=0 or chi(nn,x)!=0: continue
            dn=sym(nn,nn)//2
            if h%dx or h%dn: print("nondiv",x,nn); continue
            p=h//dx; q=h//dn
            # case positive k=X: x<=n and x<=p x - n
            if all(x[i]<=nn[i] for i in range(n)) and all(x[i]<=p*x[i]-nn[i] for i in range(n)):
                bad.append(('X',x,nn,p,q))
            # case negative k=N: n<=x and n <= q n - x
            if all(nn[i]<=x[i] for i in range(n)) and all(nn[i]<=q*nn[i]-x[i] for i in range(n)):
                bad.append(('N',x,nn,p,q))
    return bad
cnt=0
allpq=set()
for n in [2,3]:
    vals=range(0,4)
    for dvec in itertools.product([1,2,3],repeat=n):
        for ent in itertools.product(range(0,5),repeat=n*(n-1)//2):
            B=[[0]*n for _ in range(n)]; ok=True
            k=0
            for i in range(n):
                for j in range(i+1,n):
                    B[i][j]=ent[k]; k+=1
                    if (dvec[i]*B[i][j])%dvec[j]: ok=False
                    else: B[j][i]=-(dvec[i]*B[i][j])//dvec[j]
            if not ok: continue
            bad=test(B,dvec)
            cnt+=1
            for b in bad:
                pq=(b[3],b[4]); allpq.add(pq)
print("pq of counterexamples:",sorted(allpq), cnt)
