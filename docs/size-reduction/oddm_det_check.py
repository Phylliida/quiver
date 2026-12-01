import random
def bareiss(M):
    M=[r[:] for r in M]; n=len(M); prev=1; sign=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]!=0: M[k],M[i]=M[i],M[k]; sign=-sign; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n):
                M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return sign*M[n-1][n-1]
def E_of(A,m):
    kap=lambda i,j: m*min(i,j)+max(i,j)
    L=lambda i,j: abs(A[i][j])//2+4+2*kap(i,j)
    idx=[(i,b) for i in range(m) for b in (0,1)]
    def D(s,t):
        if s[0]==t[0]: return 2 if s[1]==t[1] else 0
        a=A[s[0]][t[0]]
        # Lean Int division: a/2 with a ≡ 2 mod 4 is exact
        return -L(s[0],t[0])+a//2 if s[1]==t[1] else -L(s[0],t[0])-a//2
    def E(s,t):
        if s[0]<t[0]: return -D(s,t)
        if t[0]<s[0]: return D(s,t)
        return 0
    return [[E(s,t) for t in idx] for s in idx]
random.seed(1)
for m in (3,5,7,9,13,15,4,6):
    zs=0
    for trial in range(30):
        A=[[0]*m for _ in range(m)]
        for i in range(m):
            for j in range(i+1,m):
                A[i][j]=A[j][i]=4*random.randint(-50,50)+2
        d=bareiss(E_of(A,m))
        zs+= d==0
    print(m, "zero dets:",zs,"/30  sample det v2:", (lambda d: (d & -d).bit_length()-1 if d else None)(d))
print("--- random symmetric sign pattern sigma on top of EmatQ")
def signed(E, sig):
    n=len(E); return [[sig[min(s,t)][max(s,t)]*E[s][t] for t in range(n)] for s in range(n)]
for m in (3,5,7,9,13,15):
    zs=0
    for trial in range(20):
        A=[[0]*m for _ in range(m)]
        for i in range(m):
            for j in range(i+1,m):
                A[i][j]=A[j][i]=4*random.randint(-50,50)+2
        E=E_of(A,m); n=2*m
        sig=[[random.choice((1,-1)) for _ in range(n)] for _ in range(n)]
        d=bareiss(signed(E,sig)); zs+= d==0
    print(m,"zero dets with random sigma:",zs,"/20")
# structured pattern: flip sign of entries with b=b'=1 (mate-dependent)
print("--- structured: sigma = -1 iff both mate bits are 1")
for m in (3,5,7,9,13,15):
    zs=0
    for trial in range(20):
        A=[[0]*m for _ in range(m)]
        for i in range(m):
            for j in range(i+1,m):
                A[i][j]=A[j][i]=4*random.randint(-50,50)+2
        E=E_of(A,m); n=2*m
        sig=[[(-1 if (s%2==1 and t%2==1) else 1) for t in range(n)] for s in range(n)]
        zs+= bareiss(signed(E,sig))==0
    print(m,"zero dets:",zs,"/20")
