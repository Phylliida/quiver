import numpy as np, itertools, random
random.seed(1)
def cox(A,perm):
    n=len(A); P=np.array(A,float)[np.ix_(perm,perm)]
    L=np.triu(P,1); U=np.eye(n)-L
    Phi=-np.linalg.solve(U,U.T)
    return max(abs(np.linalg.eigvals(Phi)))
worst=1e9
for trial in range(300):
    n=random.randint(3,8)
    A=np.zeros((n,n))
    for i in range(n):
        for j in range(i+1,n):
            if random.random()<0.4: A[i,j]=A[j,i]=random.choice([1,1,1,2])
    a=max(np.linalg.eigvalsh(A))
    if a<=2.0001: continue
    beta=((a*a-2)+np.sqrt((a*a-2)**2-4))/2
    for _ in range(10):
        perm=list(range(n)); random.shuffle(perm)
        r=cox(A,perm); worst=min(worst,r/beta)
print("min rho/beta",worst)
# E10 Coxeter poly
T=[(0,1),(0,2),(2,3),(0,4),(4,5),(5,6),(6,7),(7,8),(8,9)]
A=np.zeros((10,10))
for i,j in T: A[i,j]=A[j,i]=1
L=np.triu(A,1);U=np.eye(10)-L;Phi=-np.linalg.solve(U,U.T)
print(np.round(np.poly(Phi),6))
