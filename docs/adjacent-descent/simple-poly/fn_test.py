import itertools, sys
import numpy as np
sys.path.insert(0,'/home/bepis/math/quiver-mutation/docs/adjacent-descent/impostor')
from lambda_check import in_lambda
def quiver(v):
    b12,b13,b14,b23,b24,b34=v; B=np.zeros((4,4),int)
    for (i,j),x in zip([(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)],v): B[i,j]=x; B[j,i]=-x
    return B
def comp(B,s):
    n=len(s); U=np.eye(n,dtype=int)
    for a in range(n):
        for b in range(a+1,n): U[a,b]=-B[s[a],s[b]]
    return U
def stok(U,e):
    n=len(e)
    for a in range(n):
        for b in range(a+1,n):
            if e[a]==e[b] and U[a,b]>0: return False
            if e[a]==-1 and e[b]==1 and U[a,b]!=0: return False
    return True
def lamtest(U):
    c=-np.linalg.inv(U)@U.T; w,V=np.linalg.eig(c.T); i=np.argmax(abs(w)); rho=w[i]
    if abs(rho.imag)>1e-9 or rho.real<=1+1e-9: return None
    srt=sorted(abs(w)); 
    if abs(srt[-1]-srt[-2])<1e-9: return None
    lam=V[:,i].real; lam/=np.abs(lam).max()
    if (np.abs(lam)<1e-9).any(): return ('zero',)
    e=np.sign(lam).astype(int)
    return ('pass' if stok(U,e) or stok(U,-e) else 'fail', rho.real, e)
for name,v in [('FN Q',(1,2,-2,0,-2,2)),("FN Q'",(-1,2,0,0,-2,-2))]:
    B=quiver(v); print(name)
    for s in itertools.permutations(range(4)):
        r=lamtest(comp(B,s))
        if r and r[0]=='pass': print('  ',s,'Lambda' if in_lambda(B,s) else '-', r)
