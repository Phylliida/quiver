import itertools, sys
import numpy as np
from collections import deque
sys.path.insert(0,'.')
from fn_test import quiver, comp
def move(U,a,inv=False):
    # basis w; pair (x,y) at (a,a+1) -> (y, s_y x) ; inverse (x,y) -> (s_x y, x)
    n=len(U); A=U+U.T
    # represent new basis in old coordinates
    T=np.eye(n,dtype=int)
    if not inv:
        # new w_a = y = e_{a+1}; new w_{a+1} = s_y x = e_a - A[a,a+1] e_{a+1}
        T[:,a]=0; T[a+1,a]=1
        T[:,a+1]=0; T[a,a+1]=1; T[a+1,a+1]=-A[a,a+1]
    else:
        T[:,a]=0; T[a+1,a]=1; T[a,a]=-A[a,a+1]
        T[:,a+1]=0; T[a,a+1]=1
    V=T.T@U@T
    return V,T
def signs(n):
    for d in itertools.product([1,-1],repeat=n-1): yield np.diag((1,)+d)
def canon(U):
    best=None
    for D in signs(len(U)):
        k=tuple((D@U@D).flatten())
        if best is None or k<best: best=k
    return best
def acyclic(U):
    n=len(U)
    for D in signs(n):
        V=D@U@D
        if all(V[a,b]<=0 for a in range(n) for b in range(a+1,n)): return D
    return None
def bfs(U0,bound,maxstates=400000):
    seen={canon(U0)}; q=deque([U0])
    while q and len(seen)<maxstates:
        U=q.popleft()
        if not (np.triu(U,1)==np.triu(U,1)).all(): pass
        assert all(U[a,b]==0 for a in range(len(U)) for b in range(a)), U
        if acyclic(U) is not None: return U,len(seen)
        for a in range(len(U)-1):
            for inv in (False,True):
                V,_=move(U,a,inv)
                if np.abs(V).max()>bound: continue
                k=canon(V)
                if k not in seen: seen.add(k); q.append(V)
    return None,len(seen)
if __name__=='__main__':
    for name,v,s in [("FN Q'",(-1,2,0,0,-2,-2),(3,1,0,2)),('FN Q',(1,2,-2,0,-2,2),(3,0,1,2)),('FN Q',(1,2,-2,0,-2,2),(3,0,2,1))]:
        U=comp(quiver(v),s)
        for bound in (6,10,16):
            r,cnt=bfs(U,bound)
            print(name,s,'bound',bound,'states',cnt,'acyclic found' if r is not None else 'none')
            if r is not None: print(r); break
