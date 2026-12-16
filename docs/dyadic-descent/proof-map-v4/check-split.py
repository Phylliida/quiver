"""Small independent sanity checks for new paper arguments. Not proofs or tests of Lean."""
from itertools import product,combinations
from collections import Counter

# With only one moving target, its position and its contacts determine every update.
# Count all allowable swaps, not just swaps that improve a heuristic order.
def stationary(m):
    pairs=list(combinations(range(m),2));target=m;counts=Counter()
    for gs in product((-1,0,1),repeat=len(pairs)):
        G=[[2*int(i==j) for i in range(m)] for j in range(m)]
        for (i,j),a in zip(pairs,gs): G[i][j]=G[j][i]=a
        # bitmask p records any prior encounter; s records a strict one.
        seen=set()
        def visit(order,h,p,s):
            key=order,h,p,s
            if key in seen:return
            seen.add(key)
            counts['states']+=1
            for i in range(m):
                a,b=order[i:i+2]; swap=order[:i]+(b,a)+order[i+2:]
                if target not in (a,b):
                    if G[a][b]==0: visit(swap,h,p,s)
                    continue
                k=min(a,b);c=h[k]
                if c<0:continue
                assert not(s>>k & 1 or (c and p>>k & 1)), (G,order,h,k,p,s)
                counts['strict' if c else 'swap']+=1
                # Mark a state before exploring it, including cycles of pure swaps.
                visit(swap,tuple(x-c*y for x,y in zip(h,G[k])),p|1<<k,s|(int(c>0)<<k))
        for slot in range(m+1):
            # All orderings equivalent by renaming pivots, as G and initial contacts vary.
            order=tuple(range(slot))+(target,)+tuple(range(slot,m))
            for h in product((-2,-1,0,1,2),repeat=m):
                visit(order,h,0,0);counts['starts']+=1
    return counts

# For a mutation at k, the unimodular change negates k and reflects outgoing neighbors.
def companion():
    n=4;count=0;k=0
    for typ in product([-1,0,1],repeat=n-1):
        for vals in product((-2,-1,1,2),repeat=n-1):
            G=[[2*int(i==j)+int(i!=j)*(-1)**(i+j) for i in range(n)] for j in range(n)]
            for j,(t,g) in enumerate(zip(typ,vals),1):G[k][j]=G[j][k]=g if t else 0
            T=[[int(i==j) for i in range(n)] for j in range(n)];T[k][k]=-1
            for j,t in enumerate(typ,1):
                if t==1:T[k][j]=-G[k][j]
            for i in range(n):
                for j in range(n):
                    expected=G[i][j]
                    if i!=j:
                        if i*j==0:
                            if typ[max(i,j)-1]<0:expected*=-1
                        elif typ[i-1]*typ[j-1]==-1:expected-=G[i][k]*G[k][j]
                    assert expected==sum(T[a][i]*G[a][b]*T[b][j] for a in range(n) for b in range(n))
            count+=1
    return count

def slide():
    tested=0
    for d in product(range(4),repeat=2):
        # E=I-N, sink last. Verify Jᵀ E' J=E and that a fixed -e_k slide, followed by J, restores w.
        E=[[1,-2,-d[0]],[0,1,-d[1]],[0,0,1]];E2=[[1,-2,0],[0,1,0],[-d[0],-d[1],1]]
        def chi(M,v,w): return sum(M[i][j]*v[i]*w[j] for i in range(3) for j in range(3))
        def J(w):return (w[0],w[1],d[0]*w[0]+d[1]*w[1]-w[2])
        p=(0,0,-1)
        for w in product(range(-2,3),repeat=3):
            for v in ((1,0,0),(0,1,0),p):assert chi(E,v,w)==chi(E2,J(v),J(w))
            c=chi(E,p,w)+chi(E,w,p);assert J(tuple(a-c*b for a,b in zip(w,p)))==w
            if w[2]==0:assert chi(E2,J(p),w)==-chi(E,w,p) and chi(E2,w,J(p))==0
            tested+=1
    return tested
if __name__=='__main__':
    print('Fixed pivots and target:', stationary(3));print('Companion transitions:',companion());print('Sink moves:',slide())
