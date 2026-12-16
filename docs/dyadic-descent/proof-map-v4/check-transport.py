"""Exact tests for the V3 transport law. No floating point or calls to a YES/NO verifier.
Compare direct Laurent recovery at each end to a change of basis predicted before mutating.
"""
import sys, random
from collections import Counter
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'manuscript/v4'))
import laurent as la
m=la.ma
mm=m.mat_mul; tr=m.transpose

def skew(U):return [[a-b for a,b in zip(i,j)]for i,j in zip(tr(U),U)]
def pull(U,V):return mm(tr(V),mm(U,V))
def reorder(U,p):return [[U[i][j] for j in p]for i in p]
def select(B,root=0):
    n=len(B);k=la.cochain(B,root);s=la.evaluate(B,k,1);log={};od=la.select(B,k,s,log)
    assert od is not None,(B,log)
    H=od.U; order=list(od.order); sg=[od.R.sign(pol) for pol in od.lp]
    assert m.st_ok(H,sg)!=m.st_ok(H,[-a for a in sg])
    if not m.st_ok(H,sg):sg=[-x for x in sg]
    indices=[order.index(j) for j in range(n)]
    U=reorder(H,indices);eps=[sg[i] for i in indices];assert skew(U)==B
    return U,eps,order,od

def row_times(row,A):
    v=[]
    for col in tr(A):
        z=[0]
        for j,c in enumerate(col):z=m.padd(z,m.pscale(row[j],c))
        v.append(z)
    return v

def signrow(row,R):return [R.sign(p) for p in row]

def reserve_order(B,p,k,sg):
    # For a negative pivot reverse both the order and the arrows. The same
    # predecessor-closure construction is then usable for either direction.
    p=p[:] if sg>0 else p[::-1];i=p.index(k);suffix=p[i+1:]
    take={j for j in range(len(p)) if sg*B[k][j]>0}
    assert take<=set(suffix)
    for a in reversed(suffix):
        if any(B[a][b] and b in take for b in suffix[suffix.index(a)+1:]):take.add(a)
    assert all(sg*B[k][a]>=0 for a in take)
    front=[x for x in suffix if x in take];new=p[:i]+front+[k]+[x for x in suffix if x not in take]
    for a in suffix:
        for b in suffix:
            if B[a][b] and p.index(a)<p.index(b):assert new.index(a)<new.index(b)
    counts['paths through a nonneighbor']+=int(any(B[k][a]==0 for a in take))
    counts['wiggle before move']+=int(front!=suffix[:len(front)])
    return new if sg>0 else new[::-1]

def checkword(E,word,trace=False):
    n=len(E);B=skew(E);U,signs,order,od=select(B);assert U==E
    # For an acyclic input a may be either orientation of the supplied eigenrow.
    # Recover the sign by testing the positive vector a E^-1.
    base=row_times(od.lp,m.inv_unitri(od.U));assert len(set(signrow(base,od.R)))==1
    eps=signrow(base,od.R)[0];inv=[order.index(i)for i in range(n)]
    a=[m.pscale(od.lp[j],eps) for j in inv]
    assert signrow(a,od.R)==signs
    H=m.coxeter(E);V=m.identity(n);D=m.identity(n);z=row_times(a,m.inv_unitri(E))
    original=B
    updates=[]
    for k in word:
        sg=signs[k];T=m.identity(n);T[k]=[-1 if j==k else max(sg*B[k][j],0) for j in range(n)]
        after=reserve_order(B,order,k,sg)
        nxt=m.mutate(B,k);NU,ns,no,fresh=select(nxt,(k+1)%n)
        assert mm(T,T)==m.identity(n) and pull(U,T)==NU and fresh.f==od.f
        assert m.companion(nxt,after)==reorder(NU,after)
        assert m.st_ok(reorder(NU,after),[ns[i] for i in after])
        z=row_times(z,tr(T));assert signrow(z,od.R)==[1]*n
        V=mm(V,T);assert pull(E,V)==NU
        lam=row_times(a,V);assert signrow(lam,od.R)==ns
        assert all(od.R.sign(m.psub(x,y))==0 for x,y in zip(row_times(z,NU),lam))
        if trace: print('k',k+1,'epsilon',sg,'old signs',signs,'row',T[k],'new U',NU,'new signs',ns,'order',[x+1 for x in no])
        _,D=m.extended_mutate(B,D,k)
        counts['unshifted mismatch']+=int(pull(E,D)!=NU)
        counts['positive' if sg>0 else 'negative']+=1
        updates.append((V,ns));B,U,signs,order=nxt,NU,ns,no
    # Check actual principal-coefficient updates starting at a common power.
    P=m.identity(n)
    for h in range(300):
        lists=[(m.identity(n),signrow(a,od.R)),*updates]
        if all(all(all(s*x>=0 for x in col)for col,s in zip(tr(mm(P,V0)),sgs))for V0,sgs in lists):break
        P=mm(H,P)
    else:raise AssertionError('test exponent inadequate')
    for r in range(2):
        C=P;X=original
        for k,(V0,_) in zip(word,updates):
            X,C=m.extended_mutate(X,C,k);assert C==mm(P,V0)
        P=mm(H,P)
    counts['words']+=1;counts['largest test shift']=max(counts['largest test shift'],h)

def run():
    rng=random.Random(329)
    checkword([[1,-2,0],[0,1,-2],[0,0,1]],[2,1,0,2],True)
    for n in range(2,9):
        for _ in range(18):
            E=m.identity(n);E[0][1]=-3
            for j in range(2,n):
                E[rng.randrange(j)][j]=-rng.choice([1,1,2,3]);
                for i in range(j):
                    if not E[i][j] and rng.random()<0.32:E[i][j]=-rng.choice([1,1,2])
            B=skew(E);word=[]
            for i in range(8):
                choices=[k for k in range(n) if not word or word[-1]!=k];rng.shuffle(choices)
                for k in choices:
                    Y=m.mutate(B,k)
                    if max(abs(x) for r in Y for x in r)<20000:word.append(k);B=Y;break
                else:break
            checkword(E,word)
    print(counts)
counts=Counter()
if __name__=='__main__':run()
