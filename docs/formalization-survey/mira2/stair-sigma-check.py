# Check design of sigma: E0 -> smooth words. Ordinals as tuples of exponents (nonincreasing), each exponent an ordinal.
import itertools, functools, sys
K=int(sys.argv[1])
def cmp(a,b):
    for x,y in zip(a,b):
        c=cmp(x,y)
        if c: return c
    return (len(a)>len(b))-(len(a)<len(b))
def cost(W): return sum(w+1 for w in W)
@functools.lru_cache(None)
def sigma(a):
    if not a: return ()
    if a[0]==(): return (0,)*len(a)
    out=list(blk(a[0]))
    for e in a[1:]: out+= [0]+list(blk(e))
    return tuple(out)
@functools.lru_cache(None)
def blk(e):
    s=sigma(e)
    up=[x+1 for x in s]
    if s and s[0]==1: up=[1]+up
    return tuple(up)
# enumerate ordinals with sigma cost <= K
@functools.lru_cache(None)
def ords(k):  # all ordinals with cost(sigma) <= k
    res={()}
    # exponents candidates
    exps=sorted([e for e in (ords(k-1) if k>0 else set())], key=functools.cmp_to_key(cmp), reverse=True)
    def rec(prefix, maxe_idx, c):
        for i in range(maxe_idx, len(exps)):
            a=prefix+(exps[i],)
            s=sigma(a)
            if cost(s)<=k:
                res.add(a); rec(a,i,c)
    rec((),0,0)
    return frozenset(res)
O=sorted(ords(K), key=functools.cmp_to_key(cmp))
S=[sigma(a) for a in O]
print("count",len(O))
# 1 monotone
mono=all(S[i]<S[i+1] for i in range(len(S)-1))  # python tuple order = lex with prefix smaller
print("strictly monotone:",mono)
SF=set(S)
# 2 prefix & lowering closure (within cost K: prefixes have smaller cost)
bad=0
for W in S:
    for j in range(len(W)+1):
        if W[:j] not in SF: bad+=1
    if W and W[-1]>0:
        for d in range(W[-1]):
            if W[:-1]+(d,) not in SF: bad+=1
print("closure failures",bad)
def stair(r):
    W=[]; budget=r; i=1
    while budget>0:
        if i+1<=budget: W.append(i); budget-=i+1; i+=1
        else: W.append(budget-1); budget=0
    return tuple(W)
def cutn(Y,n):
    c=Y[-1]; Ym=list(Y[:-1])+[c-1]
    p=-1
    for i in range(len(Y)-2,-1,-1):
        if Y[i]<c: p=i; break
    B=Ym[p+1:]; out=[]; r=n+1; i=0
    while r>0:
        d=B[i%len(B)]
        if d+1<=r: out.append(d); r-=d+1
        else: out.append(r-1); r=0
        i+=1
    return tuple(Ym+out)
# 3 greedy
gbad=0; checked=0
for Y in S:
    if not Y or Y[-1]==0: continue
    for n in range(1,6):
        if cost(Y)+n>K: break
        C=cutn(Y,n)
        cands=[V for V in S if V<Y and cost(V)<=cost(Y)+n]
        best=max(cands) if cands else None
        checked+=1
        if C!=best: gbad+=1; print("greedy fail",Y,n,C,best) if gbad<5 else None
print("greedy checked",checked,"fail",gbad)
print("stairs in SF:", all(stair(r) in SF for r in range(1,K+1)))
