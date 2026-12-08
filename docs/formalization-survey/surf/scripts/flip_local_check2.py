# Coarser finite model: traces are ∅, K={0,3}, or any 1- or 2-subset of sides {1,2,4,5};
# pattern enters only through the 4 self-folded flags b12,b45 (old) and b24,b15 (new).
import itertools
old_s={0:1,1:2,2:0,3:4,4:5,5:3}
new_s={0:2,1:3,2:4,3:5,4:0,5:1}
def pos(x): return max(x,0)
def corr(x,y): return pos(x)*pos(y)-pos(-x)*pos(-y)
def L(s,sf,P,Q):
    ind=lambda S,u: 1 if u in S else 0
    return sum(0 if sf[u] else ind(P,u)*ind(Q,s[u])-ind(Q,u)*ind(P,s[u]) for u in range(6))
K=frozenset({0,3}); sides=[1,2,4,5]
traces=[frozenset(),K]+[frozenset({s}) for s in sides]+[frozenset(c) for c in itertools.combinations(sides,2)]
bad=0;tot=0
for b12,b45,b24,b15 in itertools.product([0,1],repeat=4):
    # consistency: a side is glued to at most one other side
    if (b12 and (b24 or b15)) or (b45 and (b24 or b15)): continue
    sfo={0:b12,1:b12,2:b12,3:b45,4:b45,5:b45}
    sfn={0:b24,2:b24,4:b24,1:b15,3:b15,5:b15}
    sfpairs=set()
    if b12: sfpairs.add(frozenset({1,2}))
    if b45: sfpairs.add(frozenset({4,5}))
    if b24: sfpairs.add(frozenset({2,4}))
    if b15: sfpairs.add(frozenset({1,5}))
    kinds=[]
    for P in traces:
        if P!=K and P not in sfpairs: kinds.append((P,P))
    if b12: kinds.append((K,frozenset({1,2})))
    if b45: kinds.append((K,frozenset({4,5})))
    if b24: kinds.append((frozenset({2,4}),K))
    if b15: kinds.append((frozenset({1,5}),K))
    for (pa,qa) in kinds:
        tot+=1
        if L(new_s,sfn,K,qa)!=-L(old_s,sfo,K,pa): bad+=1; print('rowk',b12,b45,b24,b15,set(pa),set(qa))
        if L(new_s,sfn,qa,K)!=-L(old_s,sfo,pa,K): bad+=1; print('colk',b12,b45,b24,b15,set(pa),set(qa))
        for (pb,qb) in kinds:
            tot+=1
            lhs=L(new_s,sfn,qa,qb)-L(old_s,sfo,pa,pb)
            rhs=corr(L(old_s,sfo,pa,K),L(old_s,sfo,K,pb))
            if lhs!=rhs:
                bad+=1
                if bad<15: print('fail',b12,b45,b24,b15,set(pa),set(qa),set(pb),set(qb),lhs,rhs)
print('tot',tot,'bad',bad)
