# Finite check of the local identity behind FST Prop 4.8 in the dart model (SURF blueprint, M2).
# positions 0=e1,1=x1,2=y1,3=e2,4=x2,5=y2
import itertools
old_s={0:1,1:2,2:0,3:4,4:5,5:3}
new_s={0:2,2:4,4:0,3:5,5:1,1:3}
old_tris=[(0,1,2),(3,4,5)]; new_tris=[(0,2,4),(3,5,1)]
sides=[1,2,4,5]
def matchings():
    pairs=[(1,2),(1,4),(1,5),(2,4),(2,5),(4,5)]
    res=[[]]
    for p in pairs: res.append([p])
    for p,q in itertools.combinations(pairs,2):
        if not set(p)&set(q): res.append([p,q])
    return res
def L(tris,s,sf,pa,pb):
    tot=0
    for i,t in enumerate(tris):
        if sf[i]: continue
        for u in t:
            tot+=pa[u]*pb[s[u]]-pb[u]*pa[s[u]]
    return tot
def pos(x): return max(x,0)
def corr(x,y): return pos(x)*pos(y)-pos(-x)*pos(-y)
def ind(S): return [1 if u in S else 0 for u in range(6)]
bad=0; total=0
for P in matchings():
    glued=set(frozenset(p) for p in P)
    g=lambda a,b: frozenset((a,b)) in glued
    sf_old=[g(1,2),g(4,5)]; sf_new=[g(2,4),g(5,1)]
    blocks=[set(p) for p in P]+[{s} for s in sides if not any(s in p for p in P)]
    kinds=[('none',ind(set()),ind(set()))]
    for bl in blocks: kinds.append(('side'+str(sorted(bl)),ind(bl),ind(bl)))
    if g(1,2): kinds.append(('old1',ind({0,3}),ind({1,2})))
    if g(4,5): kinds.append(('old2',ind({0,3}),ind({4,5})))
    if g(2,4): kinds.append(('new1',ind({2,4}),ind({0,3})))
    if g(5,1): kinds.append(('new2',ind({1,5}),ind({0,3})))
    pk=ind({0,3})
    for (na,pa,qa) in kinds:
        # identity 2
        total+=1
        lhs=L(new_tris,new_s,sf_new,pk,qa); rhs=-L(old_tris,old_s,sf_old,pk,pa)
        if lhs!=rhs: bad+=1; print('row k fail',P,na,lhs,rhs)
        for (nb,pb,qb) in kinds:
            total+=1
            lhs=L(new_tris,new_s,sf_new,qa,qb)-L(old_tris,old_s,sf_old,pa,pb)
            rhs=corr(L(old_tris,old_s,sf_old,pa,pk),L(old_tris,old_s,sf_old,pk,pb))
            if lhs!=rhs: bad+=1; print('fail',P,na,nb,lhs,rhs)
print('total',total,'bad',bad)
