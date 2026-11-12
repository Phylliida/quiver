"""Own-code check for the Fomin–Neville 4-vertex pair: forkless parts are finite, disjoint (=> mutation-inequivalent),
and consist of complete vortex-free quivers with a proper cyclic order (=> totally proper by their Thm th:completeVF)."""
import sys, itertools
sys.path.insert(0, 'src')
from qm import *
from coq import proper_orders
n = 4
B1 = [[0,-2,-18,21],[2,0,-13,-9],[18,13,0,-6],[-21,9,6,0]]
B2 = [[0,-2,-9,23],[2,0,-15,-10],[9,15,0,-6],[-23,10,6,0]]

def has_cycle3(M, vs):
    a, b, c = vs
    return (M[a][b] > 0 and M[b][c] > 0 and M[c][a] > 0) or (M[b][a] > 0 and M[c][b] > 0 and M[a][c] > 0)
def vortex(q):
    M = mat(q, n)
    for v in range(n):
        others = [u for u in range(n) if u != v]
        src = all(M[v][u] > 0 for u in others); snk = all(M[u][v] > 0 for u in others)
        if (src or snk) and has_cycle3(M, others): return True
    return False
def proper_mut_order(q, perm, j):
    """new cyclic order after proper mutation at j: move j clockwise past Out(j), not passing In(j)."""
    M = mat(q, n)
    i = perm.index(j)
    rot = list(perm[i + 1:] + perm[:i])          # clockwise from j, excluding j
    k = 0
    while k < len(rot) and M[j][rot[k]] > 0: k += 1   # out-neighbours come first if j proper
    new = rot[:k] + [j] + rot[k:]
    z = new.index(0)
    return tuple(new[z:] + new[:z])
def forkless(q0, limit=100000):
    seen = {q0}; st = [q0]; nforks = 0; edges = 0
    while st:
        q = st.pop()
        for k in range(n):
            r = mutate(q, k, n)
            if fork_points(r, n):
                nforks += 1
                assert k in fork_points(r, n)
                continue
            edges += 1
            if r not in seen:
                seen.add(r); st.append(r)
                if len(seen) > limit: raise RuntimeError("forkless part too big")
    return seen, nforks
res = []
for name, B in (("Q1", B1), ("Q2", B2)):
    q0 = from_mat(B)
    assert not fork_points(q0, n)
    S, nf = forkless(q0)
    can = {canon(q, n) for q in S}
    ok_complete = all(all(x != 0 for x in q) for q in S)
    ok_abund = all(all(abs(x) >= 2 for x in q) for q in S)
    ok_vf = not any(vortex(q) for q in S)
    po = {q: proper_orders(q, n) for q in S}
    ok_po = all(len(po[q]) == 1 for q in S)
    # transport: proper mutation at j maps the proper order of q to the proper order of mu_j(q) (within forkless part)
    ok_tr = True
    for q in S:
        for j in range(n):
            r = mutate(q, j, n)
            new = proper_mut_order(q, po[q][0], j)
            pr = po[r] if r in S else proper_orders(r, n)
            if new not in pr: ok_tr = False
    print(name, "labelled non-forks:", len(S), " unlabelled:", len(can), " fork neighbours:", nf,
          " complete:", ok_complete, " abundant:", ok_abund, " vortex-free:", ok_vf, " unique proper order each:", ok_po, " transport ok:", ok_tr)
    print("   proper cyclic order of", name, "(0-based, convention b_ij>0 <=> i->j):", po[q0], " unlabelled reps:", sorted(can))
    res.append(can)
print("forkless parts disjoint (=> Q1, Q2 mutation-inequivalent):", res[0].isdisjoint(res[1]))
# also the opposite quiver (in case one wants 'up to opposites')
opp = {canon(tuple(-x for x in q), n) for q in res[1]}
print("Q1 forkless part disjoint from opposite of Q2's:", res[0].isdisjoint(opp))
