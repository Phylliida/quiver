"""E19a: convention check for C-matrices of acyclic rank-n quivers.
For random mutation sequences from an acyclic Q0 (principal coefficients) verify
  (1) B_t = C^T B_0 C,
  (2) G = C^T U_0 C is unitriangular in some order pi, with G[i][j] = -b'_ij above the diagonal,
  (3) sign conditions of a 2-term simple-minded collection: same-sign columns i<j: G_ij <= 0; (+ before -): G_ij = 0.
Tries both U_0 and U_0^T."""
import sys, random, itertools

def mat_from_tuple(q, n):
    B = [[0]*n for _ in range(n)]
    p = 0
    for i in range(n):
        for j in range(i+1, n):
            B[i][j] = q[p]; B[j][i] = -q[p]; p += 1
    return B

def mutate_ext(B, C, k):
    n = len(B)
    B2 = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == k or j == k:
                B2[i][j] = -B[i][j]
            else:
                a, b = B[i][k], B[k][j]
                B2[i][j] = B[i][j] + (a*b if (a > 0 and b > 0) else (-a*b if (a < 0 and b < 0) else 0))
    C2 = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if j == k:
                C2[i][j] = -C[i][j]
            else:
                a, b = C[i][k], B[k][j]
                C2[i][j] = C[i][j] + (a*b if (a > 0 and b > 0) else (-a*b if (a < 0 and b < 0) else 0))
    return B2, C2

def mul(A, B):
    n, m, l = len(A), len(B), len(B[0])
    return [[sum(A[i][k]*B[k][j] for k in range(m)) for j in range(l)] for i in range(n)]
def tr(A): return [list(r) for r in zip(*A)]

def topo_order(G):
    """order pi with G[pi_i][pi_j] = 0 for i>j, if it exists (G off-diagonal support acyclic)."""
    n = len(G); rem = set(range(n)); order = []
    while rem:
        # first element: no nonzero G[x][v] from remaining x != v  (column v has zeros below)
        c = [v for v in rem if all(G[x][v] == 0 for x in rem if x != v)]
        if not c: return None
        v = min(c); order.append(v); rem.discard(v)
    return order

def check(q0, n, steps, trials, seed=1):
    rnd = random.Random(seed)
    B0 = mat_from_tuple(q0, n)
    U0 = [[(1 if i == j else (-B0[i][j] if i < j else 0)) for j in range(n)] for i in range(n)]
    assert all(B0[i][j] >= 0 for i in range(n) for j in range(i+1, n)), "need topological labelling"
    stats = {'B=CtBC': 0, 'U': 0, 'UT': 0, 'signsU': 0, 'signsUT': 0, 'tot': 0}
    for t in range(trials):
        B = [r[:] for r in B0]; C = [[int(i == j) for j in range(n)] for i in range(n)]
        last = -1
        for s in range(steps):
            k = rnd.choice([x for x in range(n) if x != last]); last = k
            B, C = mutate_ext(B, C, k)
            stats['tot'] += 1
            if mul(mul(tr(C), B0), C) == B: stats['B=CtBC'] += 1
            for name, UU in (('U', U0), ('UT', tr(U0))):
                G = mul(mul(tr(C), UU), C)
                if any(G[i][i] != 1 for i in range(n)): continue
                pi = topo_order(G)
                if pi is None: continue
                stats[name] += 1
                sg = [1 if all(C[i][j] >= 0 for i in range(n)) else (-1 if all(C[i][j] <= 0 for i in range(n)) else 0) for j in range(n)]
                ok = all(s != 0 for s in sg)
                for a in range(n):
                    for b in range(a+1, n):
                        i, j = pi[a], pi[b]
                        if sg[i] == sg[j] and G[i][j] > 0: ok = False
                        if sg[i] == 1 and sg[j] == -1 and G[i][j] != 0: ok = False
                if ok: stats['signs'+name] += 1
    return stats

if __name__ == '__main__':
    tests = [((1,1,1,1,1,1),4), ((2,1,1,1,1,2),4), ((2,2,2,2,2,2),4), ((0,0,3,5,0,5),4), ((1,2,3,1,2,1),4), ((2,0,3,1,0,2),4),
             ((2,3,2),3), ((1,1,1),3), ((1,2,0,1,1, 2,0,1, 1,3),5)]
    for q0, n in tests:
        print(q0, check(q0, n, 12, 200))
