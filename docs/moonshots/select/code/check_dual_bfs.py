"""Exhaustive (bounded-depth) check of Lemma D's consequence: for every seed within mutation depth D of an acyclic
B0 (all connected acyclic B0 with n = 3, 4 and weights <= W, topologically labelled), the classes x_k = U0^{-T} g_k
(G = C^{-T}) satisfy -x_k in Delta^+ u {-[P_i]}  (eps = -1, lifts in mod H v H[1])."""
import sys, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
def check(B0, D):
    n = len(B0); U0 = M.companion(B0, tuple(range(n))); S0 = M.sym(U0); U0iT = M.transpose(M.inv_unitri(U0))
    P = [[U0iT[i][j] for i in range(n)] for j in range(n)]
    seen = set(); frontier = [(B0, M.identity(n))]; cnt = 0; bad = 0
    for d in range(D):
        nxt = []
        for B, C in frontier:
            for k in range(n):
                B2, C2 = M.extended_mutate(B, C, k); key = tuple(map(tuple, C2))
                if key in seen: continue
                seen.add(key); nxt.append((B2, C2)); cnt += 1
                G = M.transpose(M.int_inverse(C2))
                for kk in range(n):
                    x = [-sum(U0iT[i][j] * G[j][kk] for j in range(n)) for i in range(n)]   # -x_k
                    ok = (all(v >= 0 for v in x) and M.is_real_root(x, S0)) or any(x == [-v for v in P[j]] for j in range(n))
                    if not ok: bad += 1
        frontier = nxt
    return cnt, bad
tot = 0; totbad = 0; nq = 0
for n, W, D in ((3, 3, 7), (4, 2, 6)):
    for u in itertools.product(range(W + 1), repeat=n * (n - 1) // 2):
        B0 = M.from_upper(u)
        if not M.is_connected(B0): continue
        c, b = check(B0, D); tot += c; totbad += b; nq += 1
    print('n=%d W=%d depth<=%d: quivers %d, seeds %d, failures %d' % (n, W, D, nq, tot, totbad), flush=True)
