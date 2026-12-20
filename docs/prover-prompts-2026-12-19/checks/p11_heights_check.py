# Check of P11-HEIGHTS.md (binary heights): for wild mutation-acyclic connected B and either Perron order g
# (order class whose companion U, U_ij = -b_ij for i before j, has an all-one-sign kernel vector of U + tU^T at
# t = rho or t = 1/rho, rho the dominant Coxeter root), every TLP order has heights d = g + dp with spread <= 1.
# n = 4: exact TLP via tlp_rank4 (p10_alternating); n = 5: depth-limited TLP (a superset of TLP).
import itertools, random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import numpy as np
from tlp_orders import mut, orient, tlp_classes, good
from tlp2 import tlp2_classes
from tlp_conj2 import tp_ok
from p10_check import rand_acyclic
def degrees(B, alpha):
    n = len(B); return {(i, j): (0 if (i, j) in alpha else 1) for i in range(n) for j in range(n) if B[i][j] > 0}
def potentials(B, alpha, g):
    n = len(B); d = degrees(B, alpha); p = {0: 0}; st = [0]
    while st:
        i = st.pop()
        for j in range(n):
            if j in p: continue
            if B[i][j] > 0: p[j] = p[i] + d[(i, j)] - g[(i, j)]; st.append(j)
            elif B[j][i] > 0: p[j] = p[i] - (d[(j, i)] - g[(j, i)]); st.append(j)
    if len(p) < n: return None
    for (i, j) in d:
        if d[(i, j)] - g[(i, j)] != p[j] - p[i]: return None
    return tuple(p[v] for v in range(n))
from p10_alternating import tlp_rank4
from mutation_acyclic import decide
def companion(B, O):
    n = len(B); pos = {v: i for i, v in enumerate(O)}
    return np.array([[1.0 if i == j else (-B[i][j] if pos[i] < pos[j] else 0.0) for j in range(n)] for i in range(n)])
def perron_orders(B, classes):
    U0 = companion(B, classes[0][1]); Phi = -np.linalg.solve(U0, U0.T)
    ev = np.linalg.eigvals(Phi); rho = max(abs(e) for e in ev)
    if rho < 1 + 1e-6: return None, []
    out = []
    for t in (rho, 1 / rho):
        good_cls = []
        for a, O in classes:
            M = companion(B, O) + t * companion(B, O).T
            _, s, vt = np.linalg.svd(M); v = vt[-1]
            if s[-1] > 1e-7 * max(1, s[0]): continue
            if np.all(v > 1e-9) or np.all(v < -1e-9): good_cls.append(a)
        out.append(good_cls)
    return rho, out
if __name__ == '__main__':
    seed, cnt, n, d = map(int, sys.argv[1:5]); rng = random.Random(seed)
    st = {'inputs': 0, 'wild': 0, 'perron_found': 0, 'perron_not_unique': 0, 'tlp_classes': 0, 'checks': 0, 'SPREAD_GT_1': 0}
    while st['inputs'] < cnt:
        B = rand_acyclic(rng, n, wmax=rng.choice([2, 3]))
        for _ in range(rng.randint(0, 6)): B = mut(B, rng.randrange(n))
        if not all(any(B[i][j] for j in range(n)) for i in range(n)): continue
        st['inputs'] += 1
        classes, seen = [], set()
        for O in itertools.permutations(range(n)):
            a = orient(B, O)
            if a in seen or not tp_ok(B, list(O)): continue
            seen.add(a); classes.append((a, O))
        rho, perr = perron_orders(B, classes)
        if rho is None: continue
        st['wild'] += 1
        if n <= 4: T = [a for a, O in classes if tlp_rank4(B, list(O))]
        else: T = list(tlp2_classes(B, d))  # lookahead (NT Def 1.23), a superset of TLP
        st['tlp_classes'] += len(T)
        for gc in perr:
            if len(gc) != 1: st['perron_not_unique'] += 1; print('PERRON count', len(gc), B, flush=True); continue
            st['perron_found'] += 1; g = degrees(B, gc[0])
            if gc[0] not in T: print('PERRON ORDER NOT TLP', B, flush=True)
            for a in T:
                p = potentials(B, a, g); st['checks'] += 1
                if p is None or max(p) - min(p) > 1: st['SPREAD_GT_1'] += 1; print('SPREAD', B, sorted(a), p, flush=True)
    print(seed, n, d, st)
