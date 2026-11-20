"""Numerical test of the 'if' direction of the axiom speyerThomas (ST Thm 1.4) as stated in Lean:
every n-tuple of real roots (entries <= K) satisfying conditions (1)-(3) should be the c-vector set
of some seed of Q. Seeds are found by breadth-first search over mutation sequences."""
import itertools, sys
sys.path.insert(0, '.')
from check_lemmas import seed_mutate, euler, coxeter, refl, is_root
import numpy as np

def candidates(Q, K):
    n = len(Q)
    U0 = euler(Q); A = U0 + U0.T; Phi = coxeter(U0)
    roots = [v for v in itertools.product(range(-K, K + 1), repeat=n) if is_root(A, v)]
    out = set()
    for S in itertools.combinations(roots, n):
        pos = [min(v) >= 0 for v in S]
        if any(pos[a] == pos[b] and np.array(S[a]).dot(A).dot(np.array(S[b])) > 0
               for a in range(n) for b in range(a + 1, n)):
            continue
        for perm in itertools.permutations(range(n)):
            xs = [S[a] for a in perm]
            ps = [min(v) >= 0 for v in xs]
            if ps != sorted(ps, reverse=True): continue
            P = np.eye(n, dtype=int).astype(object)
            for v in xs: P = P.dot(refl(A, v))
            if (P == Phi).all():
                out.add(frozenset(S)); break
    return out

def seed_sets(Q, depth, K):
    n = len(Q)
    start = (tuple(map(tuple, Q)), tuple(tuple(int(i == j) for j in range(n)) for i in range(n)))
    seen = {start}; frontier = [start]; found = set()
    for _ in range(depth):
        new = []
        for B, C in frontier:
            cv = frozenset(tuple(C[i][a] for i in range(n)) for a in range(n))
            if all(abs(x) <= K for v in cv for x in v): found.add(cv)
            for k in range(n):
                B2, C2 = seed_mutate([list(r) for r in B], [list(r) for r in C], k)
                st = (tuple(map(tuple, B2)), tuple(map(tuple, C2)))
                if st not in seen and max(abs(x) for r in C2 for x in r) <= 4 * K:
                    seen.add(st); new.append(st)
        frontier = new
    for B, C in frontier:
        cv = frozenset(tuple(C[i][a] for i in range(n)) for a in range(n))
        if all(abs(x) <= K for v in cv for x in v): found.add(cv)
    return found

tests = {
    "A3":            [[0, 1, 0], [-1, 0, 1], [0, -1, 0]],
    "affine A~2":    [[0, 1, 1], [-1, 0, 1], [-1, -1, 0]],
    "wild (2,2)":    [[0, 2, 0], [-2, 0, 2], [0, -2, 0]],
    "wild (3,1,1)":  [[0, 3, 1], [-3, 0, 1], [-1, -1, 0]],
    "A4":            [[0, 1, 0, 0], [-1, 0, 1, 0], [0, -1, 0, 1], [0, 0, -1, 0]],
    "wild rank 4":   [[0, 2, 0, 1], [-2, 0, 1, 0], [0, -1, 0, 1], [-1, 0, -1, 0]],
}
K = 3
for name, Q in tests.items():
    cand = candidates(Q, K if len(Q) == 3 else 2)
    seeds = seed_sets(Q, 16 if len(Q) == 3 else 12, K if len(Q) == 3 else 2)
    print(f"{name:14s} candidate sets {len(cand):5d}  found as seeds {len(cand & seeds):5d}  "
          f"seed sets violating conditions {len(seeds - cand)}", flush=True)
