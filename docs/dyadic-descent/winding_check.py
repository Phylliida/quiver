"""Exact sanity check of `winding_order` (DYAD3; run with `python3 -I winding_check.py`).

For random small connected skew-symmetric B, Lambda(B) is computed by brute force over all linear orders and all
chordless cycles; we check: Lambda(B) != {} => winding_order(B) is an order of Lambda(B) (the Lean theorem
`windingOK`), and report how often Lambda(B) is empty. Evidence only; the proof is the Lean development.
"""
import os
import random
import sys
from itertools import permutations

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'src-zip'))
import mutation_acyclic as ma  # noqa: E402


def chordless_cycles(B):
    n = len(B)
    out = []
    for k in range(3, n + 1):
        for cyc in permutations(range(n), k):
            if cyc[0] != min(cyc) or cyc[1] > cyc[-1]:
                continue
            if not all(B[cyc[i]][cyc[(i + 1) % k]] for i in range(k)):
                continue
            if any(B[cyc[i]][cyc[j]] for i in range(k) for j in range(i + 2, k) if (i, j) != (0, k - 1)):
                continue
            out.append(cyc)
    return out


def in_lambda(B, order, cycles):
    pos = {v: i for i, v in enumerate(order)}
    for cyc in cycles:
        k = len(cyc)
        st = [(cyc[i], cyc[(i + 1) % k]) for i in range(k)]
        w = sum((B[a][b] > 0 and pos[b] < pos[a]) - (B[a][b] < 0 and pos[a] < pos[b]) for a, b in st)
        t = 1 if all(B[a][b] > 0 for a, b in st) else -1 if all(B[a][b] < 0 for a, b in st) else 0
        if w != t:
            return False
    return True


def main(trials=400, seed=1):
    rng = random.Random(seed)
    stats = {'nonempty': 0, 'empty': 0}
    for _ in range(trials):
        n = rng.randint(2, 6)
        B = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.6:
                    x = rng.choice([-2, -1, 1, 2])
                    B[i][j], B[j][i] = x, -x
        if not ma.is_connected(B):
            continue
        cycles = chordless_cycles(B)
        lam = any(in_lambda(B, o, cycles) for o in permutations(range(n)))
        res = ma.winding_order(B)
        if lam:
            stats['nonempty'] += 1
            assert res is not None and in_lambda(B, res, cycles), (B, res)
        else:
            stats['empty'] += 1
            assert res is None or not in_lambda(B, res, cycles), (B, res)
    print('ok', stats)


if __name__ == '__main__':
    main()
