"""Exact checks of the sink construction in shortcuts.tex; not a proof.

Run python3 -I -B sinkcheck.py. Uses the dyadic source package's algebraic
order routines only to get the predicted exceptional set from the initial
basis. The sink operations themselves use integer arithmetic.
"""
from collections import Counter
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src-zip'))
from mutation_acyclic import (ExactOrder, identity, inv_unitri, lin, mat_mul,
                              mutate, perron_vectors, transpose)


def euler(Q):
    I = range(len(Q))
    return [[int(i == j) - max(Q[i][j], 0) for j in I] for i in I]


def check_list(Q, C, B, order=None):
    """Check the ordered Euler form, exchange matrix and column signs."""
    cols = transpose(C)
    I = range(len(C))
    pos = [max(c) > 0 for c in cols]
    G = mat_mul(transpose(C), mat_mul(euler(Q), C))
    assert all(min(c) >= 0 or max(c) <= 0 for c in cols)
    if order is None:
        order = []
        for _ in I:
            sources = (i for i in I if i not in order and
                       all(G[j][i] == 0 for j in I if j != i and j not in order))
            order.append(min(sources, key=lambda i: not pos[i]))
    assert all(G[i][i] == 1 for i in I)
    assert all(G[j][i] - G[i][j] == B[i][j] for j in I for i in I)
    for b, j in enumerate(order):
        for i in order[:b]:
            assert not G[j][i] and pos[i] >= pos[j]
            assert pos[i] != pos[j] or G[i][j] <= 0
    return order


def predicted(Q, C, order):
    # Scale the left eigenrow lambda by its sign so E^{-T}lambda^T > 0.
    data = ExactOrder(Q, range(len(Q)), dominance=False)
    assert data.type == 'wild'
    sign = data.R.sign
    scale = sign(perron_vectors(data)[0][0])
    W = [[row[j] for j in order] for row in C]
    U = mat_mul(transpose(W), mat_mul(euler(Q), W))
    # U^{-T} W^T lambda^T = W^{-1} E^{-T} lambda^T.
    rows = mat_mul(transpose(inv_unitri(U)), transpose(W))
    signs = [scale * sign(lin(row, data.lp)) for row in rows]
    assert all(signs)
    return {i for i, s in zip(order, signs) if s < 0}


def trial(n, rng, counts):
    I = range(n)
    Q = [[0] * n for _ in I]
    for i in I:
        for j in range(i + 1, n):
            a = rng.choice([1, 2, 3]) if j == i + 1 else rng.choice([0, 0, 0, 1, 2])
            Q[i][j], Q[j][i] = a, -a
    if max(map(max, Q)) < 2:
        Q[0][1], Q[1][0] = 2, -2
    C, B = identity(n), Q
    for _ in range(rng.randrange(20)):
        k = rng.randrange(n)
        sig = 1 if max(transpose(C)[k]) > 0 else -1
        C = [[-r[j] if j == k else r[j] + max(sig * B[k][j], 0) * r[k]
              for j in I] for r in C]
        B = mutate(B, k)
        if max(map(max, B)).bit_length() >= 38:
            break
    order = check_list(Q, C, B)
    expected = predicted(Q, C, order)
    seen = set()
    counts['seeds'] += 1
    for rnd in range(100):  # arbitrary test cutoff, not a theoretical bound
        for k in reversed(I):
            assert max(Q[k]) == 0
            cols = transpose(C)
            e = identity(n)[k]
            neg = [-a for a in e]
            if neg in cols:
                a = cols.index(neg)
                assert a in expected and a not in seen
                seen.add(a)
                assert all(C[k][i] == 0 for i in I if i != a)
                order.remove(a)
                order.insert(0, a)
                C[k][a] = 1
                counts['exception'] += 1
            else:
                if e in cols:
                    a = cols.index(e)
                    order.remove(a)
                    order.insert(sum(max(v) > 0 for v in cols) - 1, a)
                    counts['positive simple'] += 1
                else:
                    counts['other'] += 1
                C[k] = [-C[k][j] - sum(Q[k][l] * C[l][j] for l in I) for j in I]
            Q = mutate(Q, k)
            check_list(Q, C, B, order)
        if rnd >= 4 and seen == expected:
            break
    assert seen == expected
    counts['predictions matched'] += 1


if __name__ == '__main__':
    rng = Random(4072)
    counts = Counter()
    for n in range(3, 9):
        for _ in range(80):
            trial(n, rng, counts)
    print(counts)
