#!/usr/bin/env python3
"""Small exact utilities for skew-symmetric integer matrices (quivers)."""
from fractions import Fraction as Fr


def mutate(B, k):
    n = len(B)
    return [[-B[i][j] if k in (i, j) else
             B[i][j] + max(B[i][k], 0) * max(B[k][j], 0) - max(-B[i][k], 0) * max(-B[k][j], 0)
             for j in range(n)] for i in range(n)]


def mutate_seq(B, ks):
    for k in ks:
        B = mutate(B, k)
    return B


def relabel(B, perm):
    """(relabel perm B)_{ij} = B_{perm[i], perm[j]} (Lean: relabel sigma B = B.submatrix sigma sigma)."""
    n = len(B)
    return [[B[perm[i]][perm[j]] for j in range(n)] for i in range(n)]


def neg(B):
    return [[-x for x in r] for r in B]


def is_skew(B):
    n = len(B)
    return all(B[i][j] == -B[j][i] for i in range(n) for j in range(n))


def is_acyclic(B):
    n = len(B); indeg = [sum(1 for i in range(n) if B[i][j] > 0) for j in range(n)]
    order = []; avail = [j for j in range(n) if indeg[j] == 0]
    while avail:
        v = avail.pop(); order.append(v)
        for j in range(n):
            if B[v][j] > 0:
                indeg[j] -= 1
                if indeg[j] == 0:
                    avail.append(j)
    return len(order) == n, order


def isomorphism(B1, B2, col1=None, col2=None):
    """A permutation p with B2[i][j] == B1[p[i]][p[j]] for all i, j (and col1[p[i]] == col2[i]), or None."""
    n = len(B1)
    if n != len(B2):
        return None
    if col1 is None:
        col1 = [0] * n
    if col2 is None:
        col2 = [0] * n
    def inv(B, col, i):
        return (col[i], tuple(sorted(B[i][j] for j in range(n) if j != i)))
    i1 = [inv(B1, col1, i) for i in range(n)]
    i2 = [inv(B2, col2, i) for i in range(n)]
    if sorted(i1) != sorted(i2):
        return None
    # refine by neighbour invariants
    def refine(B, base):
        lab = base[:]
        for _ in range(3):
            lab = [(lab[i], tuple(sorted((B[i][j], lab[j]) for j in range(n) if B[i][j] != 0))) for i in range(n)]
        return lab
    r1, r2 = refine(B1, i1), refine(B2, i2)
    if sorted(map(repr, r1)) != sorted(map(repr, r2)):
        return None
    cand = [[a for a in range(n) if repr(r1[a]) == repr(r2[i])] for i in range(n)]
    orderi = sorted(range(n), key=lambda i: len(cand[i]))
    p = [None] * n; used = [False] * n
    def bt(t):
        if t == n:
            return True
        i = orderi[t]
        for a in cand[i]:
            if used[a]:
                continue
            ok = True
            for s in range(t):
                j = orderi[s]
                if B2[i][j] != B1[a][p[j]]:
                    ok = False; break
            if ok:
                p[i] = a; used[a] = True
                if bt(t + 1):
                    return True
                used[a] = False; p[i] = None
        return False
    return p if bt(0) else None


def rank(M):
    A = [[Fr(x) for x in r] for r in M]
    n = len(A); m = len(A[0]) if n else 0; rk = 0
    for c in range(m):
        p = next((i for i in range(rk, n) if A[i][c] != 0), None)
        if p is None:
            continue
        A[rk], A[p] = A[p], A[rk]
        for i in range(n):
            if i != rk and A[i][c] != 0:
                f = A[i][c] / A[rk][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[rk])]
        rk += 1
    return rk


def det(M):
    A = [[Fr(x) for x in r] for r in M]; n = len(A); d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return 0
        if p != c:
            A[c], A[p] = A[p], A[c]; d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            if A[r][c] != 0:
                f = A[r][c] / A[c][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return int(d)


def smith_invariants(M):
    """Invariant factors of an integer matrix (diagonal of the Smith normal form, nonzero ones) and its rank."""
    A = [list(map(int, r)) for r in M]
    n = len(A); m = len(A[0]) if n else 0
    diag = []
    r0 = 0
    for c0 in range(min(n, m)):
        # find nonzero pivot with minimal abs value in the submatrix
        while True:
            piv = None
            for i in range(r0, n):
                for j in range(c0, m):
                    if A[i][j] != 0 and (piv is None or abs(A[i][j]) < abs(A[piv[0]][piv[1]])):
                        piv = (i, j)
            if piv is None:
                return diag
            i, j = piv
            A[r0], A[i] = A[i], A[r0]
            for row in A:
                row[c0], row[j] = row[j], row[c0]
            p = A[r0][c0]
            done = True
            for i in range(r0 + 1, n):
                q = A[i][c0] // p
                if q:
                    A[i] = [x - q * y for x, y in zip(A[i], A[r0])]
                if A[i][c0] != 0:
                    done = False
            for j in range(c0 + 1, m):
                q = A[r0][j] // p
                if q:
                    for row in A:
                        row[j] -= q * row[c0]
                if A[r0][j] != 0:
                    done = False
            if done:
                # divisibility condition
                bad = None
                for i in range(r0 + 1, n):
                    for j in range(c0 + 1, m):
                        if A[i][j] % p != 0:
                            bad = i
                            break
                    if bad is not None:
                        break
                if bad is not None:
                    A[r0] = [x + y for x, y in zip(A[r0], A[bad])]
                    continue
                diag.append(abs(p))
                r0 += 1
                break
    return diag


def cartan_det(B):
    n = len(B)
    C = [[2 if i == j else -abs(B[i][j]) for j in range(n)] for i in range(n)]
    return det(C)
