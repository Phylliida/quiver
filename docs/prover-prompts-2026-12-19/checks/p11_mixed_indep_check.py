# Coordinator's independent check (2026-12-20) of the mixed example: generic End over GF(1000003).
# For the quiver a->b (m arrows), b->c, d->c: test candidates x (q=1, x_a,x_d>=1) by computing dim End of a random
# representation over GF(p). x is an exceptional dimension iff q(x)=1 and generic End is 1-dimensional.
import random
from itertools import product
P = 1000003
def rank_mod(rows, ncols):
    rows = [r[:] for r in rows]; r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] % P), None)
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], P - 2, P)
        rows[r] = [v * inv % P for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % P:
                f = rows[i][c]; rows[i] = [(vi - f * vr) % P for vi, vr in zip(rows[i], rows[r])]
        r += 1
    return r
def dim_end(x, arrows, rng):
    n = len(x)
    mats = [(t, h, [[rng.randrange(P) for _ in range(x[t])] for _ in range(x[h])]) for t, h in arrows]
    # unknown phi_v: x_v*x_v entries; index offsets
    off = [0]*n; s = 0
    for v in range(n): off[v] = s; s += x[v]*x[v]
    rows = []
    for t, h, A in mats:  # phi_h A - A phi_t = 0, entries (i,j), i<x_h, j<x_t
        for i in range(x[h]):
            for j in range(x[t]):
                row = [0]*s
                for l in range(x[h]): row[off[h] + i*x[h] + l] += A[l][j]
                for l in range(x[t]): row[off[t] + l*x[t] + j] -= A[i][l]
                rows.append([v % P for v in row])
    return s - (rank_mod(rows, s) if rows else 0)
def q(x, m):
    a, b, c, d = x
    return a*a + b*b + c*c + d*d - m*a*b - b*c - d*c
if __name__ == "__main__":
    rng = random.Random(1)
    for m in range(2, 8):
        arrows = [(0, 1)]*m + [(1, 2), (3, 2)]
        k = (m, 1, 1, 1)
        print('m', m, 'k', k, 'End(k)', dim_end(k, arrows, rng))
        tot = sum(k)
        for x in product(range(tot), repeat=4):
            if x[0] >= 1 and x[3] >= 1 and sum(x) < tot and q(x, m) == 1:
                print('   candidate', x, 'End', dim_end(x, arrows, rng))
