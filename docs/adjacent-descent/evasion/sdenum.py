"""Semidefinite blocks from root tuples: A_ij = (v_i, v_j) with v_i roots (up to sign) of a root lattice L.
Keeps G (= upper part of A + I) with rank A = rank L = r, corank k - r >= 2, and reports
  per: smallest p in (1..12) with c_G^p = I (None if not periodic),
  PR: rank of P cap R (P = Im(1 - c_G), R = ker A),
  zero: some e_i in P_Q (then psi(e_i) = 0 when P is in V: non-generic),
  tri: rank-1 triple among the basis vectors.
usage: sdenum.py k L  (L like A3, D4, A2+A1, A1+A1+A1)"""
import sys, itertools
from fractions import Fraction
import sympy

def roots(name):
    t, r = name[0], int(name[1:])
    out = []
    if t == 'A':
        for i in range(r + 1):
            for j in range(i + 1, r + 1):
                v = [0] * (r + 1); v[i] = 1; v[j] = -1; out.append(tuple(v))
    elif t == 'D':
        for i in range(r):
            for j in range(i + 1, r):
                for s in (1, -1):
                    v = [0] * r; v[i] = 1; v[j] = s; out.append(tuple(v))
    elif t == 'E' and r == 6:
        raise NotImplementedError
    return out

def lattice(spec):
    parts = spec.split('+'); dims = []; R = []
    allr = [roots(p) for p in parts]; tot = sum(len(x[0]) for x in allr); off = 0
    for rs in allr:
        d = len(rs[0])
        for v in rs: R.append(tuple([0] * off + list(v) + [0] * (tot - off - d)))
        off += d
    return R

def rank(vs):
    return sympy.Matrix(vs).rank()

def matpow_eq_I(c, k, pmax=12):
    I = sympy.eye(k); M = sympy.eye(k)
    for p in range(1, pmax + 1):
        M = M * c
        if M == I: return p
    return None

if __name__ == '__main__':
    k = int(sys.argv[1]); spec = sys.argv[2]; onlygood = len(sys.argv) > 3
    Rt = lattice(spec); r = rank(Rt)
    seen = set(); cnt = 0; good = 0
    dot = lambda u, v: sum(a * b for a, b in zip(u, v))
    for tup in itertools.product(range(len(Rt)), repeat=k - 1):
        vs = [Rt[0]] + [Rt[i] for i in tup]
        A = [[dot(vs[i], vs[j]) for j in range(k)] for i in range(k)]
        key = tuple(A[i][j] for i in range(k) for j in range(i + 1, k))
        # canonical under diagonal signs
        best = None
        for es in itertools.product((1, -1), repeat=k - 1):
            e = (1,) + es
            t = tuple(A[i][j] * e[i] * e[j] for i in range(k) for j in range(i + 1, k))
            if best is None or t < best: best = t
        if best in seen: continue
        seen.add(best)
        Am = sympy.Matrix(A)
        if Am.rank() != r or k - r < 2: continue
        cnt += 1
        G = sympy.eye(k)
        for i in range(k):
            for j in range(i + 1, k): G[i, j] = A[i][j]
        c = -G.inv() * G.T
        per = matpow_eq_I(c, k)
        P = (sympy.eye(k) - c).columnspace(); R = Am.nullspace()
        PR = len(P) + len(R) - sympy.Matrix.hstack(*(P + R)).rank()
        Pm = sympy.Matrix.hstack(*P)
        zero = any(sympy.Matrix.hstack(Pm, sympy.eye(k)[:, i]).rank() == Pm.rank() for i in range(k))
        tri = any(abs(A[a][b]) == 2 and abs(A[a][c_]) == 2 and abs(A[b][c_]) == 2 and A[a][b] * A[a][c_] * A[b][c_] == 8 for a, b, c_ in itertools.combinations(range(k), 3))
        ok = per is not None and not zero and not tri
        good += ok
        if ok or not onlygood:
            print('G', list(best), 'per', per, 'PR', PR, 'zero', zero, 'tri', tri, 'GOOD' if ok else '', flush=True)
    print('SUMMARY k=%d L=%s r=%d classes=%d good=%d' % (k, spec, r, cnt, good), flush=True)
