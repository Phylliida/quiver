# Exact check of the P9 proof (P9-PROOF.md): run its sink/source moves on sign-condition frames and verify
#  - every move keeps (E, L) a frame of the companion of the same B (same labels), with the sign condition;
#  - d'_v = s_k d_v for v other than the exceptional index;
#  - a unit row e_k^T of L^{-1} at the prescribed v is reached: every v in positive definite type, every v with
#    chi(delta, d_v) != 0 in affine type.
# Usage: python3 -I p9_moves_check.py SEED COUNT
import random, sys
from fractions import Fraction

def mut(X, k, n):
    Y = [r[:] for r in X]
    for i in range(len(X)):
        for j in range(n):
            if i == k or j == k: Y[i][j] = -X[i][j]
            else:
                a, b = X[i][k], X[k][j]
                if a > 0 and b > 0: Y[i][j] = X[i][j] + a * b
                elif a < 0 and b < 0: Y[i][j] = X[i][j] - a * b
    return Y
def mm(A, B): return [[sum(A[i][t] * B[t][j] for t in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def T(A): return [list(r) for r in zip(*A)]
def inv(C):
    n = len(C); A = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(C)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        piv = A[c][c]; A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    out = [[x for x in r[n:]] for r in A]
    assert all(x.denominator == 1 for r in out for x in r)
    return [[int(x) for x in r] for r in out]
def sgn(v):
    if all(x >= 0 for x in v): return 1
    assert all(x <= 0 for x in v), ('mixed root', v); return -1

TYPES = {'A5': [(0,1,1),(1,2,1),(2,3,1),(3,4,1)], 'D5': [(0,1,1),(1,2,1),(2,3,1),(2,4,1)],
         'E6': [(0,1,1),(1,2,1),(2,3,1),(3,4,1),(2,5,1)], 'E7': [(0,1,1),(1,2,1),(2,3,1),(3,4,1),(4,5,1),(2,6,1)],
         'A2~': [(0,1,1),(1,2,1),(0,2,1)], 'A4~': [(0,1,1),(1,2,1),(2,3,1),(3,4,1),(0,4,1)],
         'D4~': [(0,1,1),(0,2,1),(0,3,1),(0,4,1)], 'E6~': [(0,1,1),(1,2,1),(2,3,1),(3,4,1),(2,5,1),(5,6,1)],
         'Kron': [(0,1,2)]}
AFF = {'A2~': [1,1,1], 'A4~': [1,1,1,1,1], 'D4~': [2,1,1,1,1], 'E6~': [1,2,3,2,1,2,1], 'Kron': [1,1]}

class Frame:
    """E (labels = coordinates), columns L[c] (list of vectors), lab[c] = vertex of B carried by column c (in order)."""
    def __init__(s, E, cols, lab): s.E, s.cols, s.lab = E, cols, lab
    def U(s):
        n = len(s.E); Lm = T(s.cols); return mm(mm(T(Lm), s.E), Lm)
    def check(s, B):
        n = len(s.E); U = s.U()
        for a in range(n):
            assert U[a][a] == 1
            for b in range(a):
                assert U[a][b] == 0, 'not upper'
        for a in range(n):
            for b in range(n):  # companion of B in the label order
                assert U[b][a] - U[a][b] == B[s.lab[a]][s.lab[b]], 'B changed'
        sg = [sgn(c) for c in s.cols]
        for a in range(n):
            for b in range(a + 1, n):
                if sg[a] == sg[b]: assert U[a][b] <= 0, 'sign rule same'
                if (sg[a], sg[b]) == (-1, 1): assert U[a][b] == 0, 'sign rule (-,+)'
        for i in range(n):  # E Euler: some topological order, entries off-diagonal <= 0, with E_ij * E_ji == 0
            assert s.E[i][i] == 1
            for j in range(n):
                if i != j: assert s.E[i][j] <= 0 and s.E[i][j] * s.E[j][i] == 0
    def hrow(s, v):  # row of L^{-1} for vertex v
        Li = inv(T(s.cols)); return Li[s.lab.index(v)]
    def dvec(s, v):  # E^{-T} h_v
        h = s.hrow(v); Ei = inv(s.E); return [sum(Ei[t][i] * h[t] for t in range(len(h))) for i in range(len(h))]

def sref(E, k):  # matrix of s_k w.r.t. G = E + E^T
    n = len(E); G = [[E[i][j] + E[j][i] for j in range(n)] for i in range(n)]
    S = [[int(i == j) for j in range(n)] for i in range(n)]
    for j in range(n): S[k][j] -= G[k][j]
    return S
def move(F, k, kind):
    n = len(F.E); S = sref(F.E, k); ek = [int(i == k) for i in range(n)]
    En = mm(mm(T(S), F.E), S)
    bad = [c for c in range(n) if F.cols[c] == ([-x for x in ek] if kind == 'sink' else ek)]
    if not bad:
        cols = [[sum(S[i][t] * c[t] for t in range(n)) for i in range(n)] for c in F.cols]
        return Frame(En, cols, F.lab[:]), None
    i = bad[0]
    others = [c for c in range(n) if c != i]
    for c in others: assert F.cols[c][k] == 0, 'exceptional: other columns not zero at k'
    if kind == 'source':   # mirror of the sink rule: +e_k becomes -e_k and goes last; row i is e_k^T before the move
        assert sorted(F.hrow(F.lab[i])) == [0] * (n - 1) + [1]
        cols = [F.cols[c] for c in others] + [[-x for x in ek]]; lab = [F.lab[c] for c in others] + [F.lab[i]]
        return Frame(En, cols, lab), F.lab[i]
    cols = [ek] + [F.cols[c] for c in others]; lab = [F.lab[i]] + [F.lab[c] for c in others]
    return Frame(En, cols, lab), F.lab[i]

def sinks(E): return [k for k in range(len(E)) if all(E[k][j] == 0 for j in range(len(E)) if j != k)]
def sources(E): return [k for k in range(len(E)) if all(E[j][k] == 0 for j in range(len(E)) if j != k)]

def build(rng, name):
    edges = TYPES[name]; n = 1 + max(max(a, b) for a, b, _ in edges)
    perm = list(range(n)); rng.shuffle(perm)
    Q = [[0] * n for _ in range(n)]
    for a, b, w in edges:
        a, b = perm[a], perm[b]
        if a > b: a, b = b, a
        Q[a][b], Q[b][a] = w, -w            # arrows a -> b, upper labelled
    X = [r[:] for r in Q] + [[int(i == j) for j in range(n)] for i in range(n)]
    for _ in range(rng.randint(0, 10)): X = mut(X, rng.randrange(n), n)
    B = [r[:] for r in X[:n]]; C = X[n:]
    E = [[1 if i == j else (-Q[i][j] if j > i else 0) for j in range(n)] for i in range(n)]
    cols = [[C[i][c] for i in range(n)] for c in range(n)]
    chi = lambda x, y: sum(x[i] * E[i][j] * y[j] for i in range(n) for j in range(n))
    # order: a before b if chi(l_a, l_b) != 0; ties positive first
    order = []; left = set(range(n))
    while left:
        cand = [a for a in left if all(chi(cols[b], cols[a]) == 0 for b in left if b != a)]
        cand.sort(key=lambda a: (-sgn(cols[a]), a)); order.append(cand[0]); left.remove(cand[0])
    F = Frame(E, [cols[a] for a in order], order[:])
    F.check(B)
    return F, B, n, (perm, name)

def run(F, B, v, kind, cap):
    for step in range(cap):
        h = F.hrow(v)
        if sorted(h) == [0] * (len(h) - 1) + [1]: return step
        ks = sinks(F.E) if kind == 'sink' else sources(F.E)
        k = ks[0]; d0 = F.dvec(v)
        F2, exc = move(F, k, kind)
        if exc == v: return step + 1 if kind == 'sink' else step
        F2.check(B)
        if exc != v:
            S = sref(F.E, k); d1 = F2.dvec(v)
            assert d1 == [sum(S[i][t] * d0[t] for t in range(len(d0))) for i in range(len(d0))], "d' != s_k d"
        F = F2
    return None

rng = random.Random(int(sys.argv[1])); count = int(sys.argv[2]); stats = {}
for _ in range(count):
    name = rng.choice(list(TYPES)); F, B, n, info = build(rng, name)
    E0 = F.E
    for v in range(n):
        if name in AFF:   # defect of d_v
            delta = AFF[name]; perm = info[0]; dl = [0] * n
            for a, x in enumerate(delta): dl[perm[a]] = x
            d = F.dvec(v); dfct = sum(dl[i] * F.E[i][j] * d[j] for i in range(n) for j in range(n))
            if dfct == 0: continue
        r1 = run(F, B, v, 'sink', 40 * n * n); r2 = run(F, B, v, 'source', 40 * n * n)
        ok = (r1 is not None) or (r2 is not None)
        st = stats.setdefault(name, [0, 0]); st[0] += 1; st[1] += ok
        assert ok, ('no unit row', name, v, B)
print(stats)
