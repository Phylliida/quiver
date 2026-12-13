"""Exact-arithmetic checks for ICEC-PROOF.md (no floating point anywhere).

Run:  python3 -I check_icec.py [seed] [runs]

Part A: the identities of the block data (sections 2-3 of ICEC-PROOF.md).
Part B: the constants of the evaluation and pairing lemmas (section 4), for a symbolic bound V.
Part C: the block lemma (section 3) including the data row.
Part D: the tree representation and every invariant of the escape theorem (section 5), on random
        packet-move sequences from random base matrices: Gram consistency, goodness of all chords,
        germ formula, pairing sign formula (1), homogeneity, Cond, apex cross-sign, both-signs,
        zero pattern = locations, strict growth of the arrow sum.
Part E: 2x2 identities of the group side (section 7).
Numerical checks are evidence only; the proofs are in ICEC-PROOF.md.
"""
import sys
from fractions import Fraction as Fr
from itertools import product, combinations
from random import Random

EPS = (1, 1, 1, 1, -1, -1, -1, -1)
U = (1, 1, -1, -1, 1, 1, -1, -1)
H8 = (1017, 985, 1003, 999, 1009, 993, 1015, 987)
W = tuple(e * h for e, h in zip(EPS, H8))          # w = D h
UT = tuple(e * x for e, x in zip(EPS, U))           # u~ = D u
HMAX, HMIN = max(H8), min(H8)


def dot(a, b, d=None):
    return sum(x * y * (1 if d is None else z) for x, y, z in zip(a, b, d or (1,) * 8))


# ---------------------------------------------------------------- Part A
def part_a():
    assert dot(H8, H8, EPS) == dot(H8, U, EPS) == dot(U, U, EPS) == 0
    assert sum(e * x for e, x in zip(EPS, H8)) == 0 and sum(e * x for e, x in zip(EPS, U)) == 0
    assert dot(H8, U) == 0 and dot(U, U) == 8
    assert all((a - b) % 4 == 0 for a, b in zip(H8, U)) and all(x % 2 == 1 for x in H8)
    assert len(set(H8)) == 8
    sums = [sum(EPS[a] * H8[a] ** 2 for a in range(8) if s[a]) for s in product((0, 1), repeat=8)
            if 0 < sum(s) < 8]
    assert len(sums) == 254 and 0 not in sums
    print('A: identities ok; 254 proper signed square sums nonzero, min |.| =', min(map(abs, sums)))


# ---------------------------------------------------------------- Part B
DELTA = Fr(1, 100 * HMAX)
CC = 32 * (HMAX + 1)


def L_of(V):
    """The constant L of ICEC-PROOF.md section 2.3 (even)."""
    return 2 * 10 ** 18 * (V + 1)


def part_b():
    """Conditions (c1)-(c7) of ICEC-PROOF.md section 4, exactly as stated there."""
    H, hmin, d, C = HMAX, HMIN, DELTA, CC
    th = 1 - 8 * H * d
    assert th == Fr(23, 25)
    for V in [2, 18, 50, 10 ** 3, 10 ** 6, 10 ** 12, 10 ** 30]:
        L = L_of(V)
        assert L % 2 == 0
        lam = Fr(2 * L + 1, 2)
        pmax = lam * H ** 2 + Fr(V, 4)
        assert Fr(V, 4) <= d * lam * hmin                                          # (c1)
        assert 2 * C / (th * lam) + 8 * (H + d) / th <= C                          # (c2)
        assert 2 * H * C / (th * lam) <= Fr(1, 2)                                  # (c3)
        lhs4 = Fr(V, 4) * (2 * C / (th * lam) + 8 * (H + d) / th)
        assert lhs4 <= d * lam / 2 and lhs4 < 2213 * V and d * lam / 2 > Fr(49, 10) * 10 ** 12 * (V + 1)  # (c4)
        assert 8 * (2 * H * d + d ** 2) <= Fr(1, 4)                                # (c5)
        assert 16 * C ** 2 * pmax <= lam ** 2 / 100                                # (c6)
        assert lam * hmin ** 2 > Fr(V, 4)                                          # (c7)
    print('B: constant inequalities (c1)-(c7) hold for V in a range up to 1e30')


# ---------------------------------------------------------------- base matrices
def base_matrix(A, o, L):
    m = len(A)
    n = 8 * m
    P = [[0] * n for _ in range(n)]
    for i in range(m):
        for j in range(m):
            if i == j:
                continue
            for a in range(8):
                for b in range(8):
                    num = (4 * L + 2) * W[a] * W[b] - A[i][j] * UT[a] * UT[b]
                    assert num % 8 == 0           # entries are even integers
                    P[8 * i + a][8 * j + b] = o[i][j] * num // 4
    for x in range(n):
        for y in range(n):
            assert P[x][y] == -P[y][x]
            if x // 8 != y // 8:
                assert P[x][y] != 0 and P[x][y] % 2 == 0
    return P


def mutate(B, k):
    n = len(B)
    C = [row[:] for row in B]
    for i in range(n):
        for j in range(n):
            if i == k or j == k:
                C[i][j] = -B[i][j]
            else:
                x, y = B[i][k], B[k][j]
                C[i][j] = B[i][j] + (x * abs(y) + abs(x) * y) // 2
    return C


def rand_A(rng, m, V=60):
    A = [[2] * m for _ in range(m)]
    for i, j in combinations(range(m), 2):
        v = 2 + 16 * rng.randint(-V // 16, V // 16)
        A[i][j] = A[j][i] = v
    return A


def rand_o(rng, m):
    o = [[0] * m for _ in range(m)]
    for i, j in combinations(range(m), 2):
        s = rng.choice((1, -1))
        o[i][j], o[j][i] = s, -s
    return o


# ---------------------------------------------------------------- Part C
def part_c(rng):
    for _ in range(3):
        m = rng.randint(2, 4)
        A, o = rand_A(rng, m), rand_o(rng, m)
        V = max(abs(v) for r in A for v in r)
        L = L_of(V)
        x = [rng.randint(-50, 50) for _ in range(m)]
        P = base_matrix(A, o, L)
        n = 8 * m
        B = [r[:] + [-x[i // 8] * U[i % 8]] for i, r in enumerate(P)] + [[x[j // 8] * U[j % 8] for j in range(n)] + [0]]
        for _ in range(12):
            i = rng.randrange(m)
            for a in rng.sample(range(8), 8):
                B = mutate(B, 8 * i + a)
            x = [x[j] - A[i][j] * x[i] for j in range(m)]
            for j in range(m):
                if j != i:
                    o[i][j], o[j][i] = -o[i][j], -o[j][i]
            P = base_matrix(A, o, L)
            assert [r[:n] for r in B[:n]] == P
            assert B[n][:n] == [x[j // 8] * U[j % 8] for j in range(n)]
    print('C: block lemma (principal part and data row) ok on random instances')


# ---------------------------------------------------------------- Part D: free product *Z^8
def red(word):
    out = []
    for (i, nv) in word:
        if out and out[-1][0] == i:
            s = tuple(p + q for p, q in zip(out[-1][1], nv))
            out.pop()
            if any(s):
                out.append((i, s))
        elif any(nv):
            out.append((i, nv))
    return tuple(out)


def mul(g, h):
    out = list(g)
    for syl in h:
        out = list(red(out + [syl]))
    return tuple(out)


def inv(g):
    return tuple((i, tuple(-p for p in nv)) for (i, nv) in reversed(g))


def unit(a):
    return tuple(1 if b == a else 0 for b in range(8))


def mu(nv):
    return sum(p * h * h for p, h in zip(nv, H8))


class State:
    def __init__(self, P, m):
        self.P0 = P
        self.m = m
        self.n = 8 * m
        self.s = [1] * self.n
        self.g = [()] * self.n
        self.B = [r[:] for r in P]

    def typ(self, v):
        return v // 8

    def loc(self, v):
        g, i = self.g[v], self.typ(v)
        if g and g[-1][0] == i:
            g = g[:-1]
        return (g, i)

    def omega(self, x, y):
        P = self.P0
        return sum(x[p] * P[p][q] * y[q] for p in range(self.n) if x[p] for q in range(self.n) if y[q])

    def act(self, g, z):
        z = list(z)
        for (i, nv) in reversed(g):
            ev = [self.omega(self.e(8 * i + a), z) for a in range(8)]
            for a in range(8):
                z[8 * i + a] += nv[a] * ev[a]
        return z

    def e(self, v):
        z = [0] * self.n
        z[v] = 1
        return z

    def vec(self, v):
        return [self.s[v] * c for c in self.act(self.g[v], self.e(v))]

    def fire(self, k):
        Bk = self.B[k]
        gk = self.g[k]
        T = mul(mul(gk, ((self.typ(k), unit(k % 8)),)), inv(gk))
        for w in range(self.n):
            if Bk[w] > 0:
                self.g[w] = mul(T, self.g[w])
        self.s[k] = -self.s[k]
        self.B = mutate(self.B, k)

    def locations(self):
        d = {}
        for v in range(self.n):
            d.setdefault(self.loc(v), []).append(v)
        return d

    def chord(self, p, q):
        (g, i), (h, j) = p, q
        w = list(mul(inv(g), h))
        if w and w[0][0] == i:
            w = w[1:]
        if w and w[-1][0] == j:
            w = w[:-1]
        return w

    def arm(self, p, q):
        (g, i), (h, _) = p, q
        w = mul(inv(g), h)
        return w[0][1] if (w and w[0][0] == i) else (0,) * 8

    def germ(self, p, y):
        """sign of d^p_y; asserts the pattern germ * eps."""
        g, i = p
        cy = self.vec(y)
        d = [self.omega(self.act(g, self.e(8 * i + a)), cy) for a in range(8)]
        sg = 1 if d[0] * EPS[0] > 0 else -1
        assert all(x != 0 and (1 if x > 0 else -1) == sg * EPS[a] for a, x in enumerate(d)), 'germ pattern'
        return sg


def check_state(st, apex, first_info, rng_checks=True):
    n = st.n
    # Gram consistency
    vecs = [st.vec(v) for v in range(n)]
    for v in range(n):
        for w in range(v + 1, n):
            assert st.omega(vecs[v], vecs[w]) == st.B[v][w], 'Gram'
    locs = st.locations()
    L = list(locs)
    where = {v: p for p, vs in locs.items() for v in vs}
    # zero pattern = locations
    for v in range(n):
        for w in range(n):
            assert (st.B[v][w] == 0) == (where[v] == where[w]), 'zero pattern'
    # goodness of all chords
    for p, q in combinations(L, 2):
        for (_, nv) in st.chord(p, q):
            assert 8 * abs(mu(nv)) >= sum(map(abs, nv)), 'goodness'
    r = {v: st.s[v] * EPS[v % 8] for v in range(n)}
    for p in L:
        res = locs[p]
        germs = {y: st.germ(p, y) for y in range(n) if where[y] != p}
        for a in res:                       # resident sign pattern
            for y, gy in germs.items():
                assert (1 if st.B[a][y] > 0 else -1) == r[a] * gy
        for y, z in combinations(list(germs), 2):   # pairing sign formula (1)
            ny, nz = st.arm(p, where[y]), st.arm(p, where[z])
            if ny != nz:
                N = tuple(b - a for a, b in zip(ny, nz))
                sgn = -germs[y] * germs[z] * (1 if mu(N) > 0 else -1)
                assert (1 if st.B[y][z] > 0 else -1) == sgn, 'formula (1)'
        if p == apex:
            continue
        rho = {r[a] for a in res}
        assert len(rho) == 1, 'homogeneity'
        rho = rho.pop()
        assert set(germs.values()) == {1, -1}, 'both signs'
        movers = [y for y in germs if germs[y] == rho]
        stayers = [z for z in germs if germs[z] == -rho]
        for y in movers:                     # Cond(p)
            for z in stayers:
                if st.arm(p, where[y]) != st.arm(p, where[z]):
                    assert st.B[z][y] > 0, 'Cond'
    return locs


def arrow_sum(B, n):
    return sum(abs(B[v][w]) for v in range(n) for w in range(v + 1, n))


def part_d(rng, runs):
    tested = 0
    for run in range(runs):
        m = rng.randint(2, 4)
        A, o = rand_A(rng, m), rand_o(rng, m)
        L = L_of(max(abs(v) for r in A for v in r))
        P = base_matrix(A, o, L)
        st = State(P, m)
        i = rng.randrange(m)
        S = rng.sample(range(8), rng.randint(1, 7))
        for a in S:
            st.fire(8 * i + a)
        apex = ((), i)
        locs = check_state(st, apex, None)
        assert len(locs) == 2 * m - 1
        prev = arrow_sum(st.B, st.n)
        for step in range(rng.randint(1, 8)):
            cand = [p for p in locs if p != apex]
            p = rng.choice(cand)
            res = locs[p]
            S = rng.sample(res, rng.randint(1, len(res)))
            for v in S:
                st.fire(v)
            apex = p
            newlocs = check_state(st, apex, None)
            assert len(newlocs) >= len(locs)
            cur = arrow_sum(st.B, st.n)
            assert cur > prev, 'strict growth'
            prev, locs = cur, newlocs
            tested += 1
    print('D: escape invariants ok on', runs, 'random runs,', tested, 'later packet moves')


# ---------------------------------------------------------------- Part E: 2x2 group side
def adj(z):
    (a, b), (c, d) = z
    return ((d, -b), (-c, a))


def mm(x, y):
    return tuple(tuple(sum(x[i][k] * y[k][j] for k in range(2)) for j in range(2)) for i in range(2))


def beta(y, z):
    q = mm(adj(y), z)
    return q[0][0] + q[1][1]


def det(z):
    return z[0][0] * z[1][1] - z[0][1] * z[1][0]


def gmat(j):
    return ((1 + 16 * j, -64 * j * j), (4, 1 - 16 * j))


def part_e(rng):
    X = ((-1, 1), (-1, 1))
    neg = lambda z: tuple(tuple(-v for v in r) for r in z)
    assert neg(adj(X)) == X                                    # s(X) = X
    gs = [((1, 0), (0, 1))] + [gmat(j) for j in range(1, 9)]
    for _ in range(30):                                        # random products in Gamma(4)
        g = ((1, 0), (0, 1))
        for _ in range(rng.randint(1, 4)):
            h = gmat(rng.randint(1, 8))
            g = mm(g, h if rng.random() < .5 else adj(h))
        gs.append(g)
    for g in gs:
        assert det(g) == 1 and beta(g, g) == 2
        for h in gs:
            assert beta(g, h) % 16 == 2 and beta(g, h) == beta(h, g)
        Z = ((rng.randint(-9, 9), rng.randint(-9, 9)), (rng.randint(-9, 9), rng.randint(-9, 9)))
        bz = beta(Z, g)
        rz = tuple(tuple(Z[i][j] - bz * g[i][j] for j in range(2)) for i in range(2))
        assert rz == neg(mm(mm(g, adj(Z)), g))                 # r_g(Z) = -g adj(Z) g
    # the first four normals 1, g1, g2, g3 determine Z (nonzero 4x4 determinant)
    rows = [[beta(E, g) for E in (((1, 0), (0, 0)), ((0, 1), (0, 0)), ((0, 0), (1, 0)), ((0, 0), (0, 1)))]
            for g in gs[:4]]
    def det4(M):
        if len(M) == 1:
            return M[0][0]
        return sum((-1) ** c * M[0][c] * det4([r[:c] + r[c + 1:] for r in M[1:]]) for c in range(len(M)))
    assert det4(rows) != 0
    # ping-pong growth from d=(1,1): every reduced word of length n gives |phi(w)d|_inf >= n+1
    def apply(word, v):
        for (j, e) in reversed(word):
            g = gmat(j) if e > 0 else adj(gmat(j))
            v = (g[0][0] * v[0] + g[0][1] * v[1], g[1][0] * v[0] + g[1][1] * v[1])
        return v
    for _ in range(300):
        w = []
        for _ in range(rng.randint(0, 6)):
            j, e = rng.randint(1, 5), rng.choice((1, -1))
            if w and w[-1] == (j, -e):
                w.pop()
            else:
                w.append((j, e))
        v = apply(w, (1, 1))
        assert max(map(abs, v)) >= len(w) + 1
    print('E: 2x2 identities, congruence mod 16, spanning, ping-pong growth ok')


if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    runs = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    rng = Random(seed)
    part_a()
    part_b()
    part_c(rng)
    part_e(rng)
    part_d(rng, runs)
