#!/usr/bin/env python3
"""Exact checks of DESCENT-PROOF.md on the dyadic descent `_Frame(U, weights, error).reduce()`.

Run from anywhere with:  python3 -I docs/dyadic-descent/descent_check.py [seed] [trials]

Imports the source modules in src-zip/ read-only. All arithmetic is exact (Python ints / Fractions).

Valid frames (setting 5.1): a random acyclic quiver B0 (upper labelled), a random complete exceptional
sequence of POSITIVE real roots gamma_1..gamma_n of B0 (random braid moves from the simple sequence),
optionally negated, as the input basis; U = Gamma^T A Gamma; true heights psi > 0 on the simples.
Checked on every state of every run:
  * Invariant I and V (ghost vectors: G = T^T S T, h = w.T, slot Gram upper unitriangular, positive real roots,
    |h - psi(T)| <= e);
  * strict gap (1) for every positive pair (true heights, exact);
  * route lemma (5.2) for EVERY positive pair of every sweep-start state (not only the chosen one);
  * Lemma 5.3(2): intervening Low labels orthogonal to the traveller; traveller fixed; no negative contact;
  * the two-sweep lemma: no completed pair repeats within an interval; invariant (J)/(M) of Lemma 5.5;
  * sweep bound (1 + n(Z-1))(C(n,2)+1), crossings per sweep <= n-1;
  * err = 0: result returned, endpoint = permutation of the simple system (Theorem 5.8);
  * err = 1 (with psi vanishing on rad C: radical-free B0, or psi chosen in rad^perp): never Obstruction; if a
    matrix is returned it is a relabelling of companion(B0).
Adversarial inputs: random upper unitriangular U, random weights, err in {0,1}: termination within the bound,
Lemma 2.1 (crossing table) on every crossing, and soundness (Theorem 3.1) of every returned V, with L = P^-1
checked to have real-root columns of V + V^T.
"""

import os
import random
import sys
from fractions import Fraction
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'src-zip'))
import mutation_acyclic_dyadic as dy  # noqa: E402

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        raise AssertionError(msg)


# ---------------------------------------------------------------- linear algebra

def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def transpose(A):
    return [list(r) for r in zip(*A)]


def mv(A, x):
    return [sum(a * b for a, b in zip(row, x)) for row in A]


def bil(S, x, y):
    return sum(x[i] * S[i][j] * y[j] for i in range(len(x)) for j in range(len(y)))


def inverse(A):
    n = len(A)
    M = [[Fraction(A[i][j]) for j in range(n)] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        piv = M[c][c]
        M[c] = [v / piv for v in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    inv = [row[n:] for row in M]
    for row in inv:
        for v in row:
            check(v.denominator == 1, 'inverse not integral')
    return [[int(v) for v in row] for row in inv]


def companion(B):
    n = len(B)
    return [[1 if i == j else (-B[i][j] if i < j else 0) for j in range(n)] for i in range(n)]


def sym(U):
    return [[U[i][j] + U[j][i] for j in range(len(U))] for i in range(len(U))]


def is_real_root(S, x):
    """Real root of the symmetric matrix S (diag 2, off-diagonal <= 0): reduce by simple reflections."""
    n = len(x)
    if all(v <= 0 for v in x):
        x = [-v for v in x]
    if not all(v >= 0 for v in x) or not any(x):
        return False
    while True:
        if sum(x) == 1:
            return True
        for i in range(n):
            p = sum(S[i][j] * x[j] for j in range(n))
            if p > 0:
                x = [x[j] - (p if j == i else 0) for j in range(n)]
                break
        else:
            return False
        if not all(v >= 0 for v in x):
            return False


def bl(m):
    return abs(m).bit_length()


# ---------------------------------------------------------------- instrumented frame

class Frame(dy._Frame):
    """The source `_Frame` with ghost vectors and event recording; decisions are untouched."""

    def __init__(self, U, weights, error, psi_coords=None, L0=None, A=None):
        super().__init__(U, weights, error)
        n = len(U)
        self.U, self.w, self.S = U, weights, sym(U)
        self.T = [[(1 if weights[i] > 0 else -1) * int(i == k) for k in range(n)] for i in range(n)]
        self.psi, self.L0, self.A = psi_coords, L0, A
        self.events = []

    # ghost: replay the coefficients of `cross`
    def cross(self, i, j):
        x, y = self.shorter(i, j)
        a, b, c = self.h[x], self.h[y], self.G[x][y]
        if c == 2 and b < 2 * a:
            k = a // (b - a)
            p, q, r, s = k + 1, -k, -k - 2, k + 1
            kind = 'div'
        else:
            sign = 1 if b > c * a else -1
            p, q, r, s = 1, 0, -sign * c, sign
            kind = 'ord+' if sign == 1 else 'ord-'
        Tx, Ty = self.T[x], self.T[y]
        lost = super().cross(i, j)
        self.T[x] = [p * u + q * v for u, v in zip(Tx, Ty)]
        self.T[y] = [r * u + s * v for u, v in zip(Tx, Ty)]
        a2, b2 = self.h[x], self.h[y]
        # Lemma 2.1
        check(a2 <= a and b2 < b, 'heights increased')
        if kind in ('div', 'ord-'):
            check(lost and bl(b2) < bl(b), 'division / flip without bit loss')
        if not lost:
            check(kind == 'ord+' and bl(a) < bl(b) and bl(a2) == bl(a) and bl(b2) == bl(b), 'no-loss crossing')
        self.events.append(('cross', x, y, kind, lost))
        return lost

    def true_h(self, l):
        return sum(Fraction(p) * t for p, t in zip(self.psi, mv(self.L0, self.T[l])))

    def invariants(self, valid):
        n = len(self.U)
        for i in range(n):
            for j in range(n):
                check(self.G[i][j] == bil(self.S, self.T[i], self.T[j]), 'I1')
            check(self.h[i] == sum(a * b for a, b in zip(self.w, self.T[i])), 'I2')
        P = transpose([self.T[l] for l in self.order])
        gram = matmul(matmul(transpose(P), self.U), P)
        for a in range(n):
            check(gram[a][a] == 1 and all(gram[a][b] == 0 for b in range(a)), 'I3')
        if valid:
            C = sym(self.A)
            for l in range(n):
                g = mv(self.L0, self.T[l])
                check(all(v >= 0 for v in g) and is_real_root(C, g), 'V: positive real root')
                check(abs(self.h[l] - self.true_h(l)) <= self.err[l], 'V: error bound')

    def gamma(self):
        """Slot sequence in B0 coordinates."""
        return [mv(self.L0, self.T[l]) for l in self.order]


def route_check(fr):
    """Route lemma (5.2) and strict gap (5.1) for every positive pair of the current state."""
    n = len(fr.U)
    pos = {v: i for i, v in enumerate(fr.order)}
    for x, y in combinations(range(n), 2):
        c = fr.G[x][y]
        if c <= 0:
            continue
        A, B = fr.true_h(x), fr.true_h(y)
        check(A * A + B * B - c * A * B > 0, 'strict gap')
        check(A != B, 'equal true heights at a positive pair')
        t = x if A < B else y
        lo, hi = sorted((pos[x], pos[y]))
        for s in range(lo + 1, hi):
            z = fr.order[s]
            check(fr.G[t][z] >= 0, 'route lemma')


def run_valid(fr, Z, err):
    """Drive `reduce` step by step (same control flow as `_Frame.reduce`) with all checks."""
    n = len(fr.U)
    K = n * (n - 1) // 2
    bound = (1 + n * (Z - 1)) * (K + 1)
    completed, sweeps = set(), 0
    ystar = None
    while True:
        fr.invariants(True)
        route_check(fr)
        if ystar is not None:   # invariant (M), (J) of Lemma 5.5
            prio = {v: (fr.h[v].bit_length(), v) for v in range(n)}
            low = [z for z in range(n) if prio[z] < prio[ystar]]
            check(all(prio[b] <= prio[ystar] for _, b in completed), '(M)')
            check(all(fr.G[a][b] <= 0 for a, b in combinations(low, 2)), '(M) obtuse')
            pos = {v: i for i, v in enumerate(fr.order)}
            for x0, yy in completed:
                if yy != ystar:
                    continue
                lo, hi = sorted((pos[ystar], pos[x0]))
                btw = [z for z in low if lo < pos[z] < hi and fr.G[x0][z] < 0]
                check(fr.G[x0][ystar] < 0 or btw, '(J1)')
                check(all((z, ystar) in completed for z in btw), '(J2)')
        pair = fr.next_pair()
        if pair is None:
            break
        x, y = pair
        prio = {v: (fr.h[v].bit_length(), v) for v in range(n)}
        low = [z for z in range(n) if prio[z] < prio[y]]
        for a, b in combinations(low, 2):
            check(fr.G[a][b] <= 0, '5.3(1) Low obtuse')
        if ystar is not None and completed:
            check(prio[y] >= prio[ystar], 'Lemma 5.4 monotone y')
        # Lemma 5.3(2)
        t, g = fr.shorter(x, y)
        pos = {v: i for i, v in enumerate(fr.order)}
        lo, hi = sorted((pos[t], pos[g]))
        for s in range(lo + 1, hi):
            z = fr.order[s]
            if z in low:
                check(fr.G[t][z] == 0, '5.3(2) intervening Low orthogonal')
        Tt = list(fr.T[t])
        nev = len(fr.events)
        lost = fr.sweep(x, y)
        sweeps += 1
        crossings = [e for e in fr.events[nev:] if e[0] == 'cross']
        check(len(crossings) <= n - 1, 'crossings per sweep')
        if not lost:
            check(t == x, '5.3(4) traveller is x')
            check(fr.T[t] == Tt, '5.3(3) traveller fixed')
            check(fr.G[x][y] < 0, '5.3(4) negative contact after')
            check(pair not in completed, 'two-sweep lemma (guard)')
            completed.add(pair)
            ystar = y
        else:
            completed.clear()
            ystar = None
        check(sweeps <= bound, 'sweep bound')
    return sweeps


def endpoint_is_permutation(fr, B0):
    gam = fr.gamma()
    n = len(gam)
    for g in gam:
        check(sum(g) == 1 and all(v in (0, 1) for v in g), 'Theorem 5.8: endpoint = simple roots')
    perm = [g.index(1) for g in gam]
    check(sorted(perm) == list(range(n)), 'permutation')
    V = [[fr.G[fr.order[a]][fr.order[b]] if a < b else int(a == b) for b in range(n)] for a in range(n)]
    A = companion(B0)
    check(all(V[a][b] == A[perm[a]][perm[b]] or a > b for a in range(n) for b in range(n)), 'V = A relabelled')
    return V


# ---------------------------------------------------------------- random valid frames

def random_acyclic(n, rng, maxm):
    B = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            m = rng.choice([0] + list(range(1, maxm + 1)) * 2)
            B[i][j], B[j][i] = m, -m
    return B


def connected(B):
    n = len(B)
    seen, todo = {0}, [0]
    while todo:
        i = todo.pop()
        for j in range(n):
            if B[i][j] and j not in seen:
                seen.add(j)
                todo.append(j)
    return len(seen) == n


def random_exc_seq(B0, rng, moves):
    """Random braid moves on the simple sequence, keeping every root positive (sign-normalized)."""
    n = len(B0)
    A = companion(B0)
    C = sym(A)
    seq = [[int(i == k) for k in range(n)] for i in range(n)]
    for _ in range(moves):
        p = rng.randrange(n - 1)
        al, be = seq[p], seq[p + 1]
        if rng.random() < 0.5:   # (al, be) -> (s_al be, al)
            c = bil(C, al, be)
            nb = [u - c * v for u, v in zip(be, al)]
            new = (nb, al)
        else:                    # (al, be) -> (be, s_be al)
            c = bil(C, be, al)
            na = [u - c * v for u, v in zip(al, be)]
            new = (be, na)
        new = tuple(v if all(t >= 0 for t in v) else [-t for t in v] for v in new)
        if max(max(abs(t) for t in v) for v in new) > 60:
            continue
        seq[p], seq[p + 1] = new
    G = [[bil(A, a, b) for b in seq] for a in seq]
    for a in range(n):
        check(G[a][a] == 1 and all(G[a][b] == 0 for b in range(a)), 'generated sequence exceptional')
    return seq


def radical_basis_trivial(C):
    n = len(C)
    M = [[Fraction(v) for v in row] for row in C]
    rank = 0
    for c in range(n):
        p = next((r for r in range(rank, n) if M[r][c] != 0), None)
        if p is None:
            continue
        M[rank], M[p] = M[p], M[rank]
        for r in range(n):
            if r != rank and M[r][c] != 0:
                f = M[r][c] / M[rank][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[rank])]
        rank += 1
    return rank == n


def valid_trial(rng, stats):
    n = rng.randrange(2, 6)
    B0 = random_acyclic(n, rng, rng.choice([1, 2, 3, 4]))
    if not connected(B0):
        return
    A = companion(B0)
    seq = random_exc_seq(B0, rng, rng.randrange(0, 40))
    signs = [rng.choice([1, -1]) for _ in range(n)]
    L0 = transpose([[s * t for t in g] for s, g in zip(signs, seq)])   # columns = signed gammas
    U = matmul(matmul(transpose(L0), A), L0)
    psi = [rng.randrange(1, 9) for _ in range(n)]                        # positive on simples
    true_w = [sum(p * t for p, t in zip(psi, mv(L0, [int(i == k) for k in range(n)]))) for i in range(n)]
    Z = max(bl(v) for v in true_w)
    # err = 0
    fr = Frame(U, true_w, 0, psi, L0, A)
    sweeps = run_valid(fr, Z, 0)
    fr.invariants(True)
    endpoint_is_permutation(fr, B0)
    stats['valid0'] += 1
    stats['sweeps'] = max(stats['sweeps'], sweeps)
    # err = 1: scaled true heights psi' = M psi + (fraction), weights = round; needs psi annihilating rad C
    if radical_basis_trivial(sym(A)):
        M = rng.choice([4, 16, 64])
        psi1 = [Fraction(M * p) + Fraction(rng.randrange(0, 7), 8) for p in psi]
        tw = [sum(p * t for p, t in zip(psi1, mv(L0, [int(i == k) for k in range(n)]))) for i in range(n)]
        w1 = [round(v) for v in tw]
        Z1 = max(bl(v) for v in w1)
        try:
            fr1 = Frame(U, w1, 1, psi1, L0, A)
            run_valid(fr1, Z1, 1)
            endpoint_is_permutation(fr1, B0)
            stats['valid1_ok'] += 1
        except dy._MorePrecision:
            stats['valid1_more'] += 1
        except dy._Obstruction:
            check(False, 'Obstruction on a valid frame at err = 1')


# ---------------------------------------------------------------- adversarial inputs

def adversarial_trial(rng, stats):
    n = rng.randrange(1, 6)
    if n >= 2 and rng.random() < 0.5:   # a valid U with random (invalid) weights
        B0 = random_acyclic(n, rng, rng.choice([1, 2, 3]))
        seq = random_exc_seq(B0, rng, rng.randrange(0, 30))
        L0 = transpose(seq)
        U = matmul(matmul(transpose(L0), companion(B0)), L0)
    else:
        U = [[1 if i == j else (rng.randrange(-6, 7) if i < j else 0) for j in range(n)] for i in range(n)]
    w = [rng.choice([-1, 1]) * rng.randrange(1, 3000) for _ in range(n)]
    err = rng.choice([0, 1])
    Z = max(bl(v) for v in w)
    K = n * (n - 1) // 2
    bound = (1 + n * (Z - 1)) * (K + 1)
    try:
        fr = Frame(U, w, err)
    except dy._MorePrecision:
        stats['adv_init_more'] += 1
        return
    completed, sweeps = set(), 0
    try:
        while (pair := fr.next_pair()):
            fr.invariants(False)
            for v in range(n):
                check(fr.h[v] > fr.err[v] >= 0, '4.1 h > e >= 0')
            lost = fr.sweep(*pair)
            sweeps += 1
            check(sweeps <= bound, 'sweep bound (adversarial)')
            if lost:
                completed.clear()
            elif pair in completed:
                raise dy._Obstruction
            else:
                completed.add(pair)
        V = [[fr.G[x][y] if i < j else int(i == j) for j, y in enumerate(fr.order)] for i, x in enumerate(fr.order)]
        fr.invariants(False)
        # Theorem 3.1
        P = transpose([fr.T[l] for l in fr.order])
        check(matmul(matmul(transpose(P), U), P) == V, 'V = P^T U P')
        check(all(V[a][b] <= 0 for a in range(n) for b in range(a + 1, n)), 'obtuse')
        L = inverse(P)
        check(matmul(matmul(transpose(L), V), L) == U, 'L^T V L = U')
        SV = sym(V)
        for k in range(n):
            check(is_real_root(SV, [L[i][k] for i in range(n)]), 'columns of L real roots')
        stats['adv_ok'] += 1
    except dy._MorePrecision:
        stats['adv_more'] += 1
    except dy._Obstruction:
        stats['adv_obstruct'] += 1
    stats['adv_sweeps'] = max(stats['adv_sweeps'], sweeps)


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    rng = random.Random(seed)
    stats = dict(valid0=0, valid1_ok=0, valid1_more=0, sweeps=0, adv_ok=0, adv_more=0, adv_obstruct=0,
                 adv_init_more=0, adv_sweeps=0)
    for _ in range(trials):
        valid_trial(rng, stats)
        adversarial_trial(rng, stats)
    # the note's example and the regression family (the note's family has even k here: weights (2m+2, 2, 2m))
    for k in (2, 10, 2**64):
        U = [[1, -k - 2, k], [0, 1, -2], [0, 0, 1]]
        assert dy.dyadic_descent(U, [1, k + 3, -k - 1]) == [[1, 0, -2], [0, 1, -2], [0, 0, 1]]
    print('all checks passed' if not FAIL else FAIL, stats)


if __name__ == '__main__':
    main()
