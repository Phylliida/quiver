#!/usr/bin/env python3
"""Exact checks of the PHASE descent and of the proof in PHASE-PROOF.md (integers and fractions only).

Run:  /run/current-system/sw/bin/python3 -I phase_check.py [trials] [seed]

Part A (rounded fold, PHASE-PROOF §4) on the affine blocks A~1 (double edge), A~_{m-1} (cycles), D~_{m-1}, E~6, E~7,
E~8, randomly relabelled, with functionals of negative level:
  endpoint (total t and final functional) = ordinary positive sorting, t >= 0, final functional <= 0,
  number of corrections = |N(q0)| = sum_{v in B, q0.v > 0} ceil(q0.v / L) <= 96 m^2, every layer k <= 11,
  q0 = G z - L e_o with |z| <= L/2, ||G v||_1 <= 24 on B, the tree solve = Gaussian solve, and independence of the
  mark-1 vertex o and of rounding ties.  Large functionals (up to 2^200) are checked without ordinary sorting.
Part B (the full PHASE loop, PHASE-PROOF §0.2) on the input families of sdesc_check.py (imported read-only):
  valid frames (random models + Hurwitz words), long affine strings, repeated-reset frames (an edge of weight
  w >= 3) and arbitrary triangular trials.  Checked: valid inputs never reject and return the simple system with
  E = M^T V M; growth reports = exact PSD/PD/affine tests and b = primitive marks (Cor. 2.5); every reset set is
  indefinite; Lemma 5.1/5.2 (T >= 0, (P2), (P3)); Lemma 5.4 (4g < h(Y), fallback k >= 1, pivot height in
  (h/4, h/2], a >= 1, call ends); PD sorts <= 4m^2; folds as in part A; Lemma 8.2 (after a non-drop the next
  iteration drops or does not lower the starting height); iteration and phase counts within the bounds of §10.
"""
import os
import sys
import random
import math
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sdesc_check as sc  # noqa: E402  (read-only reuse of generators and exact matrix tests)


class Fail(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Fail(msg)


# ------------------------------------------------------------------------------------------------------------------
# affine blocks
# ------------------------------------------------------------------------------------------------------------------

def block_from_edges(m, edges, d):
    G = [[2 if i == j else 0 for j in range(m)] for i in range(m)]
    for (a, b, w) in edges:
        G[a][b] -= w
        G[b][a] -= w
    return G, list(d)


def affine_blocks():
    out = []
    out.append(('A1~', ) + block_from_edges(2, [(0, 1, 2)], [1, 1]))
    for m in (3, 4, 5, 7):
        out.append(('A%d~' % (m - 1),) + block_from_edges(m, [(i, (i + 1) % m, 1) for i in range(m)], [1] * m))
    # D~_k on k+1 nodes: path 2..k-2 with two leaves at each end
    for k in (4, 5, 6, 8):
        m = k + 1
        if k == 4:
            out.append(('D4~',) + block_from_edges(5, [(0, j, 1) for j in range(1, 5)], [2, 1, 1, 1, 1]))
            continue
        # nodes: 0,1 leaves at c0=2; path 2..(k-2); leaves m-2, m-1 at end
        path = list(range(2, k - 1))
        edges = [(0, path[0], 1), (1, path[0], 1)]
        edges += [(path[i], path[i + 1], 1) for i in range(len(path) - 1)]
        edges += [(m - 2, path[-1], 1), (m - 1, path[-1], 1)]
        d = [1, 1] + [2] * len(path) + [1, 1]
        out.append(('D%d~' % k,) + block_from_edges(m, edges, d))
    # E~6: center 0, three arms of length 2
    out.append(('E6~',) + block_from_edges(7, [(0, 1, 1), (1, 2, 1), (0, 3, 1), (3, 4, 1), (0, 5, 1), (5, 6, 1)],
                                          [3, 2, 1, 2, 1, 2, 1]))
    # E~7: center 0, arms 3,3,1
    out.append(('E7~',) + block_from_edges(8, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (0, 4, 1), (4, 5, 1), (5, 6, 1),
                                               (0, 7, 1)], [4, 3, 2, 1, 3, 2, 1, 2]))
    # E~8: center 0, arms 5 (0-1-2-3-4-5), 2 (0-6-7), 1 (0-8)
    out.append(('E8~',) + block_from_edges(9, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (4, 5, 1), (0, 6, 1),
                                               (6, 7, 1), (0, 8, 1)], [6, 5, 4, 3, 2, 1, 4, 2, 3]))
    for name, G, d in out:
        m = len(G)
        need(all(sum(G[i][j] * d[j] for j in range(m)) == 0 for i in range(m)), 'null vector ' + name)
        need(sc.is_psd(G) and not sc.is_pd(G), 'not affine ' + name)
    return out


def relabel(G, d, perm):
    m = len(G)
    inv = [0] * m
    for i, p in enumerate(perm):
        inv[p] = i
    G2 = [[G[perm[i]][perm[j]] for j in range(m)] for i in range(m)]
    d2 = [d[perm[i]] for i in range(m)]
    return G2, d2


def Qf(G, u, v=None):
    v = u if v is None else v
    m = len(G)
    return sum(u[i] * G[i][j] * v[j] for i in range(m) for j in range(m) if u[i] and v[j])


def Gvec(G, v):
    m = len(G)
    return [sum(G[i][j] * v[j] for j in range(m)) for i in range(m)]


def B_set(G, d):
    """All v with 0 <= v <= d and Q(v) = 2."""
    m = len(G)
    out = []
    v = [0] * m

    def rec(i):
        if i == m:
            if Qf(G, v) == 2:
                out.append(list(v))
            return
        for a in range(d[i] + 1):
            v[i] = a
            rec(i + 1)
        v[i] = 0
    rec(0)
    return out


# ------------------------------------------------------------------------------------------------------------------
# the rounded fold (PHASE-PROOF §0.2, §4)
# ------------------------------------------------------------------------------------------------------------------

def gauss_solve(C, rhs):
    k = len(C)
    Mf = [[Fraction(C[i][j]) for j in range(k)] + [Fraction(rhs[i])] for i in range(k)]
    for col in range(k):
        piv = next(i for i in range(col, k) if Mf[i][col] != 0)
        Mf[col], Mf[piv] = Mf[piv], Mf[col]
        pv = Mf[col][col]
        Mf[col] = [x / pv for x in Mf[col]]
        for i in range(k):
            if i != col and Mf[i][col] != 0:
                f = Mf[i][col]
                Mf[i] = [a - f * b for a, b in zip(Mf[i], Mf[col])]
    return [Mf[i][k] for i in range(k)]


def tree_solve(C, rhs):
    """Leaf-to-root recurrence of PHASE-PROOF §11 on a forest with simple edges (exact divisions checked)."""
    k = len(C)
    for i in range(k):
        for j in range(k):
            if i != j:
                need(C[i][j] in (0, -1), 'deletion not simply laced')
    seen = [False] * k
    parent = [None] * k
    order = []
    for r in range(k):
        if seen[r]:
            continue
        seen[r] = True
        stack = [r]
        while stack:
            u = stack.pop()
            order.append(u)
            for v in range(k):
                if v != u and C[u][v] != 0:
                    if not seen[v]:
                        seen[v] = True
                        parent[v] = u
                        stack.append(v)
                    else:
                        need(parent[u] == v, 'deletion has a cycle')
    D, P, B = [0] * k, [0] * k, [0] * k
    children = [[] for _ in range(k)]
    for v in range(k):
        if parent[v] is not None:
            children[parent[v]].append(v)
    for v in reversed(order):
        Pv = 1
        for c in children[v]:
            Pv *= D[c]
        Dv = 2 * Pv
        Bv = rhs[v] * Pv
        for c in children[v]:
            need(Pv % D[c] == 0, 'inexact division')
            Dv -= P[c] * (Pv // D[c])
            Bv += B[c] * (Pv // D[c])
        need(Dv > 0, 'nonpositive determinant')
        D[v], P[v], B[v] = Dv, Pv, Bv
    w = [None] * k
    for v in order:
        wp = w[parent[v]] if parent[v] is not None else 0
        w[v] = (Fraction(B[v]) + P[v] * wp) / D[v]
    return w


def fold(G, d, p, o=None, tie='up', solver='gauss'):
    """Returns (t, q_final, corrections, data)."""
    m = len(G)
    L = -sum(d[i] * p[i] for i in range(m))
    need(L > 0, 'fold needs L > 0')
    if o is None:
        o = min(i for i in range(m) if d[i] == 1)
    need(d[o] == 1, 'o not mark 1')
    F = [i for i in range(m) if i != o]
    C = [[G[a][b] for b in F] for a in F]
    rhs = [p[a] for a in F]
    w = gauss_solve(C, rhs) if solver == 'gauss' else tree_solve(C, rhs)
    f = [0] * m
    for idx, a in enumerate(F):
        x = w[idx] / L
        f[a] = math.floor(x + Fraction(1, 2)) if tie == 'up' else math.ceil(x - Fraction(1, 2))
        need(abs(x - f[a]) <= Fraction(1, 2), 'rounding')
    Qff = Qf(G, f)
    need(Qff % 2 == 0, 'odd norm')
    c = sum(p[i] * f[i] for i in range(m)) - L * Qff // 2
    t = [L * f[i] + c * d[i] for i in range(m)]
    Gt = Gvec(G, t)
    q = [p[i] - Gt[i] for i in range(m)]
    q0 = list(q)
    z = [Fraction(0)] * m
    for idx, a in enumerate(F):
        z[a] = w[idx] - L * f[a]
    corr = 0
    while True:
        i = next((i for i in range(m) if q[i] > 0), None)
        if i is None:
            break
        a = q[i]
        t[i] += a
        for j in range(m):
            q[j] -= a * G[j][i]
        corr += 1
    return t, q, corr, dict(L=L, o=o, q0=q0, z=z, w=w, f=f)


def plain_sort(G, p, fuel):
    m = len(G)
    q = list(p)
    R = [0] * m
    steps = 0
    while True:
        i = next((i for i in range(m) if q[i] > 0), None)
        if i is None:
            return R, q, steps
        if steps >= fuel:
            return None
        a = q[i]
        R[i] += a
        for j in range(m):
            q[j] -= a * G[j][i]
        steps += 1


def check_fold(G, d, Bv, p, stats, compare_fuel):
    m = len(G)
    t, q, corr, dat = fold(G, d, p)
    L = dat['L']
    need(all(v >= 0 for v in t), 't >= 0 fails')
    need(all(v <= 0 for v in q), 'final functional not <= 0')
    need(corr <= 96 * m * m, '96 m^2 fails')
    Gt = Gvec(G, t)
    need(all(q[i] == p[i] - Gt[i] for i in range(m)), 'q != p - G t')
    if any(v > 0 for v in p):
        need(any(v != 0 for v in t), 't = 0 with positive pairing')
    # q0 = G z - L e_o, |z| <= L/2
    q0, z, o = dat['q0'], dat['z'], dat['o']
    Gz = [sum(G[i][j] * z[j] for j in range(m)) for i in range(m)]
    need(all(q0[i] == Gz[i] - (L if i == o else 0) for i in range(m)), 'q0 != G z - L e_o')
    need(all(abs(zz) <= Fraction(L, 2) for zz in z), '|z| > L/2')
    # |N(q0)| and layers
    Ncount = 0
    for v in Bv:
        s = sum(q0[i] * v[i] for i in range(m))
        if s > 0:
            kk = -(-s // L)
            need(kk <= 12, 'layer > 11')
            Ncount += kk
    need(Ncount == corr, 'corrections != |N(q0)|')
    stats['folds'] += 1
    stats['corr'] += corr
    stats['maxcorr_ratio'] = max(stats['maxcorr_ratio'], Fraction(corr, m * m))
    # independence of o, ties and solver
    for o2 in range(m):
        if d[o2] == 1:
            for tie in ('up', 'down'):
                t2, q2, _, _ = fold(G, d, p, o=o2, tie=tie, solver='tree' if o2 % 2 else 'gauss')
                need(t2 == t and q2 == q, 'fold depends on o / ties / solver')
    if compare_fuel:
        res = plain_sort(G, p, compare_fuel)
        if res is not None:
            R, qq, steps = res
            need(R == t and qq == q, 'fold endpoint != ordinary sort')
            stats['compared'] += 1
            stats['plain_steps'] += steps
    return t, q, corr


def part_a(rng, trials, stats):
    blocks = affine_blocks()
    for name, G0, d0 in blocks:
        m = len(G0)
        Bv0 = B_set(G0, d0)
        need(len(Bv0) <= 8 * m * m, '|B| > 8 m^2')
        for v in Bv0:
            need(sum(abs(x) for x in Gvec(G0, v)) <= 24, '||Gv||_1 > 24')
        stats['blocks'] += 1
        for _ in range(trials):
            perm = list(range(m))
            rng.shuffle(perm)
            G, d = relabel(G0, d0, perm)
            Bv = [[v[perm[i]] for i in range(m)] for v in Bv0]
            scale = rng.choice([3, 30, 300, 2 ** 12, 2 ** 200])
            p = [rng.randint(-scale, scale) for _ in range(m)]
            L = rng.choice([1, 1, 2, 3, rng.randint(1, max(1, scale // 10))])
            lev = sum(d[i] * p[i] for i in range(m))
            o = rng.randrange(m)
            # adjust coordinate o so that d.p = -L (d_o >= 1: choose a mark-1 vertex)
            o = next(i for i in range(m) if d[i] == 1)
            p[o] -= lev + L
            need(sum(d[i] * p[i] for i in range(m)) == -L, 'level')
            check_fold(G, d, Bv, p, stats, 200000 if scale <= 300 else 0)


# ------------------------------------------------------------------------------------------------------------------
# the PHASE loop (PHASE-PROOF §0.2)
# ------------------------------------------------------------------------------------------------------------------

class Reject(Exception):
    pass


def comps_of(nodes, G):
    return sc.components(sorted(nodes), G)


def phase_descend(U, h0, M=None, stats=None, check=True):
    n = len(U)
    st = stats if stats is not None else {}
    log = dict(iters=0, calls=0, cp=0, phases=0, maxph=0, drops=0, nondrops=0, resets=0)
    if any(v == 0 for v in h0):
        return 'reject-zero', None, None, None, log
    sg = [[(-1 if h0[j] < 0 else 1) if i == j else 0 for j in range(n)] for i in range(n)]
    E, h, M = sc.change(U, list(h0), M, sg)
    H0 = max(abs(v) for v in h0)
    Z = H0.bit_length()
    prev = None  # (nondrop?, H) of the previous iteration
    try:
        while True:
            A = [[E[i][j] + E[j][i] for j in range(n)] for i in range(n)]
            best = None
            for y in range(n):
                for x in range(n):
                    if x != y and A[x][y] > 0 and (h[x] < h[y] or (h[x] == h[y] and x < y)):
                        key = (h[y], -A[x][y], y, x)
                        if best is None or key < best[0]:
                            best = (key, x, y)
            if best is None:
                return 'obtuse', E, h, M, log
            _, x, y = best
            H = h[y]
            if prev is not None and prev[0]:
                pass  # Lemma 8.2 checked below once we know whether this iteration drops
            if h[x] == h[y]:
                raise Reject('equal heights')
            S = [j for j in range(n) if 2 * h[j] <= H]
            if all(A[y][j] <= 0 for j in S):
                need(x not in S, 'close pair with x in S')
                R = A[x][y]
                Ms = sc.ident(n)
                if R == 1:
                    Ms[x][y] = -1
                elif R == 2:
                    t = H - h[x]
                    jj = h[x] // t
                    if h[x] - jj * t == 0:
                        raise Reject('pair division zero')
                    for r in range(n):
                        Ms[r][x] = (1 + jj) * (1 if r == x else 0) - jj * (1 if r == y else 0)
                        Ms[r][y] = -(jj + 2) * (1 if r == x else 0) + (jj + 1) * (1 if r == y else 0)
                else:
                    raise Reject('close pair R >= 3')
                log['cp'] += 1
                drop = True
            else:
                Ucall, eps, how = run_call(A, h, y, H, S, n, st, log, check)
                col = [eps * ((1 if r == y else 0) - Ucall[r]) for r in range(n)]
                Ms = sc.ident(n)
                for r in range(n):
                    Ms[r][y] = col[r]
                log['calls'] += 1
                drop = (how != 'exhausted')
            E2, h2, M2 = sc.change(E, h, M, Ms)
            need(all(v > 0 for v in h2), 'nonpositive height after write')
            need(h2[y] < H, 'target did not decrease')
            if not drop and 32 * h2[y] <= 31 * H:
                drop = True
            if drop:
                need(32 * h2[y] <= 31 * H, 'drop flag')
            # Lemma 8.2
            if check and prev is not None and prev[0]:
                need(drop or H >= prev[1], 'Lemma 8.2 fails')
            prev = (not drop, H)
            log['drops' if drop else 'nondrops'] += 1
            log['iters'] += 1
            need(all(E2[i][i] == 1 for i in range(n)), 'unit diagonal lost')
            E, h, M = E2, h2, M2
            need(log['iters'] <= 22 * n * Z + n * (22 * n * Z + 1), 'iteration bound')
    except Reject as ex:
        return 'reject: ' + str(ex), E, h, M, log


def run_call(A, h, y, H, S, n, st, log, check):
    Sset = set(S)
    Ucall = [0] * n
    p0 = {j: A[y][j] for j in S}
    hY = H
    nph = 0
    H0bits = max(1, max(h).bit_length())
    while True:
        nph += 1
        log['phases'] += 1
        log['maxph'] = max(log['maxph'], nph)
        T = [0] * n
        p = dict(p0)
        first = {}
        occ = []
        gocc = set()
        b = {}
        state = dict(hY=hY)

        def fire(i, a):
            need(a >= 1, 'nonpositive firing amount')
            if i not in first:
                first[i] = p[i]
            T[i] += a
            for j in S:
                p[j] -= a * A[j][i]
            state['hY'] -= a * h[i]

        def fire_vec(t):
            for i in S:
                if t.get(i, 0):
                    need(t[i] > 0, 'negative fold coefficient')
                    if i not in first:
                        first[i] = p[i]
                    T[i] += t[i]
            for j in S:
                p[j] -= sum(t.get(i, 0) * A[j][i] for i in S)
            state['hY'] -= sum(t.get(i, 0) * h[i] for i in S)

        def hcheck():
            v = state['hY']
            if v == 0:
                raise Reject('zero target height')
            if v < 0:
                if 2 * (-v) > H:
                    raise Reject('flip guard')
                return 'flip'
            if 32 * v <= 31 * H:
                return 'drop'
            return None

        def finish(how):
            for j in S:
                Ucall[j] += T[j]
            eps = -1 if how == 'flip' else 1
            return Ucall, eps, how

        def insert(j):
            b[j] = 1
            C = sc.comp_of(j, sorted(gocc | {j}), A)
            while True:
                Gb = {l: sum(A[l][mm] * b.get(mm, 0) for mm in C) for l in C}
                l = next((l for l in C if Gb[l] < 0), None)
                if l is None:
                    break
                if b[l] == 6:
                    gocc.add(j)
                    rep = 'indef'
                    if check:
                        GC = [[A[a][c] for c in C] for a in C]
                        need(not sc.is_psd(GC), 'growth: indefinite report on PSD set')
                    st['g_indef'] = st.get('g_indef', 0) + 1
                    return rep, C
                b[l] += 1
                st['g_incr'] = st.get('g_incr', 0) + 1
            gocc.add(j)
            rep = 'aff' if all(Gb[l] == 0 for l in C) else 'pd'
            if check:
                GC = [[A[a][c] for c in C] for a in C]
                if rep == 'pd':
                    need(sc.is_pd(GC), 'growth: PD report wrong')
                    need(all(b[c] <= 6 for c in C), 'PD least vector > 6')
                else:
                    need(sc.is_psd(GC) and not sc.is_pd(GC), 'growth: affine report wrong')
                    need(sc.kernel_pos(GC) == [b[c] for c in C], 'growth: b != primitive marks')
            st['g_' + rep] = st.get('g_' + rep, 0) + 1
            return rep, C

        def sort_comp(C):
            Gb = {l: sum(A[l][mm] * b.get(mm, 0) for mm in C) for l in C}
            if all(Gb[l] == 0 for l in C):
                d = {c: b[c] for c in C}
                if not any(p[c] > 0 for c in C):
                    return None
                L = -sum(d[c] * p[c] for c in C)
                g = sum(d[c] * h[c] for c in C)
                need(4 * g < state['hY'], 'Lemma 5.4: g < h(Y)/4 fails')
                if L > 0:
                    GJ = [[A[a][c] for c in C] for a in C]
                    dl = [d[c] for c in C]
                    pl = [p[c] for c in C]
                    t, q, corr, _ = fold(GJ, dl, pl)
                    need(all(v >= 0 for v in t) and all(v <= 0 for v in q), 'fold endpoint')
                    need(corr <= 96 * len(C) ** 2, 'fold 96 m^2')
                    res = plain_sort(GJ, pl, 20000)
                    if res is not None:
                        need(res[0] == t, 'in-loop fold != plain sort')
                        st['fold_cmp'] = st.get('fold_cmp', 0) + 1
                    st['folds'] = st.get('folds', 0) + 1
                    st['corr'] = st.get('corr', 0) + corr
                    fire_vec({c: t[k] for k, c in enumerate(C)})
                    return hcheck()
                i = min(c for c in C if p[c] > 0)
                k = (state['hY'] - 2 * h[i]) // (2 * g)
                need(k >= 1, 'fallback k >= 1 fails')
                hb = h[i] + k * g
                need(4 * hb > state['hY'] and 2 * hb <= state['hY'], 'fallback pivot height')
                a = p[i] - k * L
                need(a >= 1, 'fallback a >= 1')
                beta = {c: (1 if c == i else 0) + k * d[c] for c in C}
                fire_vec({c: a * beta[c] for c in C})
                r = hcheck()
                need(r is not None, 'fallback did not end the call')
                st['fallback'] = st.get('fallback', 0) + 1
                return r
            cnt = 0
            while True:
                l = next((l for l in C if p[l] > 0), None)
                if l is None:
                    break
                fire(l, p[l])
                cnt += 1
                need(cnt <= 4 * len(C) ** 2, 'PD sort > 4 m^2')
                st['pdfire'] = st.get('pdfire', 0) + 1
                r = hcheck()
                if r:
                    return r
            return None

        def end_reset():
            if check:
                GA = [[A[a][c] for c in occ] for a in occ]
                need(not sc.is_psd(GA), 'reset set is PSD')
                for j, pm in first.items():
                    need(p[j] >= pm - 2 * T[j], '(P2) fails')
                for j in S:
                    if p0[j] > 0:
                        need(p0[j] <= T[j], '(P3) fails')
                need(sum(T[j] * h[j] for j in S) < H, 'continuing phase height')
            log['resets'] += 1
            for j in S:
                Ucall[j] += T[j]
            return {j: p[j] for j in S}

        # 1. sweep
        A0 = [j for j in S if p0[j] > 0]
        if not A0:
            return finish('exhausted')
        reset = False
        for i in A0:
            need(p[i] > 0, 'sweep label not positive')
            fire(i, p[i])
            r = hcheck()
            if r:
                return finish(r)
        occ = list(A0)
        # 2. test and sort
        for j in A0:
            rep, C = insert(j)
            if rep == 'indef':
                reset = True
                break
        if not reset:
            for C in comps_of(occ, A):
                r = sort_comp(C)
                if r:
                    return finish(r)
            # 3. enlarge
            while True:
                cand = [j for j in S if j not in gocc and p[j] > 0]
                if not cand:
                    return finish('exhausted')
                few = [j for j in cand if sum(1 for c in gocc if A[j][c] != 0) <= 4]
                j = few[0] if few else cand[0]
                if not few and check:
                    st['five'] = st.get('five', 0) + 1
                fire(j, p[j])
                r = hcheck()
                if r:
                    return finish(r)
                occ.append(j)
                rep, C = insert(j)
                if not few:
                    need(rep == 'indef', 'five-neighbour certificate fails')
                if rep == 'indef':
                    reset = True
                    break
                r = sort_comp(C)
                if r:
                    return finish(r)
        # reset: next phase
        p0 = end_reset()
        hY = state['hY']
        need(hY > 0, 'continuing phase with nonpositive height')
        n_ = len(A)
        need(nph <= 9242 * n_ * H0bits + 231 * (H0bits + 8) + 1, 'phase bound')


# ------------------------------------------------------------------------------------------------------------------
# input families
# ------------------------------------------------------------------------------------------------------------------

def reset_instance(rng, n, w, reps):
    """Repeated resets: an edge of weight w >= 3 between nodes 0, 1; node 2 hangs at 0 and node 3 at 2.  The
    alternating root r = s_.. s_1 s_0 (e_2) (reps reflections across e_0, e_1) is positive with r_2 = 1, and column 3
    is replaced by the positive root s_r(e_3) = e_3 + r, whose simple height h_3 is huge, so descending it costs many
    phases without dropping below 31H/32.  (n = 3: column 2 replaced by r itself.)"""
    V = sc.ident(n)
    V[0][1] = -w
    V[0][2] = -1
    if n >= 4:
        V[2][3] = -1
    for j in range(4, n):
        V[rng.randrange(0, j)][j] = -1
    A = [[V[i][j] + V[j][i] for j in range(n)] for i in range(n)]
    hs = [rng.randint(1, 3) for _ in range(n)]
    r = [1 if t == 2 else 0 for t in range(n)]
    for k in range(reps):
        i = k % 2
        c = sum(r[a] * A[a][i] for a in range(n))
        r = [r[t] - (c if t == i else 0) for t in range(n)]
    need(all(v >= 0 for v in r), 'alternating root not positive')
    M = sc.ident(n)
    if n >= 4:
        hs[3] = 2 ** rng.choice([20, 60, 200])
        c = sum(A[3][a] * r[a] for a in range(n))
        y = [(1 if t == 3 else 0) - c * r[t] for t in range(n)]
        for t in range(n):
            M[t][3] = y[t]
    else:
        for t in range(n):
            M[t][2] = r[t]
    M = sc.hurwitz(rng, V, M, rng.randint(0, 2))
    U = sc.matmul(sc.transpose(M), sc.matmul(V, M))
    h = [sum(hs[t] * M[t][j] for t in range(n)) for j in range(n)]
    return V, hs, M, U, h


def part_b(rng, trials, stats):
    fam_stats = {}
    for n in range(3, 9):
        for fam in ['valid', 'affine', 'reset', 'random']:
            for _ in range(trials):
                if fam == 'valid':
                    V, hs, M, U, h = sc.valid_instance(rng, n, rng.choice(['random', 'tree']), rng.randint(2, 6 * n),
                                                       rng.choice([1, 5, 1000]))
                elif fam == 'affine':
                    V, hs, M, U, h = sc.affine_instance(rng, n, 2 ** rng.choice([4, 12, 40, 140]), rng.randint(0, 4))
                elif fam == 'reset':
                    V, hs, M, U, h = reset_instance(rng, n, rng.choice([3, 4, 7, 22, 100]), rng.randint(2, 12))
                else:
                    V, M = None, None
                    U = sc.ident(n)
                    for i in range(n):
                        for j in range(i + 1, n):
                            U[i][j] = rng.randint(-3, 3)
                    h = [rng.choice([-1, 1]) * rng.randint(1, 30) for _ in range(n)]
                if fam in ('valid', 'random'):
                    need(sc.check_upper(U), 'input not unitriangular')
                status, E, hh, Mf, log = phase_descend(U, h, M, stats)
                fs = fam_stats.setdefault(fam, dict(runs=0, iters=0, phases=0, resets=0, maxph=0, rejects=0,
                                                   obtuse=0))
                fs['runs'] += 1
                fs['iters'] += log['iters']
                fs['phases'] += log['phases']
                fs['resets'] += log['resets']
                fs['maxph'] = max(fs['maxph'], log['maxph'])
                if status.startswith('reject'):
                    fs['rejects'] += 1
                    need(fam == 'random', 'valid input rejected: ' + status)
                else:
                    fs['obtuse'] += 1
                    A = [[E[i][j] + E[j][i] for j in range(n)] for i in range(n)]
                    need(all(A[i][j] <= 0 for i in range(n) for j in range(n) if i != j), 'output not obtuse')
                    need(all(v > 0 for v in hh), 'output heights')
                    if V is not None:
                        need(sc.matmul(sc.transpose(Mf), sc.matmul(V, Mf)) == E, 'E != M^T V M')
                        cols = sorted(tuple(Mf[r][j] for r in range(n)) for j in range(n))
                        simples = sorted(tuple(1 if r == j else 0 for r in range(n)) for j in range(n))
                        need(cols == simples, 'valid output is not the simple system')
    return fam_stats


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 20261212
    rng = random.Random(seed)
    stats = dict(blocks=0, folds=0, corr=0, compared=0, plain_steps=0, maxcorr_ratio=Fraction(0))
    part_a(rng, trials, stats)
    print('part A (folds) passed:', {k: (str(v) if isinstance(v, Fraction) else v) for k, v in stats.items()})
    stats_b = {}
    fam = part_b(rng, max(1, trials // 2), stats_b)
    print('part B (PHASE loop) passed:')
    for k, v in sorted(fam.items()):
        print('  ', k, v)
    print('   internal:', stats_b)
    # part C: the affine-string family with the seed of PHASE-DESCENT's table (exercises the L <= 0 fallback and the
    # five-neighbour certificate)
    rng3 = random.Random(3714)
    stats_c = {}
    runs = 0
    for n in range(3, 9):
        for _ in range(60):
            V, hs, M, U, h = sc.affine_instance(rng3, n, 2 ** rng3.choice([4, 12, 40, 140]), rng3.randint(0, 4))
            status, E, hh, Mf, log = phase_descend(U, h, M, stats_c)
            need(status == 'obtuse', 'valid input rejected: ' + status)
            cols = sorted(tuple(Mf[r][j] for r in range(n)) for j in range(n))
            need(cols == sorted(tuple(1 if r == j else 0 for r in range(n)) for j in range(n)), 'not simple')
            runs += 1
            stats_c['writes'] = stats_c.get('writes', 0) + log['iters']
    print('part C (affine strings, seed 3714) passed: runs', runs, stats_c)
    print('all checks passed')


if __name__ == '__main__':
    main()
