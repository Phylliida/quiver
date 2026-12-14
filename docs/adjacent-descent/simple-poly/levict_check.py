#!/usr/bin/env python3
"""Exact checks for LEVICT-PROOF.md (persistent sorting by local eviction; integers and fractions only).

Run:  /run/current-system/sw/bin/python3 -I levict_check.py [trials=60] [seed=74841]   (about 2.5 minutes)

Imports phase_check.py / sdesc_check.py read-only (generators, exact matrix tests, the rounded fold, plain sorts).

Part A (full runs of the rule LEVICT of LEVICT-PROOF §0.2, with its own outer loop identical to PHASE's):
  valid frames (random models + Hurwitz words), affine strings, alternating resets, arbitrary triangular trials,
  dense stars (ranks 8..30), tall affine strings and theta graphs (continuing large folds).  Checked at run time:
  valid inputs never reject and return the simple system with E = M^T V M (and so does PHASE on the same input);
  invariants (I1)-(I3) at every selection time; the exterior pairing formula p_j = beta_j - sum_i G_ji W_i;
  snapshot positivity (Lemma 3.3) and the service delay <= 2n admissions (Lemma 3.4); events <= n-2+k in every
  window of k admissions (Lemma 3.5); witnesses: connected, contain x, size <= 10, not PSD, star weights
  G v <= -1, ball-shrunk sets inclusion-minimal (Lemma 3.2); for star witnesses (R3) P(Y)h(Y) < h(b) and
  0 < V <= 9240u (Lemma 5.1); PD sorts: coordinate endpoint = plain positive play in random order (Lemma 2.1),
  commit/replay (Lemma 2.3); folds: coordinate sort = rounded fold = plain sort (Theorem 6.3, Lemma 6.4), at most
  five runs (Lemma 6.5), large folds have min t > 64 m L (Lemma 7.2), small ones sum|X| <= 16m and the bucket merge
  (Lemma 8.1); trackers of continuing large folds: (xi, delta) < 4m and V_J nonincreasing (Lemma 7.5), and for a
  later continuing large fold in the tracking range with intersecting support: different support => nu' < 9/64 nu,
  same support => nu' <= nu, and same support without a slot drop => L' < L/16 (Lemma 7.6); event and admission
  counts against 2^25 n^3 Z and (n-1) N_it + 9 #events.
Part B (coordinate sorts, seed 87413): A_m, D_m, A~, D~ through 54 Euclidean coordinates, compared with plain
  positive sorting and the rounded fold (totals and final functional), Lemma 7.2 on large sorts, Lemma 8.1 on small.
Part C (box argument, seed 90541): sorted functionals on A~/D~ blocks perturbed by positive inside firings and
  nonnegative exterior raises; checks Phi <= L - L' on the box, |lambda|_inf <= L, and large => L' < L/16.
"""
import os
import sys
import random
import math
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sdesc_check as sc  # noqa: E402
import phase_check as pc  # noqa: E402

need = pc.need
Fail = pc.Fail


class Reject(Exception):
    pass


# ----------------------------------------------------------------------------------------------------------------
# exact linear algebra and graph helpers
# ----------------------------------------------------------------------------------------------------------------

def psd(G):
    """Exact PSD test of a symmetric rational matrix (LDL^T without pivoting)."""
    k = len(G)
    M = [[Fraction(x) for x in r] for r in G]
    for a in range(k):
        piv = M[a][a]
        if piv < 0:
            return False
        if piv == 0:
            if any(M[a][j] != 0 for j in range(a + 1, k)):
                return False
            continue
        for i in range(a + 1, k):
            if M[i][a] != 0:
                f = M[i][a] / piv
                for j in range(a + 1, k):
                    M[i][j] -= f * M[a][j]
    return True


def sub(A, nodes):
    return [[A[a][b] for b in nodes] for a in nodes]


def psd_set(A, nodes):
    return psd(sub(A, sorted(nodes)))


def comp(A, nodes, start):
    nodes = set(nodes)
    seen = {start}
    st = [start]
    while st:
        u = st.pop()
        for v in nodes:
            if v not in seen and A[u][v] != 0:
                seen.add(v)
                st.append(v)
    return seen


def connected(A, nodes):
    nodes = set(nodes)
    return not nodes or comp(A, nodes, next(iter(nodes))) == nodes


def solve(C, rhs):
    return pc.gauss_solve(C, rhs)


def growth(A, C):
    """Clear-at-7 growth vector from b = 1 on the connected set C (PHASE-PROOF Cor. 2.5).
    Returns ('indef', None) or ('pd'|'aff', b)."""
    C = sorted(C)
    b = {c: 1 for c in C}
    while True:
        Gb = {l: sum(A[l][c] * b[c] for c in C) for l in C}
        l = next((l for l in C if Gb[l] < 0), None)
        if l is None:
            break
        if b[l] == 6:
            return 'indef', None
        b[l] += 1
    return ('aff' if all(Gb[l] == 0 for l in C) else 'pd'), b


# ----------------------------------------------------------------------------------------------------------------
# type identification and coordinate sorts (LEVICT-PROOF §6)
# ----------------------------------------------------------------------------------------------------------------

def nbrs(A, J, v):
    return [u for u in J if u != v and A[u][v] != 0]


def path_from(A, J, start, avoid=()):
    out = [start]
    prev = None
    cur = start
    while True:
        nx = [u for u in nbrs(A, J, cur) if u != prev and u not in avoid and u not in out]
        if not nx:
            return out
        prev, cur = cur, nx[0]
        out.append(cur)


def identify(A, J, affine):
    """Returns (type, lab) with lab[i] = label of alpha_i in the model of §6, or ('other', None)."""
    J = sorted(J)
    m = len(J)
    if any(A[a][b] == -2 for a in J for b in J if a != b):
        return 'other', None
    deg = {v: len(nbrs(A, J, v)) for v in J}
    br = [v for v in J if deg[v] >= 3]
    if affine:
        if m >= 3 and all(deg[v] == 2 for v in J):
            o = J[0]
            nb = nbrs(A, J, o)
            cyc = [o] + path_from(A, J, nb[0], avoid=(o,))
            if len(cyc) != m:
                return 'other', None
            return 'At', cyc  # lab[0] = o, lab[1..m-1] around the cycle
        if m == 5 and len(br) == 1 and deg[br[0]] == 4:
            c = br[0]
            lv = nbrs(A, J, c)
            return 'Dt', [lv[0], lv[1], c, lv[2], lv[3]]
        if len(br) == 2 and all(deg[v] == 3 for v in br):
            c1, c2 = br
            l1 = [u for u in nbrs(A, J, c1) if deg[u] == 1]
            l2 = [u for u in nbrs(A, J, c2) if deg[u] == 1]
            if len(l1) == 2 and len(l2) == 2:
                mid = path_from(A, J, c1, avoid=tuple(l1 + l2))
                if mid[-1] != c2 or len(mid) + 4 != m:
                    return 'other', None
                return 'Dt', [l1[0], l1[1]] + mid + [l2[0], l2[1]]
        return 'other', None
    if all(deg[v] <= 2 for v in J):
        end = next(v for v in J if deg[v] <= 1)
        pth = path_from(A, J, end)
        if len(pth) != m:
            return 'other', None
        return 'A', [None] + pth
    if len(br) == 1 and deg[br[0]] == 3:
        c = br[0]
        lv = [u for u in nbrs(A, J, c) if deg[u] == 1]
        if len(lv) >= 2:
            rest = [u for u in nbrs(A, J, c) if u not in lv[:2]]
            arm = path_from(A, J, rest[0], avoid=(c,))
            lab = [None] + list(reversed(arm)) + [c, lv[0], lv[1]]
            if len(lab) - 1 != m:
                return 'other', None
            return 'D', lab
    return 'other', None


def lam_A(pf):
    """lambda (length len(pf)+1) with lambda_i - lambda_{i+1} = pf_i, sum zero."""
    P = [Fraction(0)]
    for v in pf:
        P.append(P[-1] - v)
    c = sum(P) / len(P)
    return [x - c for x in P]


def lam_D(pf):
    """lambda (length r = len(pf)) for D_r: pf[0..r-2] differences, pf[r-1] = lambda_{r-1} + lambda_r."""
    r = len(pf)
    lam = [Fraction(0)] * r
    lam[r - 1] = Fraction(pf[r - 1] - pf[r - 2], 2)
    for i in range(r - 2, -1, -1):
        lam[i] = lam[i + 1] + pf[i]
    return lam


def q_A(lam):
    return [lam[i] - lam[i + 1] for i in range(len(lam) - 1)]


def q_D(lam):
    r = len(lam)
    return [lam[i] - lam[i + 1] for i in range(r - 1)] + [lam[r - 2] + lam[r - 1]]


def signed_sort(rho):
    r = len(rho)
    a = sorted((abs(x) for x in rho), reverse=True)
    nu = sum(1 for x in rho if x < 0)
    if a[-1] == 0:
        eps = 1
    else:
        eps = 1 if (r - 1) % 2 == nu % 2 else -1
    return [-x for x in a[:-1]] + [eps * a[-1]]


def runs(seq):
    out = [[seq[0]]]
    for x in seq[1:]:
        if x >= out[-1][-1]:
            out[-1].append(x)
        else:
            out.append([x])
    return out


def merge(a, b, key, stats):
    out = []
    i = j = 0
    while i < len(a) and j < len(b):
        if key(a[i]) <= key(b[j]):
            out.append(a[i])
            i += 1
        else:
            out.append(b[j])
            j += 1
    out += a[i:] + b[j:]
    stats['moves'] += len(out)
    return out


def bucket_merge(X, kind, stats):
    """Lemma 8.1: sorted list of residual keys of X (kind 'At': fractional parts; 'Dt': |X - round(X)|),
    computed from the monotone runs of X by buckets.  Returns (sorted keys, participations, bound)."""
    if kind == 'At':
        bkt = lambda x: math.floor(x)
        key = lambda x: x - math.floor(x)
    else:
        bkt = lambda x: math.floor(x + Fraction(1, 2))
        key = lambda x: abs(x - math.floor(x + Fraction(1, 2)))
    buckets = {}
    for run in runs(X):
        stretch = {}
        for x in run:
            stretch.setdefault(bkt(x), []).append(x)
        for b, lst in stretch.items():
            if kind == 'At':
                lists = [lst]
            else:
                neg = [x for x in lst if x - b < 0]
                pos = [x for x in lst if x - b >= 0]
                lists = [list(reversed(neg)), pos]  # |rho| nondecreasing in both
            for L_ in lists:
                ks = [key(x) for x in L_]
                need(all(ks[i] <= ks[i + 1] for i in range(len(ks) - 1)), 'stretch not monotone')
                if L_:
                    buckets.setdefault(b, []).append(L_)
    st = dict(moves=0)
    per = {}
    for b, lists in buckets.items():
        cur = []
        for L_ in lists:
            cur = merge(cur, L_, key, st)
        per[b] = cur
    st['moves'] = 0
    res = []
    for b in sorted(per, key=lambda b: (-abs(b), b)):
        res = merge(res, per[b], key, st)
    bound = sum(2 * abs(bkt(x)) + 2 for x in X)
    stats['bm'] = stats.get('bm', 0) + 1
    return [key(x) for x in res], st['moves'], bound


def coord_sort(G, typ, lab_idx, p, stats=None):
    """Coordinate sort on a block with Gram G (indexed 0..m-1), model order lab_idx (indices into G), functional p
    (list indexed like G).  Returns (t, q, info) with t, q lists indexed like G."""
    m = len(G)
    info = {}
    if typ in ('A', 'D'):
        order = lab_idx[1:]
        pf = [p[i] for i in order]
        lam = lam_A(pf) if typ == 'A' else lam_D(pf)
        info['runs'] = len(runs(lam))
        if typ == 'A':
            lam2 = sorted(lam)
            qf = q_A(lam2)
        else:
            lam2 = signed_sort(lam)
            qf = q_D(lam2)
        q = [None] * m
        for k, i in enumerate(order):
            q[i] = qf[k]
        rhs = [p[i] - q[i] for i in range(m)]
        t = solve([[Fraction(x) for x in r] for r in G], rhs)
        info['lam'], info['lam2'] = lam, lam2
        return t, q, info
    # affine
    d_model = None
    o = lab_idx[0]
    fin = lab_idx[1:]
    pf = [p[i] for i in fin]
    if typ == 'At':
        lam = lam_A(pf)
        r = len(lam)
        d_model = [1] * m
        theta = lambda v: v[0] - v[r - 1]
    else:
        lam = lam_D(pf)
        r = len(lam)
        d_model = [1, 1] + [2] * (r - 3) + [1, 1]
        theta = lambda v: v[0] + v[1]
    dvec = [0] * m
    dvec[o] = 1
    for k, i in enumerate(fin):
        dvec[i] = d_model[k + 1]
    L = -sum(dvec[i] * p[i] for i in range(m))
    need(L > 0, 'coord fold with L <= 0')
    need(p[o] == -L - theta(lam), 'p_0 != -L - lambda.theta')
    X = [x / L for x in lam]
    info['runs'] = len(runs(lam))
    info['norm2'] = sum(x * x for x in lam)
    info['large'] = info['norm2'] > 256 * m * L * L
    if typ == 'At':
        fl = [math.floor(x) for x in X]
        f = [x - math.floor(x) for x in X]
        s = sum(f)
        need(s.denominator == 1 and 0 <= s < r, 'fractional sum')
        s = int(s)
        idx = sorted(range(r), key=lambda i: (-f[i], i))[:s]
        k = [fl[i] + (1 if i in idx else 0) for i in range(r)]
        need(sum(k) == 0, 'translation not in root lattice')
        rho = [X[i] - k[i] for i in range(r)]
        need(max(rho) - min(rho) <= 1, 'range > 1')
        Xp = sorted(rho)
        if not info['large'] and stats is not None:
            keys, mv, bd = bucket_merge(X, 'At', stats)
            need(keys == sorted(f), 'bucket merge (A) wrong')
            need(mv <= bd, 'bucket merge cost')
            need(sum(abs(x) for x in X) <= 16 * m, 'small sort sum|X| > 16m')
        qf = q_A([L * x for x in Xp])
        q0 = -L - L * theta(Xp)
    else:
        k = [math.floor(x + Fraction(1, 2)) for x in X]
        rho = [X[i] - k[i] for i in range(r)]
        if sum(k) % 2:
            istar = max(range(r), key=lambda i: (abs(rho[i]), -i))
            k[istar] += 1 if rho[istar] >= 0 else -1
            rho[istar] = X[istar] - k[istar]
        need(sum(k) % 2 == 0, 'odd translation')
        a2 = sorted((abs(x) for x in rho), reverse=True)
        need(a2[0] + a2[1] <= 1, 'two largest residuals > 1')
        if not info['large'] and stats is not None:
            keys, mv, bd = bucket_merge(X, 'Dt', stats)
            kk = sorted(abs(x - math.floor(x + Fraction(1, 2))) for x in X)
            need(keys == kk, 'bucket merge (D) wrong')
            need(mv <= bd, 'bucket merge cost')
            need(sum(abs(x) for x in X) <= 16 * m, 'small sort sum|X| > 16m')
        Xp = signed_sort(rho)
        qf = q_D([L * x for x in Xp])
        q0 = -L - L * theta(Xp)
    need(max(abs(x) for x in Xp) <= 1, '|lambda\'|_inf > L')
    q = [None] * m
    q[o] = q0
    for kk_, i in enumerate(fin):
        q[i] = qf[kk_]
    need(all(x <= 0 for x in q), 'coordinate sort not <= 0')
    # totals (Lemma 6.4): w_o = 0, solve on F, then c by the norm identity
    Fi = fin
    GFF = [[Fraction(G[a][b]) for b in Fi] for a in Fi]
    wF = solve(GFF, [p[i] - q[i] for i in Fi])
    w = [Fraction(0)] * m
    for kk_, i in enumerate(Fi):
        w[i] = wF[kk_]
    Gw = [sum(G[i][j] * w[j] for j in range(m)) for i in range(m)]
    c = (sum(p[i] * w[i] for i in range(m)) - Fraction(1, 2) * sum(w[i] * Gw[i] for i in range(m))) / L
    t = [w[i] + c * dvec[i] for i in range(m)]
    info['L'], info['d'] = L, dvec
    return t, q, info


def check_coord_result(G, p, t, q, what):
    m = len(G)
    need(all(isinstance(x, int) or x.denominator == 1 for x in t), what + ': total not integral')
    t = [int(x) for x in t]
    need(all(x >= 0 for x in t), what + ': negative total')
    Gt = pc.Gvec(G, t)
    need(all(q[i] == p[i] - Gt[i] for i in range(m)), what + ': q != p - G t')
    return t


# ----------------------------------------------------------------------------------------------------------------
# the LEVICT call (LEVICT-PROOF §0.2) with run-time checks
# ----------------------------------------------------------------------------------------------------------------

def find_witness(A, res, x, st):
    """§8.1 witness choice: star if x has >= 5 resident neighbours, else the one-pass-shrunk radius-9 ball."""
    rn = [i for i in sorted(res) if A[x][i] != 0]
    if len(rn) >= 5:
        K = [x] + rn[:5]
        v = {x: 9}
        for i in rn[:5]:
            v[i] = 4
        for l in K:
            need(sum(v[i] * A[i][l] for i in K) <= -1, 'star witness weights')
        st['star'] = st.get('star', 0) + 1
        return K, v
    # ball of radius 9 in the graph of res + {x}
    nodes = set(res) | {x}
    dist = {x: 0}
    frontier = [x]
    while frontier:
        nf = []
        for u in frontier:
            if dist[u] == 9:
                continue
            for w in nodes:
                if w not in dist and A[u][w] != 0:
                    dist[w] = dist[u] + 1
                    nf.append(w)
        frontier = nf
    ball = set(dist)
    need(not psd_set(A, ball), 'radius-9 ball is PSD although the enlargement is not')
    for u in sorted(ball):
        if u != x and not psd_set(A, ball - {u}):
            ball.remove(u)
    K = sorted(ball)
    need(x in K and len(K) <= 10 and connected(A, K), 'shrunk witness shape')
    for u in K:
        need(psd_set(A, set(K) - {u}), 'shrunk witness not minimal')
    st['ballw'] = st.get('ballw', 0) + 1
    return K, None


class Tracker:
    __slots__ = ('slot', 'J', 'd', 'm', 'L', 'nu', 'seg', 'V')


def levict_call(ctx, A, h, y, H, S, n):
    st = ctx['st']
    check = ctx['check']
    Sset = set(S)
    p = {j: A[y][j] for j in S}
    beta = dict(p)
    U = {j: 0 for j in S}
    hY = H
    res = set()
    W = {}
    first_p = {}
    k = 0
    snap, served = set(), set()
    pending = {}
    adm_events = []
    st['calls'] = st.get('calls', 0) + 1
    rng = ctx['rng']

    def fire_vec(t):
        nonlocal hY
        for i, a in t.items():
            if a:
                need(a > 0, 'negative fired coefficient')
                need(i in res, 'firing at a non-resident')
                U[i] += a
                W[i] += a
                hY -= a * h[i]
        for j in S:
            p[j] -= sum(a * A[j][i] for i, a in t.items() if a)

    def hcheck():
        if hY == 0:
            raise Reject('zero target height')
        if hY < 0:
            if 2 * (-hY) > H:
                raise Reject('flip guard')
            return 'flip'
        if 32 * hY <= 31 * H:
            return 'drop'
        return None

    def finish(how):
        if how == 'exhausted':
            need(not pending, 'exhausted with a pending positive label')
        # Lemma 3.5 on all windows
        E = adm_events
        for a in range(len(E)):
            tot = 0
            for b in range(a, min(len(E), a + 2 * n + 2)):
                tot += E[b]
                need(tot <= n - 2 + (b - a + 1), 'Lemma 3.5: too many events in a window')
        st['admissions'] = st.get('admissions', 0) + k
        need(k <= (n - 1) + 9 * sum(E), 'admissions per call > (n-1) + 9 E_c')
        eps = -1 if how == 'flip' else 1
        return {j: U[j] for j in S}, eps, how

    while True:
        # ---- selection time: invariants
        if check:
            need(psd_set(A, res), '(I1) resident set not PSD')
            for i in res:
                need(p[i] <= 0, '(I2) positive resident')
                need(W[i] >= 1 and p[i] >= 1 - 2 * W[i], '(I3) fails')
            for j in S:
                need(p[j] == beta[j] - sum(A[j][i] * W[i] for i in res), 'exterior pairing formula')
        pos = [j for j in S if p[j] > 0]
        for j in pos:
            if j not in pending:
                pending[j] = (k, p[j])
        for j, (k0, v0) in pending.items():
            need(p[j] >= v0, 'pending label lost pairing (Lemma 3.3)')
        if not pos:
            return finish('exhausted')
        if k % n == 0:
            snap = set(pos)
            served = set()
        uns = sorted(j for j in snap if j not in served)
        if uns:
            x = rng.choice(uns)
            need(p[x] > 0, 'service choice not positive (Lemma 3.3)')
        else:
            x = min(pos, key=lambda j: (sum(1 for i in res if A[j][i] != 0), j))
        # ---- pruning
        ev = 0
        while not psd_set(A, res | {x}):
            # growth test agrees (Cor. 2.5 from all-ones)
            C = comp(A, res | {x}, x)
            need(growth(A, C)[0] == 'indef', 'growth test misses indefiniteness')
            K, v = find_witness(A, res, x, st)
            need(x in K and len(K) <= 10 and connected(A, K) and not psd_set(A, K), 'witness shape')
            old = [i for i in K if i != x]
            need(old and all(i in res for i in old), 'old members not residents')
            if v is not None:
                # (R3) and Lemma 5.1 for the star witness on valid frames
                P = sum(v[i] * p[i] for i in K)
                hb = sum(v[i] * h[i] for i in K)
                if ctx['valid']:
                    need(P * hY < hb, '(R3) positivity fails')
                    jW = max(W[i] for i in old)
                    need(0 < hY * (4620 - P) <= 9240 * hY * jW, 'Lemma 5.1 fails')
            for i in old:
                for j in S:
                    beta[j] -= A[j][i] * W[i]
                del W[i]
                res.remove(i)
            ev += 1
            st['events'] = st.get('events', 0) + 1
            if res:
                st['events_nonempty'] = st.get('events_nonempty', 0) + 1
            need(ev <= n - 1, 'too many events in one admission')
        if check:
            C = comp(A, res | {x}, x)
            need(growth(A, C)[0] != 'indef', 'growth test: false indefinite')
        adm_events.append(ev)
        # ---- admission
        res.add(x)
        W[x] = 0
        served.add(x)
        k0, v0 = pending.pop(x)
        need(k - k0 <= 2 * n - 1, 'service delay > 2n admissions (Lemma 3.4)')
        st['maxdelay'] = max(st.get('maxdelay', 0), k - k0 + 1)
        need(p[x] >= v0 >= 1, 'entrant pairing')
        fire_vec({x: p[x]})
        k += 1
        r = hcheck()
        if r:
            return finish(r)
        # ---- sort the new component
        J = sorted(comp(A, res, x))
        need(psd_set(A, J), 'component J not PSD')
        rep, bvec = growth(A, J)
        need(rep != 'indef', 'growth on J')
        idx = {c: i for i, c in enumerate(J)}
        GJ = sub(A, J)
        pJ = [p[c] for c in J]
        if rep == 'pd':
            npos = sum(1 for c in J if p[c] > 0)
            need(npos <= 4, 'more than four positive entries (Lemma 6.5)')
            if npos == 0:
                continue
            typ, lab = identify(A, J, False)
            if typ in ('A', 'D'):
                t, q, info = coord_sort(GJ, typ, [None] + [idx[c] for c in lab[1:]], pJ)
                need(info['runs'] <= 5, 'more than five runs (Lemma 6.5)')
                t = check_coord_result(GJ, pJ, t, q, 'PD coord')
                st['pd_coord'] = st.get('pd_coord', 0) + 1
            else:
                res0 = pc.plain_sort(GJ, pJ, 10 ** 6)
                need(res0 is not None, 'PD play too long')
                t = res0[0]
                st['pd_other'] = st.get('pd_other', 0) + 1
            # uniqueness: random-order positive play gives the same total (Lemma 2.1)
            qq, RR, steps = list(pJ), [0] * len(J), 0
            while True:
                cand = [i for i in range(len(J)) if qq[i] > 0]
                if not cand:
                    break
                i = rng.choice(cand)
                a = qq[i]
                RR[i] += a
                for jj in range(len(J)):
                    qq[jj] -= a * GJ[jj][i]
                steps += 1
                need(steps <= 4 * len(J) ** 2, 'PD play > 4 m^2')
            need(RR == list(t), 'PD endpoint not unique (Lemma 2.1)')
            hend = hY - sum(t[i] * h[c] for i, c in enumerate(J))
            if 32 * hend > 31 * H:
                fire_vec({c: t[i] for i, c in enumerate(J)})
                st['pd_commit'] = st.get('pd_commit', 0) + 1
                need(all(p[c] <= 0 for c in J), 'PD commit not sorted')
            else:
                st['pd_replay'] = st.get('pd_replay', 0) + 1
                while True:
                    l = next((c for c in J if p[c] > 0), None)
                    need(l is not None, 'replay reached the endpoint without a stop (Lemma 2.3)')
                    fire_vec({l: p[l]})
                    r = hcheck()
                    if r:
                        return finish(r)
            continue
        # affine
        dJ = [bvec[c] for c in J]
        need(sc.kernel_pos(GJ) == dJ, 'growth b != primitive null vector')
        L = -sum(dJ[i] * pJ[i] for i in range(len(J)))
        if L > 0:
            t_ref, q_ref, corr, _ = pc.fold(GJ, dJ, pJ)
            typ, lab = identify(A, J, True)
            info = None
            if typ in ('At', 'Dt'):
                t, q, info = coord_sort(GJ, typ, [idx[c] for c in lab], pJ, st)
                need(info['runs'] <= 5, 'more than five runs (Lemma 6.5)')
                t = check_coord_result(GJ, pJ, t, q, 'affine coord')
                need(t == t_ref and q == q_ref, 'coordinate fold != rounded fold')
                st['aff_coord'] = st.get('aff_coord', 0) + 1
                if info['large']:
                    need(min(t) > 64 * len(J) * L, 'Lemma 7.2: large fold min t <= 64 m L')
            else:
                t = t_ref
                st['aff_other'] = st.get('aff_other', 0) + 1
            if max(abs(v) for v in pJ) <= 3000:
                res0 = pc.plain_sort(GJ, pJ, 200000)
                if res0 is not None:
                    need(res0[0] == list(t), 'fold != plain sort')
            fire_vec({c: t[i] for i, c in enumerate(J)})
            r = hcheck()
            if info is not None and info['large']:
                st['large'] = st.get('large', 0) + 1
                if r is None:
                    st['large_cont'] = st.get('large_cont', 0) + 1
                    st['incid'] = st.get('incid', 0) + len(J)
                    large_tracker_event(ctx, y, J, dJ, L, hY, p)
            if r:
                return finish(r)
            need(all(p[c] <= 0 for c in J), 'fold not sorted')
        elif any(v > 0 for v in pJ):
            i0 = min(c for c in J if p[c] > 0)
            g = sum(dJ[ii] * h[c] for ii, c in enumerate(J))
            need(4 * g < hY, 'Lemma 5.4: g < h(Y)/4')
            kk = (hY - 2 * h[i0]) // (2 * g)
            need(kk >= 1, 'fallback k >= 1')
            a = p[i0] - kk * L
            need(a >= 1, 'fallback a >= 1')
            fire_vec({c: a * ((1 if c == i0 else 0) + kk * dJ[ii]) for ii, c in enumerate(J)})
            r = hcheck()
            need(r is not None, 'fallback did not end the call')
            st['fallback'] = st.get('fallback', 0) + 1
            return finish(r)


# ---- trackers of continuing large folds (Lemmas 7.5, 7.6) ------------------------------------------------------

def large_tracker_event(ctx, slot, J, dJ, L, hY, p):
    st = ctx['st']
    m = len(J)
    nu = hY * (8 * m + L)
    Jset = frozenset(J)
    for T in ctx['trackers']:
        if T.slot != slot:
            continue
        pair = sum(T.d[c] * p[c] for c in T.J)  # (xi, delta)
        need(pair < 4 * T.m, 'Lemma 7.5(a): (xi, delta) >= 4m')
        V = hY * (8 * T.m - pair)
        need(V <= T.V, 'Lemma 7.5(b): V_J increased')
        T.V = V
        if not (Jset & T.J):
            continue
        if Jset != T.J:
            need(64 * nu < 9 * T.nu, 'Lemma 7.6(b): nu\' >= 9/64 nu')
            st['l76b'] = st.get('l76b', 0) + 1
        else:
            need(nu <= T.nu, 'Lemma 7.6(a)')
            if T.seg == ctx['seg'].get(slot, 0):
                need(16 * L < T.L, 'Lemma 7.6(c): L\' >= L/16')
                st['l76c'] = st.get('l76c', 0) + 1
            st['l76a'] = st.get('l76a', 0) + 1
    T = Tracker()
    T.slot, T.J, T.m, T.L, T.nu = slot, Jset, m, L, nu
    T.d = {c: dJ[i] for i, c in enumerate(J)}
    T.seg = ctx['seg'].get(slot, 0)
    T.V = nu
    ctx['trackers'].append(T)


def trackers_after_write(ctx, changed, A, h):
    alive = []
    for T in ctx['trackers']:
        if any(c in changed for c in T.J) or any(h[T.slot] < 2 * h[c] for c in T.J):
            continue
        pair = sum(T.d[c] * A[T.slot][c] for c in T.J)
        need(pair < 4 * T.m, 'Lemma 7.5(a) at a write')
        V = h[T.slot] * (8 * T.m - pair)
        need(V <= T.V, 'Lemma 7.5(b) at a write')
        T.V = V
        alive.append(T)
    ctx['trackers'] = alive


# ---- outer loop (identical to PHASE's, phase_check.phase_descend) ----------------------------------------------

def levict_descend(U, h0, M=None, st=None, valid=False, rng=None, check=True):
    n = len(U)
    st = st if st is not None else {}
    ctx = dict(st=st, check=check, valid=valid, rng=rng or random.Random(1), trackers=[], seg={})
    log = dict(iters=0, calls=0, cp=0, events0=st.get('events', 0), adm0=st.get('admissions', 0))
    if any(v == 0 for v in h0):
        return 'reject-zero', None, None, None, log
    sg = [[(-1 if h0[j] < 0 else 1) if i == j else 0 for j in range(n)] for i in range(n)]
    E, h, M = sc.change(U, list(h0), M, sg)
    H0 = max(abs(v) for v in h0)
    Z = H0.bit_length()
    log['Z'] = Z
    Nit = 22 * n * Z + n * (22 * n * Z + 1)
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
            if h[x] == h[y]:
                raise Reject('equal heights')
            S = [j for j in range(n) if 2 * h[j] <= H]
            if all(A[y][j] <= 0 for j in S):
                R = A[x][y]
                Ms = sc.ident(n)
                if R == 1:
                    Ms[x][y] = -1
                    changed = {y}
                elif R == 2:
                    t = H - h[x]
                    jj = h[x] // t
                    if h[x] - jj * t == 0:
                        raise Reject('pair division zero')
                    for r in range(n):
                        Ms[r][x] = (1 + jj) * (1 if r == x else 0) - jj * (1 if r == y else 0)
                        Ms[r][y] = -(jj + 2) * (1 if r == x else 0) + (jj + 1) * (1 if r == y else 0)
                    changed = {x, y}
                else:
                    raise Reject('close pair R >= 3')
                log['cp'] += 1
            else:
                Ucall, eps, how = levict_call(ctx, A, h, y, H, S, n)
                Ms = sc.ident(n)
                for r in range(n):
                    Ms[r][y] = eps * ((1 if r == y else 0) - Ucall.get(r, 0))
                log['calls'] += 1
                changed = {y}
            hold = list(h)
            E, h, M = sc.change(E, h, M, Ms)
            need(all(v > 0 for v in h), 'nonpositive height after write')
            need(all(E[i][i] == 1 for i in range(n)), 'unit diagonal lost')
            for c in changed:
                if 32 * h[c] <= 31 * hold[c]:
                    ctx['seg'][c] = ctx['seg'].get(c, 0) + 1
            A2 = [[E[i][j] + E[j][i] for j in range(n)] for i in range(n)]
            trackers_after_write(ctx, changed, A2, h)
            log['iters'] += 1
            need(log['iters'] <= Nit, 'outer iteration bound')
    except Reject as ex:
        return 'reject: ' + str(ex), E, h, M, log
    finally:
        log['events'] = st.get('events', 0) - log['events0']
        log['admissions'] = st.get('admissions', 0) - log['adm0']
        log['Nit'] = Nit


# ----------------------------------------------------------------------------------------------------------------
# input families
# ----------------------------------------------------------------------------------------------------------------

def frame_from(V, hs, M, rng, hur):
    M = sc.hurwitz(rng, V, M, hur)
    n = len(V)
    U = sc.matmul(sc.transpose(M), sc.matmul(V, M))
    h = [sum(hs[t] * M[t][j] for t in range(n)) for j in range(n)]
    return V, hs, M, U, h


def raise_root(rng, A, start, steps, allowed):
    n = len(A)
    r = [1 if t == start else 0 for t in range(n)]
    for _ in range(steps):
        cand = [i for i in allowed if sum(r[a] * A[a][i] for a in range(n)) < 0]
        if not cand:
            break
        i = rng.choice(cand)
        c = sum(r[a] * A[a][i] for a in range(n))
        r[i] -= c
    return r


def star_instance(rng, n):
    """Dense star: center 0 with leaves 1..n-2 (indefinite for >= 5 leaves); node T = n-1 hangs at every leaf.
    Column T is replaced by e_T + c r for a raised positive root r of the star, with a huge height of T."""
    V = sc.ident(n)
    T = n - 1
    for j in range(1, T):
        V[0][j] = -1
        if rng.random() < 0.7:
            V[j][T] = -1
    A = [[V[i][j] + V[j][i] for j in range(n)] for i in range(n)]
    hs = [rng.randint(1, 4) for _ in range(n)]
    r = raise_root(rng, A, rng.randrange(1, T), rng.randint(4, 14), list(range(T)))
    c = sum(A[T][a] * r[a] for a in range(n))
    if c >= 0:
        V[1][T] = -1
        A = [[V[i][j] + V[j][i] for j in range(n)] for i in range(n)]
        c = sum(A[T][a] * r[a] for a in range(n))
    yv = [(1 if t == T else 0) - c * r[t] for t in range(n)]
    hs[T] = 2 ** rng.choice([20, 40, 80])
    M = sc.ident(n)
    for t in range(n):
        M[t][T] = yv[t]
    return frame_from(V, hs, M, rng, rng.randint(0, 2))


def tall_affine_instance(rng, n, q):
    """sdesc_check.affine_instance with the attached vertex v = m made tall (height 2^60..2^240), so that folds on
    the affine block keep the target above 31H/32: continuing large folds (L = 1, huge lambda)."""
    kind = rng.choice(['kron'] + (['cycle'] if n >= 4 else []) + (['star'] if n >= 6 else []))
    m = {'kron': 2, 'star': 5}.get(kind) or rng.randint(3, n - 1)
    V = sc.ident(n)
    if kind == 'kron':
        V[0][1] = -2
        d = [1, 1]
    elif kind == 'star':
        for j in range(1, 5):
            V[0][j] = -1
        d = [2, 1, 1, 1, 1]
    else:
        for j in range(m - 1):
            V[j][j + 1] = -1
        V[0][m - 1] = -1
        d = [1] * m
    V[m - 1][m] = -1
    for j in range(m + 1, n):
        V[rng.randrange(m, j)][j] = -1
    A = [[V[i][j] + V[j][i] for j in range(n)] for i in range(n)]
    hs = [rng.randint(1, 3) for _ in range(n)]
    dl = d + [0] * (n - m)
    y = [1 if r == m else 0 for r in range(n)]
    for it in range(1 + rng.randint(0, 3)):
        e = rng.randrange(m)
        qq = q if it == 0 else rng.randint(1, q)
        beta = [(1 if r == e else 0) + qq * dl[r] for r in range(n)]
        c = sum(y[a] * A[a][b] * beta[b] for a in range(n) for b in range(n))
        y = [y[r] - c * beta[r] for r in range(n)]
        if sum(hs[r] * y[r] for r in range(n)) < 0:
            y = [-v for v in y]
    hs[m] = 2 ** rng.choice([60, 120, 240])
    M = sc.ident(n)
    for r in range(n):
        M[r][m] = y[r]
    return frame_from(V, hs, M, rng, rng.randint(0, 3))


def theta_instance(rng, n, q):
    """Two cycles C1 = 0..a-1 and C2 sharing nodes 0,1 (theta graph); vertex T attached to both; T's column is
    reflected along long strings of both cycles; T is tall."""
    a = rng.randint(3, max(3, (n - 1) // 2))
    b = n - 1 - a  # extra nodes of C2
    if b < 1:
        return None
    V = sc.ident(n)
    for j in range(a - 1):
        V[j][j + 1] = -1
    V[0][a - 1] = -1
    c2 = [1] + list(range(a, a + b)) + [0]
    for i in range(len(c2) - 1):
        u, w = sorted((c2[i], c2[i + 1]))
        V[u][w] = -1
    T = n - 1
    V[a - 1][T] = -1
    if a + b - 1 < T:
        V[a + b - 1][T] = -1
    A = [[V[i][j] + V[j][i] for j in range(n)] for i in range(n)]
    d1 = [1 if t < a else 0 for t in range(n)]
    d2 = [1 if t in c2 else 0 for t in range(n)]
    yv = [1 if t == T else 0 for t in range(n)]
    for d, base in ((d1, rng.randrange(a)), (d2, rng.choice(c2[:-1]))):
        beta = [(1 if t == base else 0) + q * d[t] for t in range(n)]
        c = sum(yv[x] * A[x][z] * beta[z] for x in range(n) for z in range(n))
        yv = [yv[t] - c * beta[t] for t in range(n)]
    if all(v <= 0 for v in yv):
        yv = [-v for v in yv]
    if not all(v >= 0 for v in yv):
        return None
    hs = [rng.randint(1, 3) for _ in range(n)]
    hs[T] = 2 ** rng.choice([60, 120])
    M = sc.ident(n)
    for t in range(n):
        M[t][T] = yv[t]
    return frame_from(V, hs, M, rng, rng.randint(0, 2))


def check_output(status, E, hh, Mf, V, n, fam):
    need(not status.startswith('reject'), fam + ': valid input rejected: ' + status)
    A = [[E[i][j] + E[j][i] for j in range(n)] for i in range(n)]
    need(all(A[i][j] <= 0 for i in range(n) for j in range(n) if i != j), 'output not obtuse')
    need(all(v > 0 for v in hh), 'output heights')
    need(sc.matmul(sc.transpose(Mf), sc.matmul(V, Mf)) == E, 'E != M^T V M')
    cols = sorted(tuple(Mf[r][j] for r in range(n)) for j in range(n))
    simples = sorted(tuple(1 if r == j else 0 for r in range(n)) for j in range(n))
    need(cols == simples, fam + ': valid output is not the simple system')


def part_a(rng, trials, st):
    fam_stats = {}
    jobs = []
    for n in range(3, 9):
        for fam in ['valid', 'affine', 'reset', 'random', 'tallaff', 'theta']:
            for _ in range(trials):
                jobs.append((fam, n))
    for n in range(8, 31):
        jobs.append(('star', n))
    for fam, n in jobs:
        V = M = None
        if fam == 'valid':
            V, hs, M, U, h = sc.valid_instance(rng, n, rng.choice(['random', 'tree']), rng.randint(2, 6 * n),
                                               rng.choice([1, 5, 1000]))
        elif fam == 'affine':
            V, hs, M, U, h = sc.affine_instance(rng, n, 2 ** rng.choice([4, 12, 40, 140]), rng.randint(0, 4))
        elif fam == 'reset':
            V, hs, M, U, h = pc.reset_instance(rng, n, rng.choice([3, 4, 7, 22, 100]), rng.randint(2, 12))
        elif fam == 'tallaff':
            if n < 4:
                continue
            V, hs, M, U, h = tall_affine_instance(rng, n, 2 ** rng.choice([12, 40, 140]))
        elif fam == 'theta':
            if n < 6:
                continue
            inst = theta_instance(rng, n, 2 ** rng.choice([8, 30, 90]))
            if inst is None:
                continue
            V, hs, M, U, h = inst
        elif fam == 'star':
            V, hs, M, U, h = star_instance(rng, n)
        else:
            U = sc.ident(n)
            for i in range(n):
                for j in range(i + 1, n):
                    U[i][j] = rng.randint(-3, 3)
            h = [rng.choice([-1, 1]) * rng.randint(1, 30) for _ in range(n)]
        valid = fam != 'random'
        status, E, hh, Mf, log = levict_descend(U, h, M, st, valid=valid, rng=rng, check=(n <= 12))
        fs = fam_stats.setdefault(fam, dict(runs=0, writes=0, events=0, adm=0, rejects=0, obtuse=0, max_ev_ratio=Fraction(0)))
        fs['runs'] += 1
        fs['writes'] += log['iters']
        fs['events'] += log['events']
        fs['adm'] += log['admissions']
        Z = log.get('Z', 1)
        need(log['events'] < 2 ** 25 * n ** 3 * Z, 'event bound')
        need(log['admissions'] <= (n - 1) * log['Nit'] + 9 * log['events'], 'admission bound')
        fs['max_ev_ratio'] = max(fs['max_ev_ratio'], Fraction(log['events'], n ** 3 * Z))
        if status.startswith('reject'):
            fs['rejects'] += 1
            need(not valid, 'valid input rejected: ' + status)
        else:
            fs['obtuse'] += 1
            if V is not None:
                check_output(status, E, hh, Mf, V, n, fam)
                # PHASE on the same input returns the same simple system
                s2, E2, h2, M2, _ = pc.phase_descend(U, h, M, {}, check=False)
                check_output(s2, E2, h2, M2, V, n, fam + '/PHASE')
    return fam_stats


# ----------------------------------------------------------------------------------------------------------------
# Part B: coordinate sorts
# ----------------------------------------------------------------------------------------------------------------

def model_gram(typ, r):
    """Gram matrix of the model roots, node order = model order (affine: alpha_0 first)."""
    if typ == 'A':
        vecs = [[(1 if k == i else 0) - (1 if k == i + 1 else 0) for k in range(r)] for i in range(r - 1)]
    elif typ == 'D':
        vecs = [[(1 if k == i else 0) - (1 if k == i + 1 else 0) for k in range(r)] for i in range(r - 1)]
        vecs.append([1 if k >= r - 2 else 0 for k in range(r)])
    elif typ == 'At':
        vecs = [[-(1 if k == 0 else 0) + (1 if k == r - 1 else 0) for k in range(r)]]
        vecs += [[(1 if k == i else 0) - (1 if k == i + 1 else 0) for k in range(r)] for i in range(r - 1)]
    else:
        vecs = [[-1 if k < 2 else 0 for k in range(r)]]
        vecs += [[(1 if k == i else 0) - (1 if k == i + 1 else 0) for k in range(r)] for i in range(r - 1)]
        vecs.append([1 if k >= r - 2 else 0 for k in range(r)])
    G = [[sum(a * b for a, b in zip(u, v)) for v in vecs] for u in vecs]
    return G


def part_b(rng, count, st):
    done = dict(fin=0, aff=0, small=0, large=0, plain=0)
    for it in range(count):
        typ = ['A', 'D', 'At', 'Dt'][it % 4]
        r = rng.randint(4, 54)
        G = model_gram(typ, r)
        m = len(G)
        aff = typ in ('At', 'Dt')
        lab = list(range(m)) if aff else [None] + list(range(m))
        # functional with at most four positive entries (as in step 5) or arbitrary
        scale = rng.choice([1, 3, 20, 1000, 2 ** 40])
        p = [-rng.randint(0, scale) for _ in range(m)]
        npos = rng.choice([1, 2, 3, 4]) if rng.random() < 0.7 else m
        for i in rng.sample(range(m), min(npos, m)):
            p[i] = rng.randint(1, scale)
        if aff:
            d = [1] * m if typ == 'At' else [1, 1] + [2] * (m - 4) + [1, 1]
            L = rng.choice([1, 1, 2, 5, rng.randint(1, max(1, scale))])
            lev = sum(d[i] * p[i] for i in range(m))
            p[0] -= lev + L  # alpha_0 has mark 1
            need(-sum(d[i] * p[i] for i in range(m)) == L, 'level')
        t, q, info = coord_sort(G, typ, lab, p, st)
        t = check_coord_result(G, p, t, q, 'part B ' + typ)
        if aff:
            t_ref, q_ref, _, _ = pc.fold(G, d, p)
            need(t == t_ref and q == q_ref, 'part B: coordinate fold != rounded fold')
            done['aff'] += 1
            if info['large']:
                need(min(t) > 64 * m * info['L'], 'part B: Lemma 7.2')
                done['large'] += 1
            else:
                done['small'] += 1
        else:
            done['fin'] += 1
        if max(abs(x) for x in p) <= 1000:
            res0 = pc.plain_sort(G, p, 400000)
            if res0 is not None:
                need(res0[0] == t and res0[1] == q, 'part B: coordinate sort != plain sort')
                done['plain'] += 1
    return done


# ----------------------------------------------------------------------------------------------------------------
# Part C: the box argument of Lemma 7.6(c)
# ----------------------------------------------------------------------------------------------------------------

def part_c(rng, count):
    done = dict(walks=0, steps=0, large=0, box_checked=0)
    for it in range(count):
        typ = ['At', 'Dt'][it % 2]
        r = rng.randint(4, 9) if rng.random() < 0.5 else rng.randint(10, 30)
        G = model_gram(typ, r)
        m = len(G)
        d = [1] * m if typ == 'At' else [1, 1] + [2] * (m - 4) + [1, 1]
        L0 = rng.choice([16, 64, 1000, 2 ** 20])
        p = [rng.randint(-5 * L0, 5 * L0) for _ in range(m)]
        p[0] -= sum(d[i] * p[i] for i in range(m)) + L0
        t, q, _, _ = pc.fold(G, d, p)  # a sorted functional at level L0
        Bv = pc.B_set(G, d) if m <= 9 else None
        Lc = L0
        for _ in range(rng.randint(1, 60)):
            if rng.random() < 0.6 and any(v > 0 for v in q):
                k = rng.choice([i for i in range(m) if q[i] > 0])
                a = q[k]
                q = [q[j] - a * G[j][k] for j in range(m)]
            else:
                g = [0] * m
                cap = Lc // (4 * m) if it % 3 else Lc // 3  # every third walk drives the level down hard
                for j in rng.sample(range(m), rng.randint(1, 3)):
                    g[j] = rng.randint(0, max(1, cap))
                loss = sum(d[j] * g[j] for j in range(m))
                if Lc - loss < 1:
                    continue
                q = [q[j] + g[j] for j in range(m)]
                Lc -= loss
            done['steps'] += 1
            need(-sum(d[i] * q[i] for i in range(m)) == Lc, 'level bookkeeping')
            if Bv is not None:
                Phi = max([0] + [sum(q[i] * v[i] for i in range(m)) for v in Bv])
                need(Phi <= L0 - Lc, 'Lemma 7.6(c): Phi > L - L\'')
                done['box_checked'] += 1
            pf = q[1:]
            lam = lam_A(pf) if typ == 'At' else lam_D(pf)
            need(max(abs(x) for x in lam) <= L0, 'Lemma 7.6(c): |lambda|_inf > L')
            if sum(x * x for x in lam) > 256 * m * Lc * Lc:
                need(16 * Lc < L0, 'Lemma 7.6(c): large but L\' >= L/16')
                done['large'] += 1
        done['walks'] += 1
    return done


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 74841
    st = {}
    fam = part_a(random.Random(seed), trials, st)
    print('part A (LEVICT runs, seed %d) passed:' % seed)
    for k_, v in sorted(fam.items()):
        v = dict(v)
        v['max_ev_ratio'] = str(v['max_ev_ratio'])
        print('   ', k_, v)
    print('    internal:', {k_: v for k_, v in sorted(st.items())})
    stb = {}
    done = part_b(random.Random(87413), 1296, stb)
    print('part B (coordinate sorts, seed 87413) passed:', done, 'bucket merges:', stb.get('bm', 0))
    done = part_c(random.Random(90541), 168)
    print('part C (box argument, seed 90541) passed:', done)
    print('all checks passed')


if __name__ == '__main__':
    main()
