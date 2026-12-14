#!/usr/bin/env python3
"""Exact checks for LPB-PROOF.md (the phase bound linear in Z).  Integers and fractions only.

Run:  /run/current-system/sw/bin/python3 -I lpb_check.py [trials] [seed]

Imports phase_check.py and sdesc_check.py read-only (generators, exact PSD tests, the rounded fold).

Part A (affine blocks A~1..E~8, PHASE-PROOF/phase_check list):
  * Lemma 2.2: marks are concave along every simple path;
  * Lemma 2.3: exhaustive enumeration of all t >= 0 with t^T G t <= 6 and some t_j <= 3: max t_i <= the closed-form
    path bound d_i(3/d_j + 6/mu + mu/4 (1/d_j + 1/d_i - 2/mu)) <= 31.5, hence <= 31; the sum-of-squares identity;
  * endpoint identities on random folds (Q = t^T G t = 2 p^T t = -2 q^T t) and the implication
    Q <= 6  =>  some q_j <= -1 with t_j <= 3  and  t <= 31.
Part B (the PHASE rule of PhaseRule.lean, re-implemented with an event trace; every run is compared with
phase_check.phase_descend: same status, frame, heights, number of phases, resets and writes):
  * phase count Phi = #evaluations of Ctx.phase = #calls + #resets; max Phi / (n^3 Z) per family;
  * Lemma 2.4 at every flip: (Y, z) >= 2 and 2 h(z) < h(Y) (simple firing: 31 h(z) < 8H; fallback, fold: 4h(z) < h(Y));
  * Lemmas 3.1, 4.3, 4.4 with a witness (K, v) = a non-PSD component of the reset set, v its exact Perron
    vector (power iteration on 3I - G_K, integers): V(u) = h(u)(2W - P(u)), W = sum v (the proof's 4620 = 2*2310
    with 2310 = 231*10 >= sum v): tallness P < W before every step, V nonincreasing over every operation and
    write of the tracking range, the payment V(start) - V(end) >= h(Y_end) sum_K T' at later resets, and
    sum of u over later resets with the same charge label < V(Y_R);
  * Lemma 5.4 (at most n-1 overlapping groups per slot and time), Lemma 5.6 (anchor ratio, exact),
    Lemma 6.2 (segments <= g + (n-1) #slot drops), Lemma 6.7 (regular resets have T <= 5^9 M on K),
    Lemma 7.1 (at most 18480 regular resets per (group, charge label, scale)).
"""
import os
import sys
import math
import random
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sdesc_check as sc  # noqa: E402
import phase_check as pc  # noqa: E402

need = pc.need


def fmt(fr, digits=6):
    """Decimal string of a nonnegative Fraction using integer arithmetic only."""
    fr = Fraction(fr)
    q, r = divmod(fr.numerator * 10 ** digits, fr.denominator)
    s = str(q).rjust(digits + 1, '0')
    return s[:-digits] + '.' + s[-digits:]


# ======================================================================================================================
# Part A: affine blocks
# ======================================================================================================================

def edges_of(G):
    m = len(G)
    return [(a, b) for a in range(m) for b in range(a + 1, m) if G[a][b] != 0]


def simple_paths(G, j, i):
    m = len(G)
    out = []

    def rec(path):
        u = path[-1]
        if u == i:
            out.append(list(path))
            return
        for w in range(m):
            if w != u and G[u][w] != 0 and w not in path:
                path.append(w)
                rec(path)
                path.pop()
    rec([j])
    return out


def path_bound(d, path):
    """The closed form of Lemma 2.3 along one path j = path[0] -> i = path[-1]; also checks Lemma 2.2."""
    dl = [d[u] for u in path]
    for k in range(1, len(dl) - 1):
        need(dl[k - 1] + dl[k + 1] <= 2 * dl[k], 'Lemma 2.2: marks not concave on a path')
    mu = max(dl)
    for k in range(len(dl) - 1):
        if dl[k] == dl[k + 1]:
            need(dl[k] == mu, 'Lemma 2.2: flat edge below the maximum')
    tv = sum(abs(Fraction(1, dl[k]) - Fraction(1, dl[k + 1])) for k in range(len(dl) - 1))
    need(tv == Fraction(1, dl[0]) + Fraction(1, dl[-1]) - Fraction(2, mu), 'Lemma 2.2: total variation')
    dj, di = dl[0], dl[-1]
    if len(path) == 1:
        return Fraction(3)
    b = di * (Fraction(3, dj) + Fraction(6, mu) + Fraction(mu, 4) * (Fraction(1, dj) + Fraction(1, di) - Fraction(2, mu)))
    need(b <= Fraction(63, 2), 'closed form exceeds 31.5')
    return b


def enum_small(G, d, j):
    """All t in Z_{>=0}^m with t^T G t <= 6 and t_j <= 3 (DFS along a BFS tree from j, pruned by the edge terms of
    Lemma 2.1, which are all nonnegative)."""
    m = len(G)
    order, parent = [j], {j: None}
    k = 0
    while k < len(order):
        u = order[k]
        for w in range(m):
            if w not in parent and G[u][w] != 0:
                parent[w] = u
                order.append(w)
        k += 1
    need(len(order) == m, 'block not connected')
    pos = {u: k for k, u in enumerate(order)}
    E = edges_of(G)
    back = {u: [(a if b == u else b) for (a, b) in E if (a == u or b == u) and pos[a if b == u else b] < pos[u]]
            for u in order}
    t = [0] * m
    out = []

    def term(a, b):
        w = -G[a][b]
        return Fraction(w * (d[b] * t[a] - d[a] * t[b]) ** 2, d[a] * d[b])

    def rec(k, q):
        if k == m:
            Q = pc.Qf(G, t)
            need(Q == q, 'Lemma 2.1: sum of squares identity')
            out.append(list(t))
            return
        u = order[k]
        a = parent[u]
        lo = max(0, (d[u] * t[a]) // d[a] - 3 * d[u] - 1)
        hi = (d[u] * t[a]) // d[a] + 3 * d[u] + 1
        for val in range(lo, hi + 1):
            t[u] = val
            q2 = q + sum((term(b, u) for b in back[u]), Fraction(0))
            if q2 <= 6:
                rec(k + 1, q2)
        t[u] = 0

    for tj in range(4):
        t[j] = tj
        rec(1, Fraction(0))
    t[j] = 0
    return out


def part_a(rng, trials):
    st = dict(blocks=0, vectors=0, max_t=0, max_bound=Fraction(0), folds=0, small_Q=0, max_t_smallQ=0)
    for name, G, d in pc.affine_blocks():
        m = len(G)
        need(all(v <= 6 for v in d), 'mark > 6')
        st['blocks'] += 1
        for j in range(m):
            bounds = {}
            for i in range(m):
                bounds[i] = min(path_bound(d, P) for P in simple_paths(G, j, i))
            vecs = enum_small(G, d, j)
            st['vectors'] += len(vecs)
            for t in vecs:
                for i in range(m):
                    need(t[i] <= bounds[i], 'Lemma 2.3 bound violated in %s' % name)
                    st['max_t'] = max(st['max_t'], t[i])
            st['max_bound'] = max(st['max_bound'], max(bounds.values()))
        # random folds: endpoint identities and the implication of Lemma 2.4(b)
        for _ in range(trials):
            perm = list(range(m))
            rng.shuffle(perm)
            G2, d2 = pc.relabel(G, d, perm)
            if rng.random() < 0.5:
                scale = rng.choice([3, 10, 1000, 2 ** 40])
                p = [rng.randint(-scale, scale) for _ in range(m)]
            else:
                t0 = [rng.randint(0, 3) for _ in range(m)]
                q0 = [-rng.randint(0, 2) for _ in range(m)]
                p = [q0[a] + sum(G2[a][b] * t0[b] for b in range(m)) for a in range(m)]
            L = -sum(d2[a] * p[a] for a in range(m))
            if L <= 0:
                continue
            t, q, corr, _ = pc.fold(G2, d2, p)
            st['folds'] += 1
            need(all(v >= 0 for v in t) and all(v <= 0 for v in q), 'fold endpoint signs')
            Q = pc.Qf(G2, t)
            ptt = sum(p[a] * t[a] for a in range(m))
            qtt = sum(q[a] * t[a] for a in range(m))
            need(Q == 2 * ptt and Q == -2 * qtt, 'endpoint identity Q = 2p.t = -2q.t')
            need(-sum(d2[a] * q[a] for a in range(m)) == L, 'level preserved')
            if Q <= 6:
                st['small_Q'] += 1
                need(any(q[a] <= -1 and t[a] <= 3 for a in range(m)), 'no small coordinate')
                need(max(t) <= 31, 'Lemma 2.3 implication fails')
                st['max_t_smallQ'] = max(st['max_t_smallQ'], max(t))
    return st


# ======================================================================================================================
# Part B: the PHASE rule with an event trace (PhaseRule.lean, current coordinates)
# ======================================================================================================================

class Rej(Exception):
    pass


def hcheck(H, v):
    if v == 0:
        return 'rej'
    if v < 0:
        return 'rej' if H < 2 * (-v) else -1
    if 32 * v <= 31 * H:
        return 1
    return 'cont'


def run_call(A, h, y, H, n, rec):
    S = [j for j in range(n) if 2 * h[j] <= H]
    Sset = set(S)
    ops, phases = rec['ops'], rec['phases']

    def pv(W):
        return [A[y][j] - sum(W[l] * A[l][j] for l in range(n) if W[l]) for j in range(n)]

    def ht(W):
        return H - sum(h[l] * W[l] for l in range(n) if W[l])

    def do_op(W, dW, kind):
        W2 = list(W)
        for l, c in dW.items():
            W2[l] += c
        ops.append(dict(Wb=W, Wa=W2, dW=dW, kind=kind, ph=len(phases), pb=pv(W), pa=pv(W2), hb=ht(W), ha=ht(W2)))
        r = hcheck(H, ht(W2))
        if r == 'rej':
            raise Rej('height check')
        if r == 'cont':
            return ('cont', W2)
        return ('stop', W2, r)

    def fire(W, i):
        a = pv(W)[i]
        need(a > 0, 'firing a nonpositive label')
        return do_op(W, {i: a}, 'fire')

    def gb(b, l):
        return sum(A[l][mm] * b.get(mm, 0) for mm in b)

    def grow(Aset, b):
        b = dict(b)
        while True:
            l = next((l for l in range(n) if l in Aset and gb(b, l) < 0), None)
            if l is None:
                return ('ok', b)
            if b.get(l, 0) == 6:
                return ('indef',)
            b[l] = b.get(l, 0) + 1

    def comp(Aset, j):
        return sc.comp_of(j, sorted(Aset), A)

    def pd_sort(C, W):
        while True:
            p = pv(W)
            l = next((l for l in sorted(C) if p[l] > 0), None)
            if l is None:
                return ('cont', W)
            r = fire(W, l)
            if r[0] != 'cont':
                return r
            W = r[1]

    def aff_op(J, d, W):
        p = pv(W)
        if all(p[l] <= 0 for l in J):
            return ('cont', W)
        L = -sum(d[l] * p[l] for l in J)
        Jl = sorted(J)
        if L > 0:
            GJ = [[A[a][c] for c in Jl] for a in Jl]
            t, q, corr, _ = pc.fold(GJ, [d[c] for c in Jl], [p[c] for c in Jl])
            return do_op(W, {c: t[k] for k, c in enumerate(Jl) if t[k]}, 'fold')
        i = next(l for l in Jl if p[l] > 0)
        g = sum(d[l] * h[l] for l in Jl)
        k = (ht(W) - 2 * h[i]) // (2 * g)
        beta = {l: (1 if l == i else 0) + k * d[l] for l in Jl}
        a = sum(beta[l] * p[l] for l in Jl)
        return do_op(W, {l: a * beta[l] for l in Jl if a * beta[l]}, 'fallback')

    def sort_comp(C, b, W):
        if all(gb(b, l) == 0 for l in C):
            return aff_op(C, {l: b[l] for l in C}, W)
        return pd_sort(C, W)

    def enlarge(Aset, b, W):
        while True:
            p = pv(W)
            cand = [j for j in S if j not in Aset and p[j] > 0]
            if not cand:
                return ('stop', W, 1)
            few = [j for j in cand if sum(1 for mm in Aset if A[j][mm] != 0) <= 4]
            j = few[0] if few else cand[0]
            r = fire(W, j)
            if r[0] != 'cont':
                return r
            W1 = r[1]
            A2 = Aset | {j}
            b2 = dict(b)
            b2[j] = 1
            g = grow(A2, b2)
            if g[0] == 'indef':
                return ('reset', W1, A2)
            r = sort_comp(comp(A2, j), g[1], W1)
            if r[0] != 'cont':
                return r
            Aset, b, W = A2, g[1], r[1]

    def phase(W):
        p = pv(W)
        pl = [j for j in range(n) if j in Sset and p[j] > 0]
        if not pl:
            return ('stop', W, 1), True
        W1 = W
        for i in pl:
            r = fire(W1, i)
            if r[0] != 'cont':
                return r, False
            W1 = r[1]
        Aset, b = set(), {}
        for j in pl:
            Aset.add(j)
            b[j] = 1
            g = grow(Aset, b)
            if g[0] == 'indef':
                return ('reset', W1, set(pl)), False
            b = g[1]
        Aset = set(pl)
        for j in pl:
            r = sort_comp(comp(Aset, j), b, W1)
            if r[0] != 'cont':
                return r, False
            W1 = r[1]
        return enlarge(Aset, b, W1), False

    W = [0] * n
    while True:
        start = len(ops)
        r, empty = phase(W)
        outcome = r[0]
        phases.append(dict(start=start, end=len(ops), W0=W, W1=r[1], outcome=outcome, empty=empty,
                           A=(set(r[2]) if outcome == 'reset' else None), ht0=ht(W), ht1=ht(r[1]), p0=pv(W),
                           p1=pv(r[1])))
        if outcome == 'reset':
            W = r[1]
            continue
        eps = r[2] if outcome == 'stop' else 1
        return r[1], eps, S


def lpb_descend(U, h0, M=None):
    n = len(U)
    if any(v == 0 for v in h0):
        return 'reject-zero', None
    sg = [[(-1 if h0[j] < 0 else 1) if i == j else 0 for j in range(n)] for i in range(n)]
    E, h, M = sc.change(U, list(h0), M, sg)
    trace = []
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
                return 'obtuse', dict(E=E, h=h, M=M, A=A, trace=trace)
            _, x, y = best
            H = h[y]
            if h[x] == h[y]:
                raise Rej('equal heights')
            S = [j for j in range(n) if 2 * h[j] <= H]
            rec = dict(A=A, h=list(h), x=x, y=y, H=H, S=S)
            Ms = sc.ident(n)
            if all(A[y][j] <= 0 for j in S):
                R = A[x][y]
                if R == 1:
                    Ms[x][y] = -1
                    rec.update(kind='cp1', changed={y})
                elif R == 2:
                    t = H - h[x]
                    jj = h[x] // t
                    if h[x] - jj * t == 0:
                        raise Rej('pair division zero')
                    for r in range(n):
                        Ms[r][x] = (1 + jj) * (1 if r == x else 0) - jj * (1 if r == y else 0)
                        Ms[r][y] = -(jj + 2) * (1 if r == x else 0) + (jj + 1) * (1 if r == y else 0)
                    rec.update(kind='cp2', changed={x, y})
                else:
                    raise Rej('close pair R >= 3')
            else:
                rec.update(kind='call', ops=[], phases=[], changed={y})
                W, eps, S2 = run_call(A, h, y, H, n, rec)
                rec['eps'] = eps
                rec['Wfin'] = W
                for r in range(n):
                    Ms[r][y] = eps * ((1 if r == y else 0) - W[r])
            E, h, M = sc.change(E, h, M, Ms)
            need(all(v > 0 for v in h), 'nonpositive height')
            trace.append(rec)
    except Rej as ex:
        return 'reject: ' + str(ex), dict(trace=trace)


# ======================================================================================================================
# Part B analysis
# ======================================================================================================================

def perron_witness(GK):
    """Exact positive integer v with G_K v <= -1 for a connected non-PSD block (power iteration on 3I - G_K)."""
    k = len(GK)
    v = [1] * k
    for _ in range(2000):
        Gv = [sum(GK[a][b] * v[b] for b in range(k)) for a in range(k)]
        if all(x <= -1 for x in Gv):
            return v
        v = [3 * v[a] - Gv[a] for a in range(k)]
        g = 0
        for x in v:
            g = math.gcd(g, x)
        v = [x // g for x in v]
    raise pc.Fail('Perron iteration did not converge')


def ilog2(fr):
    """floor(log2(fr)) for a positive Fraction."""
    fr = Fraction(fr)
    k = fr.numerator.bit_length() - fr.denominator.bit_length()
    while Fraction(2) ** k > fr:
        k -= 1
    while Fraction(2) ** (k + 1) <= fr:
        k += 1
    return k


def analyze(n, H0, out, st, vwalk_cap=300):
    trace = out['trace']
    T_end = len(trace)
    hts = [rec['h'] for rec in trace] + [out['h']]
    As = [rec['A'] for rec in trace] + [out['A']]
    Z = H0.bit_length()
    # ---- resets, witnesses, charges
    resets = []
    calls = 0
    phi = 0
    for tau, rec in enumerate(trace):
        if rec['kind'] != 'call':
            continue
        calls += 1
        phi += len(rec['phases'])
        A = rec['A']
        for k, ph in enumerate(rec['phases']):
            if ph['outcome'] != 'reset':
                continue
            T = [ph['W1'][l] - ph['W0'][l] for l in range(n)]
            comps = sc.components(sorted(ph['A']), A)
            bad = [C for C in comps if not sc.is_psd([[A[a][b] for b in C] for a in C])]
            need(bad, 'reset set PSD')
            K = bad[0]
            v = perron_witness([[A[a][b] for b in K] for a in K])
            j = max(K, key=lambda l: (T[l], -l))
            need(T[j] >= 1, 'charge label did not fire')
            resets.append(dict(tau=tau, ph=k, ell=rec['y'], K=K, v=dict(zip(K, v)), T=T, j=j,
                               u=ph['ht1'] * T[j], hY=ph['ht1'], f=None, anchor=None))
    nres = len(resets)
    st['phi_max_ratio'] = max(st.get('phi_max_ratio', Fraction(0)), Fraction(phi, n ** 3 * Z))
    st['resets_max_ratio'] = max(st.get('resets_max_ratio', Fraction(0)), Fraction(nres, n ** 3 * Z))
    st['phi_max'] = max(st.get('phi_max', 0), phi)
    st['resets'] = st.get('resets', 0) + nres
    st['phi'] = st.get('phi', 0) + phi
    st['calls'] = st.get('calls', 0) + calls
    st['writes'] = st.get('writes', 0) + T_end
    need(phi == calls + nres, 'Phi != calls + resets')
    need(phi < 2 ** 25 * n ** 3 * Z, 'Theorem LPB bound')
    need(T_end <= 22 * n * (n + 1) * Z + n, 'outer count')

    # ---- Lemma 2.4 at flips
    for rec in trace:
        if rec['kind'] != 'call':
            continue
        for op in rec['ops']:
            if op['ha'] < 0:
                yz = sum(c * op['pb'][l] for l, c in op['dW'].items()) - 2
                hz, hY = -op['ha'], op['hb']
                need(yz >= 2, 'Lemma 2.4: (Y, z) < 2')
                need(2 * hz < hY, 'Lemma 2.4: h(z) >= h(Y)/2')
                if op['kind'] == 'fire':
                    need(31 * hz < 8 * rec['H'], 'flip height (simple firing)')
                else:
                    need(4 * hz < hY, 'flip height (fold/fallback)')
                key = 'flip_' + op['kind']
                st[key] = st.get(key, 0) + 1
                st['flip_min_yz'] = min(st.get('flip_min_yz', yz), yz)

    # index of resets by (tau, phase)
    by_pos = {(R['tau'], R['ph']): idx for idx, R in enumerate(resets)}

    # ---- tracking walk: failure times (all resets) and V checks (capped)
    stride = max(1, nres // vwalk_cap) if vwalk_cap else nres + 1
    for idx, R in enumerate(resets):
        do_v = (idx % stride == 0)
        ell, K, v = R['ell'], R['K'], R['v']
        Wsum = sum(v.values())
        Kset = set(K)

        def PV(hval, pairs):
            P = sum(v[i] * pairs[i] for i in K)
            return P, hval * (2 * Wsum - P)

        rec0 = trace[R['tau']]
        ph0 = rec0['phases'][R['ph']]
        P0, V0 = PV(ph0['ht1'], ph0['p1'])
        if do_v:
            need(V0 > 0, 'Lemma 3.1: V(Y_R) <= 0')
            need(V0 <= ph0['ht1'] * (2 * Wsum + 2 * sum(v[i] * R['T'][i] for i in K)), 'Lemma 3.1 analogue')
            st['vwalks'] = st.get('vwalks', 0) + 1
        Vcur = V0
        paid = 0
        tau = R['tau']
        first_op = ph0['end']
        while True:
            rec = trace[tau]
            if rec['kind'] == 'call' and rec['y'] == ell:
                if tau != R['tau']:
                    need(Kset <= set(rec['S']), 'Lemma 4.2: K not in S')
                    first_op = 0
                ops = rec['ops']
                # resets of this call after the start point
                for k2, ph in enumerate(rec['phases']):
                    if ph['start'] < first_op or ph['outcome'] != 'reset':
                        continue
                    if (tau, k2) == (R['tau'], R['ph']):
                        continue
                    R2 = resets[by_pos[(tau, k2)]]
                    if do_v:
                        Ps, Vs = PV(ph['ht0'], ph['p0'])
                        Pe, Ve = PV(ph['ht1'], ph['p1'])
                        need(Vs - Ve >= ph['ht1'] * sum(R2['T'][i] for i in K), 'Lemma 4.4: payment step')
                        if R2['j'] == R['j']:
                            paid += R2['u']
                            need(paid < V0, 'Lemma 4.4: total payment')
                            st['payments'] = st.get('payments', 0) + 1
                            if tau != R['tau']:
                                st['payments_cross_call'] = st.get('payments_cross_call', 0) + 1
                if do_v:
                    for op in ops[first_op:]:
                        Pb, Vb = PV(op['hb'], op['pb'])
                        need(Pb < Wsum and op['hb'] >= max(hts[tau][a] for a in K), 'tallness')
                        if op['ha'] > 0:
                            Pa, Va = PV(op['ha'], op['pa'])
                        else:
                            Pa, Va = PV(-op['ha'], [-x for x in op['pa']])
                        need(Va <= Vb, 'Lemma 4.3: V increased at an operation (%s)' % op['kind'])
                        st['vsteps'] = st.get('vsteps', 0) + 1
            # the write tau
            changed = rec['changed']
            failed = bool(changed & Kset) or any(hts[tau + 1][ell] < 2 * hts[tau + 1][a] for a in K)
            if do_v and not (changed & Kset):
                Pb = sum(v[i] * As[tau][ell][i] for i in K)
                Vb = hts[tau][ell] * (2 * Wsum - Pb)
                if rec['kind'] == 'call' and rec['y'] == ell:
                    pass  # the write equals the final target (or its negative); covered by the op checks
                elif ell in changed:
                    need(Pb < Wsum, 'tallness before a close pair')
                    Pa = sum(v[i] * As[tau + 1][ell][i] for i in K)
                    Va = hts[tau + 1][ell] * (2 * Wsum - Pa)
                    need(Va <= Vb, 'Lemma 4.3: V increased at a close pair (%s)' % rec['kind'])
                    st['vsteps_cp'] = st.get('vsteps_cp', 0) + 1
            if failed:
                R['f'] = tau
                fm = sorted(a for a in K if a in changed or hts[tau + 1][ell] < 2 * hts[tau + 1][a])
                R['anchor'] = fm[0]
                R['fchanged'] = R['anchor'] in changed
                break
            tau += 1
            first_op = 0
            if tau == T_end:
                R['f'] = None
                R['anchor'] = K[0]
                break
    # ---- groups
    listed = {}
    for R in resets:
        listed.setdefault(R['ell'], set()).add(R['tau'])
    groups = {}
    for idx, R in enumerate(resets):
        L = sorted(listed[R['ell']])
        f = R['f'] if R['f'] is not None else 10 ** 18
        ref = max(t for t in L if t <= f)
        groups.setdefault((R['ell'], ref), []).append(idx)
    st['groups'] = st.get('groups', 0) + len(groups)
    need(len(groups) <= calls, 'Lemma 5.3')
    G_info = {}
    for (ell, t), mem in groups.items():
        s = min(resets[i]['tau'] for i in mem)
        L = sorted(listed[ell])
        later = [x for x in L if x > t]
        u = later[0] if later else None
        if u is None:
            M = Fraction(H0)
        else:
            pt = 1
            pu = 1
            for k in range(n):
                pt *= hts[t][k]
                pu *= hts[u][k]
            M = 2 * Fraction(hts[s][ell], hts[t][ell]) * Fraction(pt, pu) ** 2
        G_info[(ell, t)] = dict(s=s, u=u, M=M)
        for i in mem:
            R = resets[i]
            ha = hts[R['tau']][R['anchor']]
            need(Fraction(hts[s][ell], ha) <= M, 'Lemma 5.6: anchor ratio')
            st['anchor_checks'] = st.get('anchor_checks', 0) + 1
    # overlap (Lemma 5.4)
    for ell in listed:
        for tau in range(T_end + 1):
            c = sum(1 for (l2, t), gi in G_info.items() if l2 == ell and gi['s'] <= tau < t)
            need(c <= n - 1, 'Lemma 5.4: overlap > n-1')
            st['max_overlap'] = max(st.get('max_overlap', 0), c)
    # ---- segments, marks, regular resets (Lemmas 6.2, 6.7, 7.1)
    slot_drop = [(lambda tau: {k for k in trace[tau]['changed'] if 32 * hts[tau + 1][k] <= 31 * hts[tau][k]})(tau)
                 for tau in range(T_end)]
    ndrops = sum(len(x) for x in slot_drop)
    # cumulative call subtraction on each slot before each time
    cum_before = {}
    acc = {}
    for tau, rec in enumerate(trace):
        if rec['kind'] == 'call':
            cum_before[tau] = list(acc.get(rec['y'], [0] * n))
            a = acc.setdefault(rec['y'], [0] * n)
            for l in range(n):
                a[l] += rec['Wfin'][l]
    nseg = 0
    for (ell, t), mem in groups.items():
        mem = sorted(mem, key=lambda i: (resets[i]['tau'], resets[i]['ph']))
        segs = [[mem[0]]]
        for i0, i1 in zip(mem, mem[1:]):
            t0, t1 = resets[i0]['tau'], resets[i1]['tau']
            if any(ell in slot_drop[tau] for tau in range(t0, t1)):
                segs.append([i1])
            else:
                segs[-1].append(i1)
        nseg += len(segs)
        M = G_info[(ell, t)]['M']
        s = G_info[(ell, t)]['s']
        scale_count = {}
        for seg in segs:
            m = len(seg)
            for tau in range(resets[seg[0]]['tau'], resets[seg[-1]]['tau']):
                if ell in trace[tau]['changed']:
                    rc = trace[tau]
                    need(rc['kind'] == 'call' and rc['y'] == ell and rc['eps'] == 1 and
                         32 * hts[tau + 1][ell] > 31 * rc['H'], 'Lemma 6.3: non-subtraction inside a segment')

            def cum(i, which):
                R = resets[i]
                ph = trace[R['tau']]['phases'][R['ph']]
                base = cum_before[R['tau']]
                W = ph['W0'] if which == 'start' else ph['W1']
                return [base[l] + W[l] for l in range(n)]
            starts = [cum(i, 'start') for i in seg]
            ends = [cum(i, 'end') for i in seg]
            marked = set()
            for d in range(10):
                for lab in range(n):
                    for a in range(m - d):
                        R = resets[seg[a]]
                        if lab in R['K'] and ends[m - 1 - d][lab] - starts[a][lab] <= 5 ** d * M:
                            marked.add(a)
                            break
            for b in range(m - 9):
                if b in marked:
                    continue
                R = resets[seg[b]]
                for k in R['K']:
                    need(R['T'][k] <= 5 ** 9 * M, 'Lemma 6.7: regular charge too large')
                need(R['u'] < 5 ** 9 * M * hts[s][ell], 'Lemma 6.7: amount')
                need(4 * 31 * hts[t][ell] < 4 * 32 * R['u'], 'scale lower bound')
                key = (R['j'], ilog2(R['u']))
                scale_count[key] = scale_count.get(key, 0) + 1
                st['regular'] = st.get('regular', 0) + 1
            st['exceptional'] = st.get('exceptional', 0) + len(marked | set(range(max(0, m - 9), m)))
        if scale_count:
            mx = max(scale_count.values())
            need(mx <= 18480, 'Lemma 7.1')
            st['max_per_scale'] = max(st.get('max_per_scale', 0), mx)
    need(nseg <= len(groups) + (n - 1) * ndrops, 'Lemma 6.2')
    st['segments'] = st.get('segments', 0) + nseg


# ======================================================================================================================
# families
# ======================================================================================================================

def sharp_instance(m):
    """The rank-3 family of LINEAR-PHASE-BOUND.md: (e1, e2) = -3, v paired (0, -1); y_m = alternating reflections."""
    V = [[1, -3, 0], [0, 1, -1], [0, 0, 1]]
    A = [[V[i][j] + V[j][i] for j in range(3)] for i in range(3)]
    y = [0, 0, 1]
    B = 0
    for k in range(m):
        i = 1 if k % 2 == 0 else 0
        c = sum(y[a] * A[a][i] for a in range(3))
        need(c < 0, 'sharp family: pairing not negative')
        y[i] -= c
        B += -c
    hs = [1, 1, 32 * B]
    M = [[1, 0, y[0]], [0, 1, y[1]], [0, 0, y[2]]]
    U = sc.matmul(sc.transpose(M), sc.matmul(V, M))
    h = [sum(hs[r] * M[r][j] for r in range(3)) for j in range(3)]
    return V, hs, M, U, h


def multi_instance(rng, n, w):
    """Several long alternating roots: nodes 0, 1 joined by weight w, node 2 at 0, nodes 3.. at 2; column k >= 3 is
    replaced by s_{r_k}(e_k) = e_k + r_k with r_k = alternating reflections of e_2 across e_0, e_1 (each its own
    length); heights of the replaced nodes are huge or comparable to h(r_k), so resets repeat across calls."""
    V = sc.ident(n)
    V[0][1] = -w
    V[0][2] = -1
    for k in range(3, n):
        V[2][k] = -1
    A = [[V[i][j] + V[j][i] for j in range(n)] for i in range(n)]
    hs = [rng.randint(1, 3) for _ in range(n)]
    M = sc.ident(n)
    for k in range(3, n):
        r = [1 if t == 2 else 0 for t in range(n)]
        for s in range(rng.randint(2, 14)):
            i = s % 2
            c = sum(r[a] * A[a][i] for a in range(n))
            r = [r[t] - (c if t == i else 0) for t in range(n)]
        hr = sum(hs[t] * r[t] for t in range(n))
        hs[k] = rng.choice([2 ** rng.randint(10, 120), hr * rng.choice([1, 2, 5, 33]), 1])
        for t in range(n):
            M[t][k] = (1 if t == k else 0) + r[t]
    M = sc.hurwitz(rng, V, M, rng.randint(0, 2))
    U = sc.matmul(sc.transpose(M), sc.matmul(V, M))
    h = [sum(hs[t] * M[t][j] for t in range(n)) for j in range(n)]
    return V, hs, M, U, h


def foldflip_instance(rng, k):
    """A target whose rounded fold ends negative (Lemma 2.4(b)): an affine block J (simple alpha_i) and a node v
    joined to a in J by one edge; the fixed columns are beta_i = s_v(alpha_i) = alpha_i + [i = a] v (an affine block
    with null vector d^ = d + d_a v, (v, d^) = d_a > 0, (v, beta_i) = [i = a] >= 0), and the target is the
    translation y = T_f(-v) = -v - L f^ + (f_a + L Q(f)/2) d^ (L = d_a), a real root of W(J)-orbit, positive for
    large f.  The frame {beta, y} is generating and unimodular (det = -1)."""
    while True:
        name, G, d = rng.choice(pc.affine_blocks())
        m = len(G)
        perm = list(range(m))
        rng.shuffle(perm)
        G, d = pc.relabel(G, d, perm)
        n, v = m + 1, m
        a = rng.randrange(m)
        A = [[(G[i][j] if i < m and j < m else 0) for j in range(n)] for i in range(n)]
        A[v][v] = 2
        A[a][v] = A[v][a] = -1
        V = [[(1 if i == j else (A[i][j] if i < j else 0)) for j in range(n)] for i in range(n)]
        L = d[a]
        f = [rng.randint(-k, k) for _ in range(m)]
        Q = pc.Qf(G, f)
        gco = [-L * f[i] + (f[a] + L * Q // 2) * d[i] for i in range(m)]
        y = [gco[i] for i in range(m)] + [gco[a] - 1]
        if min(y) < 0:
            continue
        beta = [[(1 if r == i else 0) + (1 if (i == a and r == v) else 0) for r in range(n)] for i in range(m)]
        M = [[beta[j][r] if j < m else y[r] for j in range(n)] for r in range(n)]
        hs = [rng.randint(1, 3) for _ in range(n)]
        U = sc.matmul(sc.transpose(M), sc.matmul(V, M))
        h = [sum(hs[r] * M[r][j] for r in range(n)) for j in range(n)]
        return V, hs, M, U, h


def one_run(V, hs, M0, U, h, n, fam, st_fam, stats_global):
    status, out = lpb_descend(U, h, [row[:] for row in M0])
    need(status == 'obtuse', '%s: valid input rejected: %s' % (fam, status))
    cols = sorted(tuple(out['M'][r][j] for r in range(n)) for j in range(n))
    need(cols == sorted(tuple(1 if r == j else 0 for r in range(n)) for j in range(n)), 'not the simple system')
    # agreement with the reference implementation
    st2, E2, h2, M2, log = pc.phase_descend(U, h, [row[:] for row in M0], None, check=False)
    need(st2 == 'obtuse' and E2 == out['E'] and h2 == out['h'] and M2 == out['M'], 'differs from phase_check')
    phases = sum(len(r['phases']) for r in out['trace'] if r['kind'] == 'call')
    nres = sum(1 for r in out['trace'] if r['kind'] == 'call' for p in r['phases'] if p['outcome'] == 'reset')
    need(log['phases'] == phases and log['resets'] == nres and log['iters'] == len(out['trace']),
         'phase/reset/write counts differ from phase_check')
    H0 = max(abs(x) for x in h)
    st = st_fam.setdefault(fam, dict(runs=0))
    st['runs'] += 1
    analyze(n, H0, out, st)
    stats_global['runs'] = stats_global.get('runs', 0) + 1
    return out


def part_b(rng, trials):
    fams = {}
    g = {}
    for n in range(3, 9):
        for _ in range(trials):
            V, hs, M, U, h = sc.valid_instance(rng, n, rng.choice(['random', 'tree']), rng.randint(2, 6 * n),
                                               rng.choice([1, 5, 1000]))
            one_run(V, hs, M, U, h, n, 'valid', fams, g)
            V, hs, M, U, h = sc.affine_instance(rng, n, 2 ** rng.choice([4, 12, 40, 140]), rng.randint(0, 4))
            one_run(V, hs, M, U, h, n, 'affine', fams, g)
            V, hs, M, U, h = pc.reset_instance(rng, n, rng.choice([3, 4, 7, 22, 100]), rng.randint(2, 12))
            one_run(V, hs, M, U, h, n, 'reset', fams, g)
            if n >= 4:
                V, hs, M, U, h = multi_instance(rng, n, rng.choice([3, 4, 7, 22]))
                one_run(V, hs, M, U, h, n, 'multi', fams, g)
    for _ in range(3 * trials):
        V, hs, M, U, h = foldflip_instance(rng, rng.choice([100, 1000, 10 ** 6]))
        one_run(V, hs, M, U, h, len(U), 'foldflip', fams, g)
    for m in [1, 2, 3, 5, 8, 13, 40, 100, 300]:
        V, hs, M, U, h = sharp_instance(m)
        out = one_run(V, hs, M, U, h, 3, 'sharp', fams, g)
        first = out['trace'][0]
        need(first['kind'] == 'call' and first['y'] == 2, 'sharp family: first iteration')
        ne = sum(1 for p in first['phases'] if not p['empty'])
        need(ne == (m + 1) // 2, 'sharp family: %d nonempty phases for m = %d' % (ne, m))
    return fams


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 20261213
    rng = random.Random(seed)
    sa = part_a(rng, 40 * trials)
    print('part A (affine blocks) passed:', {k: (fmt(v, 3) if isinstance(v, Fraction) else v) for k, v in sa.items()})
    fams = part_b(rng, trials)
    print('part B (PHASE runs) passed:')
    for fam, st in sorted(fams.items()):
        st = {k: (fmt(v) if isinstance(v, Fraction) else v) for k, v in st.items() if not k.startswith('_')}
        print('  ', fam, st)
    print('all checks passed')


if __name__ == '__main__':
    main()
