#!/usr/bin/env python3
"""Exact-arithmetic checks of the SDESC root-descent rule (see SDESC-PROOF.md in this folder).

Run:  /run/current-system/sw/bin/python3 -I sdesc_check.py [trials_per_family] [seed]

The rule works on the current Euler matrix E and the integer height row h only.  For checking we also carry the
basis matrix M (columns = current basis vectors in model coordinates) when the input comes from a model.

Families (ranks 3-8):
  valid   : random acyclic model V (finite / affine / indefinite blocks), random positive simple heights,
            random signed Hurwitz word -> frame M, input U = M^T V M (upper unitriangular), h = h_simple M.
            Checked: never rejects, output = simple system up to order and sign-free.
  affine  : models containing an affine block (cycle, Kronecker pair, D4~ star) plus a vertex v; frame = simple roots
            with v replaced by long affine strings s_{e_1+q delta} ... (q up to 2^140), then a random Hurwitz word.
  random  : random unitriangular U (entries in [-3,3]) with random nonzero heights (arbitrary trials, may reject).
For every run the script checks the proof's quantities: large-step count, stretch structure, stretch invariants
(S fixed and obtuse, R = max p, p' = p - G t, t >= 0, shifts: L > 0, R/2 <= a <= 3R/4, G delta <= 0 on S),
chunk marks per key against the proof's per-kind bounds, the interval inequality F + 2P <= 2 q.T and the global bound.
"""
import sys, random, math
from fractions import Fraction


def Kc(n):
    return 2 * (n + 1) ** 3 + 1


def CAPc(n):
    return 2 * (n + 1) ** 3


def binh(h):
    """floor(log2(h^4)) for h >= 1 (quarter-bit bins)."""
    return (h ** 4).bit_length() - 1


class Run:
    pass


def matmul(X, Y):
    n, m, p = len(X), len(Y), len(Y[0])
    return [[sum(X[i][k] * Y[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def transpose(X):
    return [list(r) for r in zip(*X)]


def change(E, h, M, Ms):
    """Apply the change of basis Ms (columns = new basis vectors in old coordinates)."""
    E2 = matmul(transpose(Ms), matmul(E, Ms))
    h2 = [sum(h[c] * Ms[c][j] for c in range(len(h))) for j in range(len(h))]
    M2 = matmul(M, Ms) if M is not None else None
    return E2, h2, M2


def ident(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def descend(E, h, M=None, maxsteps=10 ** 6, accel=True):
    """The SDESC rule.  Returns a Run with .status in {'obtuse','reject:...'}, final E,h,M and a step log."""
    n = len(E)
    K, CAP = Kc(n), CAPc(n)
    E = [r[:] for r in E]
    h = h[:]
    M = [r[:] for r in M] if M is not None else None
    run = Run()
    run.log = []
    run.H0 = max(abs(v) for v in h)
    S0 = ident(n)
    for j in range(n):
        if h[j] == 0:
            run.status = 'reject:zero-init'
            run.E, run.h, run.M = E, h, M
            return run
        if h[j] < 0:
            S0[j][j] = -1
    E, h, M = change(E, h, M, S0)
    for _ in range(maxsteps):
        A = [[E[i][j] + E[j][i] for j in range(n)] for i in range(n)]
        best = None
        for u in range(n):
            for v in range(u + 1, n):
                if A[u][v] > 0:
                    x, y = (u, v) if h[u] <= h[v] else (v, u)
                    key = (h[y], -A[u][v], y, x)
                    if best is None or key < best[0]:
                        best = (key, x, y)
        if best is None:
            run.status = 'obtuse'
            break
        _, x, y = best
        H, R, i = h[y], A[x][y], x
        V = [j for j in range(n) if 2 * h[j] <= H and A[y][j] >= -K * R]
        rec = dict(A=A, h=h[:], x=x, y=y, H=H, R=R, V=V, kind='ord', k=0, z=None, L=None)
        z = None
        if accel and i in V:
            nb = [j for j in V if j != i and A[i][j] < 0]
            if nb:
                zc = [0] * n
                zc[nb[0]] = 1
                Az = [A[r][nb[0]] for r in range(n)]
                cnt = 0
                while True:
                    m = min(Az[j] for j in V)
                    if m == -1 and cnt < CAP:
                        mins = [j for j in V if Az[j] == -1]
                        oth = [j for j in mins if j != i]
                        jj = oth[0] if oth else i
                        zc[jj] += 1
                        for r in range(n):
                            Az[r] += A[r][jj]
                        cnt += 1
                    else:
                        break
                rec['search_len'] = cnt
                if Az[i] == -2 and all(Az[j] + A[j][i] <= 0 for j in V):
                    z = zc
        k = 0
        if z is not None:
            g = h[i] + sum(h[c] * z[c] for c in range(n))
            L = -(R + sum(A[y][c] * z[c] for c in range(n)))
            kh = (H - 2 * h[i]) // (2 * g)
            k = min(kh, R // (2 * L)) if L > 0 else kh
            rec['z'], rec['L'] = z, L
        Ms = ident(n)
        if k == 0 and R == 2:
            rec['kind'] = 'pdiv'
            ht = H - h[x]
            if ht == 0:
                run.status = 'reject:division'
                run.log.append(rec)
                break
            j = h[x] // ht
            if h[x] - j * ht == 0:
                run.status = 'reject:zero-height'
                run.log.append(rec)
                break
            rec['j'] = j
            Ms[x][x], Ms[y][x] = 1 + j, -j
            Ms[x][y], Ms[y][y] = -(j + 2), j + 1
            if j == 0:
                rec['kind'] = 'ord'
            rec['a'] = 2
            beta = [0] * n
            beta[x] = 1
            rec['beta'] = beta
            rec['flip'] = False
        else:
            beta = [0] * n
            beta[i] = k + 1
            if k > 0:
                rec['kind'] = 'shift'
                rec['k'] = k
                for c in range(n):
                    beta[c] += k * z[c]
            a = sum(A[y][c] * beta[c] for c in range(n))
            hb = sum(h[c] * beta[c] for c in range(n))
            Hn = H - a * hb
            rec['a'], rec['beta'] = a, beta
            eps = 1
            if Hn == 0:
                run.status = 'reject:zero-height'
                run.log.append(rec)
                break
            if Hn < 0:
                eps = -1
                if 2 * (-Hn) > H:
                    run.status = 'reject:flip-guard'
                    run.log.append(rec)
                    break
            rec['flip'] = eps < 0
            for c in range(n):
                Ms[c][y] = eps * ((1 if c == y else 0) - a * beta[c])
        E, h, M = change(E, h, M, Ms)
        assert all(v > 0 for v in h)
        rec['h_after'] = h[:]
        run.log.append(rec)
    else:
        run.status = 'maxsteps'
    run.E, run.h, run.M = E, h, M
    run.Afinal = [[E[i][j] + E[j][i] for j in range(n)] for i in range(n)]
    return run


# ----------------------------------------------------------------------------------------------------------------
# exact linear algebra helpers (small matrices)
# ----------------------------------------------------------------------------------------------------------------

def charpoly(Mx):
    """Coefficients c_0..c_n of det(tI - M) = sum c_k t^{n-k} (Faddeev-LeVerrier, exact)."""
    n = len(Mx)
    Mf = [[Fraction(v) for v in r] for r in Mx]
    c = [Fraction(1)]
    Mk = [[Fraction(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        # Mk = M*(Mk_prev + c_{k-1} I)
        P = [[Mk[i][j] + (c[k - 1] if i == j else 0) for j in range(n)] for i in range(n)]
        Mk = [[sum(Mf[i][l] * P[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        c.append(-sum(Mk[i][i] for i in range(n)) / k)
    return c


def is_psd(G):
    if not G:
        return True
    c = charpoly(G)
    return all(((-1) ** k) * c[k] >= 0 for k in range(len(c)))


def is_pd(G):
    if not G:
        return True
    c = charpoly(G)
    return all(((-1) ** k) * c[k] > 0 for k in range(len(c)))


def kernel_pos(G):
    """Primitive positive integer null vector of a connected affine block, or None."""
    n = len(G)
    Mf = [[Fraction(v) for v in r] for r in G]
    piv = []
    r = 0
    for col in range(n):
        p = next((i for i in range(r, n) if Mf[i][col] != 0), None)
        if p is None:
            continue
        Mf[r], Mf[p] = Mf[p], Mf[r]
        pv = Mf[r][col]
        Mf[r] = [v / pv for v in Mf[r]]
        for i in range(n):
            if i != r and Mf[i][col] != 0:
                f = Mf[i][col]
                Mf[i] = [a - f * b for a, b in zip(Mf[i], Mf[r])]
        piv.append(col)
        r += 1
    free = [c for c in range(n) if c not in piv]
    if len(free) != 1:
        return None
    f = free[0]
    v = [Fraction(0)] * n
    v[f] = Fraction(1)
    for row, pc in enumerate(piv):
        v[pc] = -Mf[row][f]
    den = 1
    for t in v:
        den = den * t.denominator // math.gcd(den, t.denominator)
    w = [int(t * den) for t in v]
    gg = 0
    for t in w:
        gg = math.gcd(gg, abs(t))
    w = [t // gg for t in w]
    if all(t < 0 for t in w):
        w = [-t for t in w]
    if not all(t > 0 for t in w):
        return None
    return w


def components(nodes, A):
    nodes = list(nodes)
    seen, comps = set(), []
    for s in nodes:
        if s in seen:
            continue
        comp, stack = [], [s]
        seen.add(s)
        while stack:
            u = stack.pop()
            comp.append(u)
            for v in nodes:
                if v not in seen and v != u and A[u][v] != 0:
                    seen.add(v)
                    stack.append(v)
        comps.append(sorted(comp))
    return comps


def comp_of(i, nodes, A):
    for c in components(nodes, A):
        if i in c:
            return c
    return []


# ----------------------------------------------------------------------------------------------------------------
# the proof's quantities
# ----------------------------------------------------------------------------------------------------------------

P2310 = 2310


def Pn(n):
    return 2310 * n + n * n


def mark_bounds(n, D):
    K = Kc(n)
    return {('1', 'indef'): 1 + 4 * Pn(n) * (K + 1),
            ('3', 'indef'): 2 + 4 * Pn(n),
            ('2', 'affine'): 1 + 224 * n * D * D,
            ('3', 'affine'): 2 + 61 * n * D ** 3}


def global_bound(n, H0):
    """N(n, H0) of SDESC-PROOF.md, Theorem 0.3(1)."""
    K = Kc(n)
    Z = H0.bit_length()
    return 4 * n * Z + 5 * n * n * Z * (4 * n * n + 1) * (3 * n * Z * (2 + 61 * n * K ** 3) + 1)


class Fail(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Fail(msg)


def analyze(run, n, stats):
    log = run.log
    steps = [r for r in log if 'h_after' in r]
    H0 = run.H0
    l = H0.bit_length() - 1
    # 1. large steps
    small = []
    for r in steps:
        bb = [binh(v) for v in r['h']]
        ba = [binh(v) for v in r['h_after']]
        need(all(ba[j] <= bb[j] for j in range(n)), 'bin increased')
        small.append(bb == ba)
    nlarge = small.count(False)
    need(nlarge <= n * (4 * l + 3), 'large-step bound')
    # 2. runs and stretches
    stretches = []
    t = 0
    while t < len(steps):
        if not small[t]:
            t += 1
            continue
        u = t
        while u < len(steps) and small[u]:
            u += 1
        seen_targets = set()
        s = t
        while s < u:
            y = steps[s]['y']
            need(y not in seen_targets, 'target repeated within a run')
            seen_targets.add(y)
            e = s
            while e < u and steps[e]['y'] == y:
                e += 1
            stretches.append((s, e))
            s = e
        t = u
    need(len(stretches) <= n * (nlarge + 1), 'stretch bound')
    stats['stretches'] += len(stretches)
    stats['maxstretch'] = max(stats['maxstretch'], max((e - s for s, e in stretches), default=0))
    chunk = 4 * n * n + 1
    for (s, e) in stretches:
        y = steps[s]['y']
        hy = steps[s]['h'][y]
        S = [j for j in range(n) if j != y and binh(steps[s]['h'][j]) < binh(hy)]
        G = [[steps[s]['A'][a][b] for b in S] for a in S]
        need(all(G[a][b] <= 0 for a in range(len(S)) for b in range(len(S)) if a != b), 'S not obtuse')
        info = []
        for t in range(s, e):
            r = steps[t]
            A = r['A']
            need([j for j in range(n) if j != y and binh(r['h'][j]) < binh(r['h'][y])] == S, 'S changed')
            need(all(A[a][b] == steps[s]['A'][a][b] for a in S for b in S), 'S Gram changed')
            p = [A[y][j] for j in S]
            R, i = r['R'], r['x']
            need(i in S and R == max(p), 'pivot not max over S')
            need(set(r['V']) <= set(S), 'V not in S')
            beta = r['beta']
            need(all(beta[c] == 0 for c in range(n) if c not in S), 'beta outside S')
            tv = [r['a'] * beta[c] for c in S]
            need(all(v >= 0 for v in tv), 't negative')
            need(not r['flip'], 'flip in stretch')
            a = r['a']
            Kd = None
            if r['kind'] == 'shift':
                L = r['L']
                need(L > 0 and 2 * a >= R and 4 * a <= 3 * R, 'shift scalars')
                dlt = [r['z'][c] + (1 if c == i else 0) for c in range(n)]
                Gd = [sum(A[j][c] * dlt[c] for c in range(n)) for j in S]
                need(all(v <= 0 for v in Gd), 'G delta not <= 0 on S')
                Kd = [c for c in range(n) if dlt[c] != 0]
                dK = kernel_pos([[A[a2][b2] for b2 in Kd] for a2 in Kd])
                need(dK is not None and all(dlt[c] * dK[0] == dK[q] * dlt[Kd[0]] for q, c in enumerate(Kd)),
                     'Lemma 3.4: supp delta not affine with null vector delta')
                stats['shifts'] += 1
            else:
                need(a == R, 'ordinary a != R')
            # next pairings
            An = steps[t + 1]['A'] if t + 1 < len(steps) else run.Afinal
            pn = [An[y][j] for j in S]
            Gt = [sum(G[a2][b2] * tv[b2] for b2 in range(len(S))) for a2 in range(len(S))]
            need(pn == [p[q] - Gt[q] for q in range(len(S))], "p' != p - G t")
            C = comp_of(i, r['V'], A)
            GC = [[A[a2][b2] for b2 in C] for a2 in C]
            psdC = is_psd(GC)
            if Kd is not None:
                if psdC:
                    need(sorted(C) == Kd, 'Lemma 3.3: PSD C != supp delta')
                else:
                    stats['shift_indefC'] = stats.get('shift_indefC', 0) + 1
            info.append(dict(p=p, R=R, i=i, a=a, t=tv, kind=r['kind'], C=C, psdC=psdC, H=r['H'], h=r['h']))
        # 3. chunks and marks
        marks = []
        for c0 in range(0, (e - s) // chunk * chunk, chunk):
            blk = info[c0:c0 + chunk]
            m = next((q for q in range(len(blk)) if not blk[q]['psdC']), None)
            if m is not None:
                marks.append(('1', c0 + m, blk[m]['C'], c0))
                continue
            m = next((q for q in range(len(blk)) if blk[q]['kind'] == 'shift'), None)
            if m is not None:
                need(blk[m]['C'] and kernel_pos([[steps[s]['A'][a2][b2] for b2 in blk[m]['C']]
                                                  for a2 in blk[m]['C']]) is not None, 'shift C not affine')
                marks.append(('2', c0 + m, blk[m]['C'], c0))
                continue
            F = sorted(set(q['i'] for q in blk))
            GF = [[steps[s]['A'][a2][b2] for b2 in F] for a2 in F]
            need(not is_pd(GF), 'ordinary chunk with PD fired set')
            J = next(cc for cc in components(F, steps[s]['A'])
                     if not is_pd([[steps[s]['A'][a2][b2] for b2 in cc] for a2 in cc]))
            cand = [q for q in range(len(blk)) if blk[q]['i'] in J]
            m = max(cand, key=lambda q: (blk[q]['R'], -q))
            marks.append(('3', c0 + m, J, c0))
        # 3b. kind-2 intervals with chunks of size one: all shifts with PSD (hence affine) C = J, same pivot and scale
        groups = {}
        for t, st in enumerate(info):
            if st['kind'] == 'shift' and st['psdC']:
                groups.setdefault((st['i'], st['R'].bit_length() - 1, tuple(st['C'])), []).append(t)
        for (i0, sc, Jt), ts in groups.items():
            J = list(Jt)
            GJ = [[steps[s]['A'][a2][b2] for b2 in J] for a2 in J]
            d = kernel_pos(GJ)
            need(d is not None, 'shift component not affine')
            D, r = sum(d), 2 ** sc
            need(len(ts) <= 1 + 224 * n * D * D, 'kind-2 count bound')
            if len(ts) < 2:
                continue
            Jidx = [S.index(j) for j in J]
            p0 = [info[ts[0]]['p'][q] for q in Jidx]
            T, P = [0] * len(J), 0
            for t in range(ts[0], ts[-1]):
                st = info[t]
                if st['i'] in J:
                    T[J.index(st['i'])] += st['a']
                    P += st['a'] * (st['R'] - st['a'])
            ps = [info[ts[-1]]['p'][q] for q in Jidx]
            GT = [sum(GJ[a2][b2] * T[b2] for b2 in range(len(J))) for a2 in range(len(J))]
            q = [ps[a2] + GT[a2] for a2 in range(len(J))]
            need(all(q[a2] >= p0[a2] for a2 in range(len(J))), 'gains negative (kind 2)')
            Fq = sum(T[a2] * GT[a2] for a2 in range(len(J)))
            need(Fq + 2 * P <= 2 * sum(q[a2] * T[a2] for a2 in range(len(J))), 'F+2P<=2qT (kind 2)')
            c = min(Fraction(T[a2], d[a2]) for a2 in range(len(J)))
            Ls = -sum(d[a2] * ps[a2] for a2 in range(len(J)))
            Qp = sum(d[a2] * max(q[a2], 0) for a2 in range(len(J)))
            need(Fraction(Fq, 2) + 2 * P + 2 * c * Ls <= 2 * n * Qp * Qp, 'quadratic estimate')
            need(Qp <= 5 * r * D and Ls > 0 and P <= 28 * n * D * D * r * r, 'kind-2 interval quantities')
            stats['intervals2'] = stats.get('intervals2', 0) + 1
            stats['maxkind2'] = max(stats.get('maxkind2', 0), len(ts))
        stats['marks'] += len(marks)
        keys = {}
        for mk in marks:
            st = info[mk[1]]
            key = (mk[0], st['i'], st['R'].bit_length() - 1)
            keys.setdefault(key, []).append(mk)
        for key, mks in keys.items():
            J = mks[0][2]
            GJ = [[steps[s]['A'][a2][b2] for b2 in J] for a2 in J]
            d = kernel_pos(GJ) if is_psd(GJ) else None
            typ = 'affine' if d is not None else 'indef'
            D = sum(d) if d else 1
            bd = mark_bounds(n, D)[(key[0], typ)]
            need(len(mks) <= bd, 'marks per key bound %s' % (key,))
            stats['maxkey'] = max(stats['maxkey'], len(mks))
            if len(mks) >= 2:
                # interval inequality F + 2P <= 2 q.T on J (pivot-only T)
                start = mks[0][1] if key[0] in '12' else mks[0][3] + chunk
                end = mks[-1][1]
                Jidx = [S.index(j) for j in J]
                p0 = [info[start]['p'][q] for q in Jidx]
                T = [0] * len(J)
                P = 0
                for t in range(start, end):
                    st = info[t]
                    if st['i'] in J:
                        jj = J.index(st['i'])
                        T[jj] += st['a']
                        P += st['a'] * (st['R'] - st['a'])
                    pn = [info[t + 1]['p'][qq] for qq in Jidx]
                    GT = [sum(GJ[a2][b2] * T[b2] for b2 in range(len(J))) for a2 in range(len(J))]
                    q = [pn[a2] + GT[a2] for a2 in range(len(J))]   # q = p + G_J T (gains so far)
                    need(all(q[a2] >= p0[a2] for a2 in range(len(J))), 'gains negative')
                # gains are nonnegative: q >= p0 componentwise
                need(all(q[a2] >= p0[a2] for a2 in range(len(J))), 'q < p0')
                Fq = sum(T[a2] * GJ[a2][b2] * T[b2] for a2 in range(len(J)) for b2 in range(len(J)))
                need(Fq + 2 * P <= 2 * sum(q[a2] * T[a2] for a2 in range(len(J))), 'F+2P <= 2qT fails')
                stats['intervals'] += 1


# ----------------------------------------------------------------------------------------------------------------
# input families
# ----------------------------------------------------------------------------------------------------------------

def random_model(rng, n, style):
    """Upper unitriangular Euler matrix V of an acyclic quiver (V_ij = -#arrows i->j, i<j)."""
    V = ident(n)
    if style == 'random':
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.5:
                    V[i][j] = -rng.choice([1, 1, 1, 2, 3])
    elif style == 'tree':
        for j in range(1, n):
            V[rng.randrange(j)][j] = -1
    return V


def hurwitz(rng, V, M, length):
    n = len(V)
    for _ in range(length):
        i = rng.randrange(n - 1)
        b_i = [M[r][i] for r in range(n)]
        b_j = [M[r][i + 1] for r in range(n)]
        E = lambda u, w: sum(u[a] * V[a][b] * w[b] for a in range(n) for b in range(n))
        A = lambda u, w: E(u, w) + E(w, u)
        if rng.random() < 0.5:
            c = A(b_i, b_j)
            new_i = [b_j[r] - c * b_i[r] for r in range(n)]
            new_j = b_i
        else:
            c = A(b_i, b_j)
            new_i = b_j
            new_j = [b_i[r] - c * b_j[r] for r in range(n)]
        for r in range(n):
            M[r][i], M[r][i + 1] = new_i[r], new_j[r]
    for j in range(n):
        if rng.random() < 0.3:
            for r in range(n):
                M[r][j] = -M[r][j]
    return M


def check_upper(U):
    n = len(U)
    return all(U[i][i] == 1 for i in range(n)) and all(U[i][j] == 0 for i in range(n) for j in range(i))


def valid_instance(rng, n, style, wordlen, hmax):
    V = random_model(rng, n, style)
    hs = [rng.randint(1, hmax) for _ in range(n)]
    M = hurwitz(rng, V, ident(n), wordlen)
    U = matmul(transpose(M), matmul(V, M))
    h = [sum(hs[r] * M[r][j] for r in range(n)) for j in range(n)]
    return V, hs, M, U, h


def affine_instance(rng, n, q, extra):
    """Affine block on the first m nodes (cycle / Kronecker / D4~ star), vertex v = m attached to the last block node,
    remaining nodes a random tree.  Frame: simples with v replaced by reflections in long affine strings."""
    kind = rng.choice(['kron'] + (['cycle'] if n >= 4 else []) + (['star'] if n >= 6 else []))
    m = {'kron': 2, 'star': 5}.get(kind) or rng.randint(3, n - 1)
    V = ident(n)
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
    M = ident(n)
    y = [1 if r == m else 0 for r in range(n)]
    for _ in range(1 + extra):
        e = rng.randrange(m)
        qq = q if _ == 0 else rng.randint(1, q)
        beta = [(1 if r == e else 0) + qq * dl[r] for r in range(n)]
        c = sum(y[a] * A[a][b] * beta[b] for a in range(n) for b in range(n))
        y = [y[r] - c * beta[r] for r in range(n)]
        if sum(hs[r] * y[r] for r in range(n)) < 0:
            y = [-v for v in y]
    hs[m] = max(1, sum(hs[r] * abs(y[r]) for r in range(n) if r != m))
    for r in range(n):
        M[r][m] = y[r]
    M = hurwitz(rng, V, M, rng.randint(0, 3))
    U = matmul(transpose(M), matmul(V, M))
    h = [sum(hs[r] * M[r][j] for r in range(n)) for j in range(n)]
    return V, hs, M, U, h


def check_valid_output(run, V, n):
    need(run.status == 'obtuse', 'valid input rejected: ' + run.status)
    cols = sorted(tuple(run.M[r][j] for r in range(n)) for j in range(n))
    simples = sorted(tuple(1 if r == j else 0 for r in range(n)) for j in range(n))
    need(cols == simples, 'valid output is not the simple system')


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 20261212
    rng = random.Random(seed)
    stats = dict(runs=0, steps=0, stretches=0, maxstretch=0, marks=0, maxkey=0, intervals=0, shifts=0,
                 rejects=0, maxratio=0.0)
    fam_steps = {}
    for n in range(3, 9):
        for fam in ['valid', 'affine', 'random']:
            for _ in range(trials):
                if fam == 'valid':
                    V, hs, M, U, h = valid_instance(rng, n, rng.choice(['random', 'tree']), rng.randint(2, 6 * n),
                                                    rng.choice([1, 5, 1000]))
                    need(check_upper(U), 'model frame not unitriangular')
                elif fam == 'affine':
                    if n < 3:
                        continue
                    V, hs, M, U, h = affine_instance(rng, n, 2 ** rng.choice([4, 12, 40, 140]), rng.randint(0, 4))
                else:
                    V = None
                    U = ident(n)
                    for i in range(n):
                        for j in range(i + 1, n):
                            U[i][j] = rng.randint(-3, 3)
                    h = [rng.choice([-1, 1]) * rng.randint(1, 30) for _ in range(n)]
                    M = None
                run = descend(U, h, M)
                need(run.status != 'maxsteps', 'no termination')
                nsteps = sum(1 for r in run.log if 'h_after' in r)
                bound = global_bound(n, run.H0)
                need(nsteps <= bound, 'global bound')
                stats['maxratio'] = max(stats['maxratio'], nsteps / bound)
                if run.status.startswith('reject'):
                    stats['rejects'] += 1
                if fam in ('valid', 'affine'):
                    check_valid_output(run, V, n)
                if run.status == 'obtuse':
                    A = run.Afinal
                    need(all(A[i][j] <= 0 for i in range(n) for j in range(n) if i != j), 'output not obtuse')
                    if run.M is not None:
                        Uc = matmul(transpose(run.M), matmul(V, run.M))
                        need(Uc == run.E, 'E != M^T V M')
                analyze(run, n, stats)
                stats['runs'] += 1
                stats['steps'] += nsteps
                fs = fam_steps.setdefault((fam, n), [0, 0])
                fs[0] += 1
                fs[1] = max(fs[1], nsteps)
    print('all checks passed')
    for k, v in sorted(stats.items()):
        print('  %s: %s' % (k, v))
    print('  max steps per (family, n):', {('%s%d' % k): v[1] for k, v in sorted(fam_steps.items())})


if __name__ == '__main__':
    main()
