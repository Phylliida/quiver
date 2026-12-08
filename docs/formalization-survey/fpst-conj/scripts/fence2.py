#!/usr/bin/env python3
"""FPST double plabic fences (FPST Def 12.1): words of letters (t, l), t in {'s','t'} (sigma: black bottom / white
top; tau: black top / white bottom), l = level.  Quiver Q(Phi(w)) (closed form):
 faces = positions e having an earlier letter at the same level (face (prev(e), e));
 same level consecutive faces F=(c1,c2), F'=(c2,c3): F -> F' if c2 is sigma, F' -> F if tau;
 level-l face F=(e1,e2), level-(l+1) face G=(f1,f2) with max(e1,f1) < min(e2,f2): u = max, v = min (letters);
 colour on strand l+1: level-l sigma top = white, level-l tau top = black, level-(l+1) sigma bottom = black,
 level-(l+1) tau bottom = white; (u,v) = (white, black): F -> G; (black, white): G -> F; else nothing.
"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'fpst', 'scripts'))
from scan import Scan, same_up_to_reversal, random_scan
from qutil import mutate, relabel, neg


def faces(w):
    last = {}; F = {}
    for x, (t, l) in enumerate(w):
        if l in last:
            F[x] = (l, last[l], x)
        last[l] = x
    return F


def colour_on(w, x, strand):
    t, l = w[x]
    if l == strand - 1:        # connector below the strand: its top end
        return 'W' if t == 's' else 'B'
    if l == strand:            # connector above the strand: its bottom end
        return 'B' if t == 's' else 'W'
    raise ValueError


def fence_quiver(w):
    F = faces(w); keys = sorted(F); idx = {x: i for i, x in enumerate(keys)}
    n = len(keys); B = [[0] * n for _ in range(n)]
    def arrow(a, b):
        B[idx[a]][idx[b]] += 1; B[idx[b]][idx[a]] -= 1
    for e, (l, e1, e2) in F.items():
        for f, (m, f1, f2) in F.items():
            if m == l and f1 == e2:              # F=(e1,e2), F'=(e2,f2) consecutive
                if w[e2][0] == 's':
                    arrow(e, f)
                else:
                    arrow(f, e)
            if m == l + 1 and max(e1, f1) < min(e2, f2):
                u, v = max(e1, f1), min(e2, f2)
                cu, cv = colour_on(w, u, l + 1), colour_on(w, v, l + 1)
                if (cu, cv) == ('W', 'B'):
                    arrow(e, f)
                elif (cu, cv) == ('B', 'W'):
                    arrow(f, e)
    return B, keys


def phi(sc):
    """FPST Def 12.3: caps -> sigma; node -> sigma tau.  Returns word and map scan-vertex -> face key."""
    w = []; vmap = {}
    for x, (t, l) in enumerate(sc.ev):
        if t == 'cap':
            w.append(('s', l)); pos_first = len(w) - 1
        else:
            w.append(('s', l)); pos_first = len(w) - 1
            w.append(('t', l)); vmap[('n', x)] = len(w) - 1      # node face = (sigma, tau)
        vmap[('r', x)] = pos_first                            # region ending at event x = face ending at its first letter
    return w, vmap


def beta_word(w):
    """FPST Def 12.5: sigma letters left to right, then tau letters right to left (as sigma)."""
    return [l for (t, l) in w if t == 's'] + [l for (t, l) in reversed(w) if t == 't']


def test_phi(seed, N):
    rng = random.Random(seed); ok = bad = 0; signs = set()
    for _ in range(N):
        sc = random_scan(rng, 6, 10)
        B, col, V = sc.ag_quiver()
        w, vmap = phi(sc)
        Bf, keys = fence_quiver(w)
        kidx = {x: i for i, x in enumerate(keys)}
        # exact comparison with the explicit vertex map, up to a global sign
        if set(vmap[v] for v in V if v in vmap) != set(keys) or len(V) != len(keys):
            bad += 1; print('vertex mismatch', sc.k, sc.L, sc.w, sc.R); continue
        n = len(V)
        P = [kidx[vmap[v]] for v in V]
        same = all(B[i][j] == Bf[P[i]][P[j]] for i in range(n) for j in range(n))
        rev = all(B[i][j] == -Bf[P[i]][P[j]] for i in range(n) for j in range(n))
        if same or rev:
            ok += 1; signs.add('same' if same and n else ('rev' if rev and n else 'empty'))
        else:
            bad += 1; print('MISMATCH', sc.k, sc.L, sc.w, sc.R)
    print('phi test: ok', ok, 'bad', bad, signs)


def test_casals(seed, N):
    from fences import fence_quiver as casals
    rng = random.Random(seed); ok = bad = 0
    for _ in range(N):
        k = rng.randint(2, 6)
        beta = [rng.randint(1, k - 1) for _ in range(rng.randint(0, 14))]
        Bc, fc, order, arrows = casals(beta)
        Bf, keys = fence_quiver([('s', l) for l in beta])
        # casals faces in creation order = increasing right-end position = keys order
        if Bc == Bf:
            ok += 1
        else:
            bad += 1; print('casals mismatch', beta)
    print('casals test: ok', ok, 'bad', bad)


if __name__ == '__main__':
    test_casals(1, 500)
    test_phi(1, 500)


def phi_par(sc, par):
    """Node at level l -> (sigma, tau) if l % 2 == par else (tau, sigma); caps -> sigma."""
    w = []; vmap = {}
    for x, (t, l) in enumerate(sc.ev):
        if t == 'cap':
            w.append(('s', l)); pos_first = len(w) - 1
        else:
            a, b = (('s', l), ('t', l)) if l % 2 == par else (('t', l), ('s', l))
            w.append(a); pos_first = len(w) - 1
            w.append(b); vmap[('n', x)] = len(w) - 1
        vmap[('r', x)] = pos_first
    return w, vmap


def compare_exact(sc, w, vmap):
    B, col, V = sc.ag_quiver()
    Bf, keys = fence_quiver(w)
    kidx = {x: i for i, x in enumerate(keys)}
    n = len(V)
    P = [kidx[vmap[v]] for v in V]
    same = all(B[i][j] == Bf[P[i]][P[j]] for i in range(n) for j in range(n))
    rev = all(B[i][j] == -Bf[P[i]][P[j]] for i in range(n) for j in range(n))
    return same, rev


def test_phi_par(seed, N):
    rng = random.Random(seed); res = {0: [0, 0, 0], 1: [0, 0, 0]}
    for _ in range(N):
        sc = random_scan(rng, 6, 10)
        for par in (0, 1):
            same, rev = compare_exact(sc, *phi_par(sc, par))
            res[par][0 if same and not rev else (1 if rev and not same else 2 if same and rev else 2)] += (1 if (same or rev) else 0)
            if not (same or rev):
                res[par][2] += 0
        # count failures
    print('phi_par results [same, rev, both]:', res)


def test_phi_par_fail(seed, N):
    rng = random.Random(seed); fails = {0: 0, 1: 0}; sames = {0: 0, 1: 0}; revs = {0: 0, 1: 0}
    for _ in range(N):
        sc = random_scan(rng, 6, 10)
        for par in (0, 1):
            same, rev = compare_exact(sc, *phi_par(sc, par))
            if same: sames[par] += 1
            if rev: revs[par] += 1
            if not (same or rev): fails[par] += 1
    print('par: fails', fails, 'same', sames, 'rev', revs)


def faces_keyed(w):
    B, keys = fence_quiver(w)
    return B, keys


def check_swap(w, p, expect):
    """Swap letters p, p+1.  expect: 'relabel' or 'mutate' (at the face key p+1 of the original word, i.e. the face
    between them, which must be at the same level).  Faces are keyed by right-end position; the key map is the
    transposition (p p+1) on keys.  Returns True if Q(w') = relabel(mu(Q(w)))."""
    w2 = w[:]; w2[p], w2[p + 1] = w2[p + 1], w2[p]
    B1, k1 = fence_quiver(w); B2, k2 = fence_quiver(w2)
    if expect == 'mutate':
        B1 = mutate(B1, k1.index(p + 1))
    tr = lambda x: p + 1 if x == p else (p if x == p + 1 else x)
    if sorted(tr(x) for x in k1) != k2:
        return False
    i1 = {x: i for i, x in enumerate(k1)}
    n = len(k2)
    return all(B2[i][j] == B1[i1[tr(k2[i])]][i1[tr(k2[j])]] for i in range(n) for j in range(n))


def check_braid(w, p):
    """w[p:p+3] = s_i s_{i+1} s_i (or s_{i+1} s_i s_{i+1}); replace by the other; Q(w') = relabel(mu_{face p+2} Q(w)),
    key map transposition (p p+1)."""
    (t0, a), (t1, b), (t2, c) = w[p], w[p + 1], w[p + 2]
    w2 = w[:]; w2[p] = ('s', b); w2[p + 1] = ('s', a); w2[p + 2] = ('s', b)
    B1, k1 = fence_quiver(w); B2, k2 = fence_quiver(w2)
    B1 = mutate(B1, k1.index(p + 2))
    tr = lambda x: p + 1 if x == p else (p if x == p + 1 else x)
    if sorted(tr(x) for x in k1) != k2:
        return False
    i1 = {x: i for i, x in enumerate(k1)}
    n = len(k2)
    return all(B2[i][j] == B1[i1[tr(k2[i])]][i1[tr(k2[j])]] for i in range(n) for j in range(n))


def random_double(rng, k, L):
    return [(rng.choice('st'), rng.randint(1, k - 1)) for _ in range(L)]


def test_moves(seed, N):
    rng = random.Random(seed)
    stats = {}
    def rec(name, ok):
        s = stats.setdefault(name, [0, 0]); s[0 if ok else 1] += 1
    for _ in range(N):
        k = rng.randint(2, 6); w = random_double(rng, k, rng.randint(2, 14))
        p = rng.randrange(len(w) - 1)
        (t0, a), (t1, b) = w[p], w[p + 1]
        if abs(a - b) >= 2:
            rec('far', check_swap(w, p, 'relabel'))
        elif a == b and t0 == 't' and t1 == 's':
            rec('tau_sigma_same', check_swap(w, p, 'mutate'))
        elif a == b and t0 == 's' and t1 == 't':
            rec('sigma_tau_same', check_swap(w, p, 'mutate'))
        elif abs(a - b) == 1 and t0 != t1:
            rec('flip', check_swap(w, p, 'relabel'))
        elif abs(a - b) == 1 and t0 == t1:
            rec('adj_same_type_swap(expect fail)', check_swap(w, p, 'relabel'))
        # last letter type change
        w2 = w[:]; w2[-1] = ('t' if w[-1][0] == 's' else 's', w[-1][1])
        rec('last_type', fence_quiver(w) == fence_quiver(w2))
        w3 = w[:]; w3[0] = ('t' if w[0][0] == 's' else 's', w[0][1])
        rec('first_type', fence_quiver(w) == fence_quiver(w3))
        # braid move on sigma letters: insert a pattern
        if k >= 3:
            i = rng.randint(1, k - 2); q = rng.randrange(len(w) + 1)
            pat = [('s', i), ('s', i + 1), ('s', i)] if rng.random() < .5 else [('s', i + 1), ('s', i), ('s', i + 1)]
            ww = w[:q] + pat + w[q:]
            rec('braid', check_braid(ww, q))
            # braid move with tau letters (mirror): tau_i tau_{i+1} tau_i
            pat2 = [('t', x[1]) for x in pat]
            ww2 = w[:q] + pat2 + w[q:]
            w3b = ww2[:]; w3b[q] = ('t', pat[1][1]); w3b[q + 1] = ('t', pat[0][1]); w3b[q + 2] = ('t', pat[1][1])
            B1, k1 = fence_quiver(ww2); B2, k2 = fence_quiver(w3b)
            Bm = mutate(B1, k1.index(q + 2))
            tr = lambda x: q + 1 if x == q else (q if x == q + 1 else x)
            i1 = {x: i for i, x in enumerate(k1)}; n = len(k2)
            ok = sorted(tr(x) for x in k1) == k2 and all(B2[a_][b_] == Bm[i1[tr(k2[a_])]][i1[tr(k2[b_])]] for a_ in range(n) for b_ in range(n))
            rec('braid_tau', ok)
        # Markov: add strand k+1 with one sigma_k anywhere
        q = rng.randrange(len(w) + 1)
        wm = w[:q] + [('s', k)] + w[q:]
        B1, k1 = fence_quiver(w); B2, k2 = fence_quiver(wm)
        tr = lambda x: x if x < q else x + 1
        rec('markov', [tr(x) for x in k1] == k2 and B1 == B2)
    for kname, v in stats.items():
        print('%-35s ok %5d  fail %5d' % (kname, v[0], v[1]))
