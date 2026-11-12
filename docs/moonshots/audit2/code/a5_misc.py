"""(1) Finding 7 of select/REPORT: NO inputs where no class of Lambda(B) has a one-signed Perron vector.
    Own chordless-cycle enumeration and winding numbers; own flip-class enumeration; own spectral data.
(2) Bit growth of the solver's Schur-Cohn strict-dominance test (mutation_acyclic.strictly_dominant), used in
    'Spectral' at O_0: coefficient bit-length of the recursion in Q(rho), on triangle+tail quivers.
"""
import sys, json, time, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/audit2/code')
from alib2 import *

def chordless_cycles(B):
    n = len(B); adj = {v: {w for w in range(n) if B[v][w]} for v in range(n)}; out = []
    for k in range(3, n + 1):
        for S in itertools.combinations(range(n), k):
            Ss = set(S)
            if any(len(adj[v] & Ss) != 2 for v in S): continue
            # induced subgraph 2-regular; connected?
            cyc = [S[0]]; prev = None
            while True:
                nxt = [w for w in adj[cyc[-1]] & Ss if w != prev and (len(cyc) < 2 or w != cyc[-2])]
                w = nxt[0] if nxt else None
                if w == S[0] or w is None: break
                prev = cyc[-1]; cyc.append(w)
            if len(cyc) == k: out.append(cyc)
    return out

def wind(B, cyc, pos):
    k = len(cyc); w = 0
    for i in range(k):
        a, b = cyc[i], cyc[(i + 1) % k]
        if B[a][b] > 0 and pos[a] > pos[b]: w += 1
        if B[a][b] < 0 and pos[a] < pos[b]: w -= 1
    return w

def in_Lambda(B, order):
    pos = {v: i for i, v in enumerate(order)}
    for c in chordless_cycles(B):
        k = len(c)
        fwd = all(B[c[i]][c[(i + 1) % k]] > 0 for i in range(k)); bwd = all(B[c[i]][c[(i + 1) % k]] < 0 for i in range(k))
        t = 1 if fwd else (-1 if bwd else 0)
        if wind(B, c, pos) != t: return False
    return True

def part1():
    sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/select/code')
    import select_lib as SL
    for u in [(1, -2, 0, 0, -1, 0, 1, -2, 2, -1, 0, -1, 0, 2, 1), (0, 0, 0, -2, -2, 0, -1, 0, 1, -2, 2, -1, 0, 0, 1)]:
        B = from_upper(u); n = len(B)
        lam0 = SL.lambda_from_basis(B)
        # independent: brute-force all cyclic orders for an element of Lambda(B)
        lamb = next((o for o in itertools.permutations(range(n)) if o[0] == 0 and in_Lambda(B, o)), None)
        r = dict(u=u, lam0=lam0, lam0_in_Lambda=(lam0 is not None and in_Lambda(B, lam0)), brute=lamb)
        O0 = orient_from_order(B, lamb); F = flip_class(n, O0)
        # every element of Lambda(B) (brute force) lies in F?
        allL = {orient_from_order(B, o) for o in itertools.permutations(range(n)) if in_Lambda(B, o)}
        r['Lambda_classes'] = len(allL); r['F'] = len(F); r['Lambda_eq_F'] = (allL == F)
        ones = {'+': 0, '-': 0}; sp0 = None
        for O in F:
            d = spectral_O(B, O, 60)
            if d is None: r['nonwild_class'] = True; continue
            if sp0 is None: sp0 = d
            for tag, key in (('+', 'zp'), ('-', 'zm')):
                s = [sgn(v, mp.mpf(10) ** -30) for v in d[key]]
                if 0 not in s and len(set(s)) == 1: ones[tag] += 1
        r['one_signed_classes'] = ones
        d0 = spectral_O(B, O0, 60)
        for tag, key in (('+', 'zp'), ('-', 'zm')):
            Op = perron_orientation(O0, d0[key], mp.mpf(10) ** -30)
            r['perron_in_F' + tag] = Op in F if Op is not None else 'zero'
        print(json.dumps(r, default=str), flush=True)

def part2():
    sys.path.insert(0, '/home/bepis/math/quiver-mutation')
    import mutation_acyclic as M
    for t in (5, 7, 9, 11, 13, 15, 17):
        n = 3 + t
        B = [[0] * n for _ in range(n)]
        for (i, j, w) in ((0, 1, 1), (1, 2, 2), (2, 0, 2)): B[i][j] = w; B[j][i] = -w
        for k in range(t): B[2 + k][3 + k] = 1; B[3 + k][2 + k] = -1
        order = lin_ext(n, frozenset((x, y) for x in range(n) for y in range(n) if B[x][y] > 0 and not (x == 2 and y == 0))) \
            or tuple(range(n))
        U = M.companion(B, order); c = M.coxeter(U); f, Bs = M.fl_adjugate(c)
        g = M.strip_cyclotomic(f); h = M.squarefree_part(g); iv = M.largest_root_above_one(h)
        R = M.Rho(h, *iv)
        # instrumented copy of strictly_dominant
        nn = len(f) - 1
        F_ = [([0] * i + [f[i]]) if f[i] else [] for i in range(nn + 1)]
        Q = [None] * nn; Q[nn - 1] = F_[nn]
        for i in range(nn - 1, 0, -1): Q[i - 1] = M.padd(F_[i], Q[i])
        a = [R.reduce(q) for q in Q]; bits = []; t0 = time.time()
        while len(a) > 1:
            bits.append(max((abs(x).bit_length() for p in a for x in p), default=0))
            d = len(a) - 1; a0, ad = a[0], a[d]
            if R.sign(M.pmul(M.psub(ad, a0), M.padd(ad, a0))) <= 0: break
            a = [R.reduce(M.psub(M.pmul(ad, a[i + 1]), M.pmul(a0, a[d - 1 - i]))) for i in range(d)]
            if time.time() - t0 > 120: bits.append('timeout'); break
        print(json.dumps(dict(n=n, steps=len(bits), bits=bits, t=round(time.time() - t0, 2))), flush=True)

if __name__ == '__main__':
    if sys.argv[1] == '1': part1()
    else: part2()
