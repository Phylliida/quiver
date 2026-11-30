"""Evaluate bit-size reductions (python3 -I variants.py TM [options]).

Presentation variants (original generators, before two-gen):
  pow=none   committed presRels
  pow=bin    binary power generators x_e = x^(2^e), y_e = y^(2^e), e = 1..E (E = floor(log2(M^2)))
  pow=baseM  x1 = x^M, x2 = x1^M, y1, y2
Generator order: 'committed' (t,x,y,[pow],r_j,k) or 'k-first' (t,x,y,k,[pow],r_j).
Letters: 'committed' (a -> gmat4 gmat5, t -> gmat6 gmat7), 'g01' (a -> gmat0, t -> gmat1 via Nielsen),
         'sanov' (a -> U, t -> V).
Frame: 'uniform' (Lodd) or 'pair' (L_ij = |A_ij|/2 + 4).
Scales: 'big' (p_f > Kstar) or 'small' (p_f > 4, p_f in [P0, P0 + 2mT + 3], P0^2 > P0 + 2mT + 3).
"""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pipeline import parse_bb, sim_std, inv_word, conjW, wW, gmat, adj2, mmul, bil, bits, R, L

U = (1, 4, 0, 1)
V = (1, 0, 4, 1)
IDM = (1, 0, 0, 1)


def mpow(m, n):
    r = IDM
    if n < 0:
        m = adj2(m); n = -n
    b = m
    while n:
        if n & 1:
            r = mmul(r, b)
        b = mmul(b, b)
        n >>= 1
    return r


def make_pres(Q, nS, delta, pow_='none', order='committed', tape=()):
    M, quads, a0 = sim_std(Q, nS, delta)
    n = len(quads)
    # symbolic generator names, numbered at the end
    names = ['t', 'x', 'y']
    E = 0
    if pow_ in ('bin', 'binM', 'nafM'):
        E = (M * M).bit_length() - (0 if pow_ == 'nafM' else 1)
        pw = [('X', e) for e in range(1, E + 1)] + [('Y', e) for e in range(1, E + 1)]
        if pow_ in ('binM', 'nafM'):
            pw += [('XM', 1), ('XM', 2), ('YM', 1), ('YM', 2)]
    elif pow_ == 'baseM':
        pw = [('X', 1), ('X', 2), ('Y', 1), ('Y', 2)]
    else:
        pw = []
    rj = [('r', j) for j in range(n)]
    if order == 'committed':
        names = names + pw + rj + ['k']
    elif order == 'append':
        names = names + rj + ['k'] + pw
    else:
        names = names + ['k'] + pw + rj
    idx = {nm: i for i, nm in enumerate(names)}
    g = lambda nm: idx[nm]

    def powx(base, c):
        # word for base^c (c >= 0) with base in 'x','y'
        B = 'X' if base == 'x' else 'Y'
        if pow_ == 'none':
            return [(g(base), True)] * c
        if pow_ == 'binM' and c in (M, M * M):
            return [(g((B + 'M', 1 if c == M else 2)), True)]
        if pow_ in ('nafM',) and c in (M, M * M):
            return [(g((B + 'M', 1 if c == M else 2)), True)]
        if pow_ == 'nafM':
            w = []
            e = 0
            cc = c
            while cc:
                if cc & 1:
                    d = 2 - (cc & 3)   # +1 or -1
                    cc -= d
                    w.append(((g(base) if e == 0 else g((B, e))), d == 1))
                cc >>= 1
                e += 1
            return w
        if pow_ in ('bin', 'binM'):
            w = []
            for e in range(c.bit_length()):
                if (c >> e) & 1:
                    w.append((g(base), True) if e == 0 else (g((B, e)), True))
            return w
        if pow_ == 'baseM':
            c2, rem = divmod(c, M * M)
            c1, c0 = divmod(rem, M)
            return [(g((B, 2)), True)] * c2 + [(g((B, 1)), True)] * c1 + [(g(base), True)] * c0

    def tw(al, be):
        return inv_word(powx('x', al)) + inv_word(powx('y', be)) + [(g('t'), True)] + powx('y', be) + powx('x', al)

    rels = [[(g('x'), True), (g('y'), True), (g('x'), False), (g('y'), False)]]
    # defining relators of power generators
    if pow_ in ('bin', 'binM', 'nafM'):
        for base, B in (('x', 'X'), ('y', 'Y')):
            prev = g(base)
            for e in range(1, E + 1):
                rels.append([(g((B, e)), False), (prev, True), (prev, True)])
                prev = g((B, e))
    if pow_ in ('binM', 'nafM'):
        for base, B in (('x', 'X'), ('y', 'Y')):
            for lev, c in ((1, M), (2, M * M)):
                if pow_ == 'binM':
                    w = []
                    for e in range(c.bit_length()):
                        if (c >> e) & 1:
                            w.append((g(base), True) if e == 0 else (g((B, e)), True))
                else:
                    w = powx(base, c + 0) if False else None
                    # naf word computed directly
                    w = []
                    e = 0; cc = c
                    while cc:
                        if cc & 1:
                            d = 2 - (cc & 3); cc -= d
                            w.append(((g(base) if e == 0 else g((B, e))), d == 1))
                        cc >>= 1; e += 1
                rels.append([(g((B + 'M', lev)), False)] + w)
    elif pow_ == 'baseM':
        for base, B in (('x', 'X'), ('y', 'Y')):
            rels.append([(g((B, 1)), False)] + [(g(base), True)] * M)
            rels.append([(g((B, 2)), False)] + [(g((B, 1)), True)] * M)
    for j, (a, b, c, D) in enumerate(quads):
        r = g(('r', j))
        srcT = tw(a, b)
        tgtT = tw(c, 0) if D == R else tw(0, c)
        srcX = powx('x', M)
        tgtX = powx('x', M * M) if D == R else [(g('x'), True)]
        srcY = powx('y', M)
        tgtY = [(g('y'), True)] if D == R else powx('y', M * M)
        rels += [conjW(r, srcT, tgtT), conjW(r, srcX, tgtX), conjW(r, srcY, tgtY)]
    kc = lambda h: [(g('k'), True), (h, True), (g('k'), False), (h, False)]
    rels.append(kc(g('t')))
    rels += [kc(g(('r', j))) for j in range(n)]
    beta = 0
    for s in reversed(tape):
        beta = s + 1 + M * beta
    tw0 = tw(a0, beta)
    u = [(g('k'), True)] + tw0 + [(g('k'), False)] + inv_word(tw0)
    return dict(M=M, n=n, k=len(names), rels=rels, u=u, names=names)


def two_gen(w):
    out = []
    for (gg, s) in w:
        ww = wW(gg + 1)
        out += ww if s else inv_word(ww)
    return out


def letters(kind):
    """Return (Ma, Mt, gens) : matrices of a, t and the 7 single-letter normals (x,pad0,pad1,t0,s0,t1,s1)."""
    if kind == 'committed':
        G = {j: gmat(j) for j in range(1, 8)}
        Ma = mmul(G[4], G[5]); Mt = mmul(G[6], G[7])
        gens = [G[1], G[2], G[3], G[4], G[5], G[6], G[7]]
    elif kind == 'g01':
        A0, A1, X, P0d, P1d, Pa, Pt = gmat(0), gmat(1), gmat(2), gmat(3), gmat(4), gmat(-1), gmat(5)
        Ma, Mt = A0, A1
        gens = [X, P0d, P1d, mmul(A0, Pa), adj2(Pa), mmul(A1, Pt), adj2(Pt)]
    elif kind == 'g01h':
        gh = lambda j: (1 + 8 * j, -16 * j * j, 4, 1 - 8 * j)
        A0, A1, X, P0d, P1d, Pa, Pt = gh(0), gh(1), gh(2), gh(3), gh(4), gh(-1), gh(5)
        Ma, Mt = A0, A1
        gens = [X, P0d, P1d, mmul(A0, Pa), adj2(Pa), mmul(A1, Pt), adj2(Pt)]
    elif kind == 'sanov':
        Ma, Mt = U, V
        P = [gmat(j) for j in range(1, 6)]   # placeholders (only sizes matter)
        gens = [P[0], P[1], P[2], mmul(U, P[3]), adj2(P[3]), mmul(V, P[4]), adj2(P[4])]
    return Ma, Mt, gens


def word_mat(w, Ma, Mt):
    # w in letters 0 = a, 1 = t; use run-length powers
    m = IDM
    i = 0
    n = len(w)
    while i < n:
        gch, s = w[i]
        e = 0
        while i < n and w[i][0] == gch:
            e += 1 if w[i][1] else -1
            i += 1
        m = mmul(m, mpow(Ma if gch == 0 else Mt, e))
    return m


LOG2 = math.log10(2)


def ndig(z):
    return int(abs(z).bit_length() * LOG2) + 1


def evaluate(pres, letter_kind='committed', frame='uniform', scales='big', verbose=True, allpairs=True):
    rels = pres['rels']
    r = len(rels)
    mT = 8 * (1 + r)
    N = 50 * mT + 52
    Ma, Mt, gens = letters(letter_kind)
    rels2 = [two_gen(w) for w in rels]
    relm = [word_mat(w, Ma, Mt) for w in rels2]
    normals = [IDM] + gens + relm + [mmul(gq, rm) for gq in gens for rm in relm]
    assert len(normals) == mT
    nb = [max(bits(z) for z in v) for v in normals]
    # input word target
    u2 = two_gen(pres['u'])
    Wu = word_mat(u2, Ma, Mt)
    Xm = gens[0]
    W = mmul(mmul(mmul(Xm, Wu), adj2(Xm)), adj2(Wu))   # [x, subst u]
    # Gram matrix stats
    maxA = 0
    sumbitsA = 0
    sumdig_pair = 0   # decimal digits of |A_ij| + 4
    vs = normals
    for i in range(mT):
        vi = vs[i]
        a0, a1, a2, a3 = vi
        for j in range(i + 1, mT):
            vj = vs[j]
            A = a0 * vj[3] - a1 * vj[2] - a2 * vj[1] + a3 * vj[0]
            aA = abs(A)
            if aA > maxA:
                maxA = aA
            sumbitsA += aA.bit_length()
            if frame == 'pair':
                sumdig_pair += int((aA + 4).bit_length() * LOG2) + 1
    pairs = mT * (mT - 1) // 2
    idxlen = 2 * len(str(N - 1)) - 1   # rough average of two indices
    linechars = idxlen + 4   # spaces, sign, newline
    if frame == 'uniform':
        Lodd = 2 * maxA + 3
        Kst = Lodd + maxA // 2
        dig = ndig(Lodd)
        main_bytes = 16 * pairs * (dig + linechars)
        main_bits_max = Kst.bit_length()
        Kst_row = Kst
    else:
        Kst = maxA + 4
        main_bytes = 8 * pairs * (1 + linechars) + 8 * sumdig_pair + 8 * pairs * linechars
        main_bits_max = Kst.bit_length()
        Kst_row = 4
    # scales
    nfr = 2 * mT + 4
    if scales == 'big':
        P0 = Kst + nfr + 1
    else:
        P0 = max(Kst_row + 1, 2)
        while P0 * P0 <= P0 + nfr - 1:
            P0 += 1
    pmax = P0 + nfr - 1
    tri = 4 * pmax * pmax
    vmax = max(max(abs(z) for z in v) for v in normals)
    dataX = 8 * pmax * vmax
    # Y data: bil(W E_a, v)
    ymax = 0
    for v in normals:
        for a in range(4):
            p1, p2 = divmod(a, 2)
            WE = [0, 0, 0, 0]
            for i0 in range(2):
                WE[2 * i0 + p2] = W[2 * i0 + p1]
            ymax = max(ymax, abs(bil(WE, v)))
    dataY = 8 * pmax * ymax
    # border bytes (rough): data rows 16 mT entries; markers 4mT; gadgets ~ 64 mT of 4p; triangles ~ (2mT+4)*2*(1+3)
    border_bytes = 16 * mT * (ndig(dataY) + linechars) + 4 * mT * (ndig(8 * pmax) + linechars) \
        + 64 * mT * (ndig(4 * pmax) + linechars) + (2 * mT + 4) * 8 * (ndig(tri) + linechars) \
        + 32 * mT * (1 + linechars)
    total = main_bytes + border_bytes
    res = dict(r=r, mT=mT, N=N, relbits_sum=sum(max(bits(z) for z in m) for m in relm),
               relbits_max=max(max(bits(z) for z in m) for m in relm),
               len2_sum=sum(len(w) for w in rels2), len2_max=max(len(w) for w in rels2),
               nb_mean=sum(nb) / mT, nb_max=max(nb), maxA_bits=maxA.bit_length(),
               meanA_bits=sumbitsA / pairs, main_max_bits=main_bits_max,
               p_bits=pmax.bit_length(), tri_bits=tri.bit_length(), dataX_bits=dataX.bit_length(),
               dataY_bits=dataY.bit_length(), W_bits=max(bits(z) for z in W),
               main_GB=main_bytes / 1e9, border_GB=border_bytes / 1e9, total_GB=total / 1e9,
               maxentry_bits=max(main_bits_max, tri.bit_length(), dataX.bit_length(), dataY.bit_length()))
    if verbose:
        print('  ' + ', '.join(f'{k}={v:.4g}' if isinstance(v, float) else f'{k}={v}' for k, v in res.items()))
    return res


if __name__ == '__main__':
    tm = sys.argv[1]
    Q, nS, delta = parse_bb(tm)
    configs = [a for a in sys.argv[2:]]
    for cfg in configs:
        pow_, order, lk, fr, sc = cfg.split(',')
        pres = make_pres(Q, nS, delta, pow_, order)
        print(f'{tm} [{cfg}] k={pres["k"]}')
        evaluate(pres, lk, fr, sc)
