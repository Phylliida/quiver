"""Python re-implementation of the committed slim pipeline (sanity checks only).

std TM --simStd--> modular machine --presRels--> presentation (gens Fin(n+4))
  --twoGenWord--> words in a=0, t=1 --substW--> words in Gen 2 --wmat--> normals v_i
  --> Amat, Lodd, Emat, Kstar, pT, data rows, M7S entry sizes.

Mirrors: WordProblem/SimulateStd.lean, Presentation.lean, Defs.lean, TwoGen.lean,
Tang/PingPong.lean, Words.lean, Frame.lean, Lam.lean, Instance.lean, InstanceS.lean.
"""
import sys

R, L = 'R', 'L'


def parse_bb(s):
    segs = s.split('_')
    nS = len(segs[0]) // 3
    Q = len(segs)
    delta = {}
    for q, seg in enumerate(segs):
        for sym in range(nS):
            e = seg[3 * sym:3 * sym + 3]
            if e == '---':
                delta[(q, sym)] = None
            else:
                delta[(q, sym)] = (int(e[0]), e[1], ord(e[2]) - ord('A'))
    return Q, nS, delta


def sim_std(Q, nS, delta):
    MS = nS + Q + 3
    stD = lambda q: nS + 1 + q
    glD = nS + 1 + Q
    erD = nS + 2 + Q

    def stdRule(q, d):
        e = delta.get((q, max(d - 1, 0)))
        if e is None:
            return ((max(d - 1, 0) + 1) * MS + glD, L)
        w, D, q2 = e
        return ((w + 1) * MS + stD(q2), D)

    def dS(a, b):
        if nS < a < nS + 1 + Q and b <= nS:
            return stdRule(a - (nS + 1), b)
        if a <= nS and nS < b < nS + 1 + Q:
            return stdRule(b - (nS + 1), a)
        if a <= nS and b == glD:
            return (erD, R) if a == 0 else (a * MS + glD, L)
        if a == erD and b <= nS:
            return (0, R) if b == 0 else (erD, R)
        return None

    quads = []
    for a in range(MS):
        for b in range(MS):
            r = dS(a, b)
            if r is not None:
                quads.append((a, b, r[0], r[1]))
    return MS, quads, stD(0)


# ---------- presentation (generators 0..n+3: t=0, x=1, y=2, r_j=3+j, k=n+3) ----------

def inv_word(w):
    return [(g, not s) for (g, s) in reversed(w)]


def t_word(al, be, gT=0, gX=1, gY=2):
    return ([(gX, False)] * al + [(gY, False)] * be + [(gT, True)] +
            [(gY, True)] * be + [(gX, True)] * al)


def conjW(g, w, w2):
    return [(g, True)] + w + [(g, False)] + inv_word(w2)


def pres_rels(M, quads):
    n = len(quads)
    gT, gX, gY, gK = 0, 1, 2, n + 3
    rels = [[(gX, True), (gY, True), (gX, False), (gY, False)]]
    for j, (a, b, c, D) in enumerate(quads):
        g = 3 + j
        srcT = t_word(a, b)
        tgtT = t_word(c, 0) if D == R else t_word(0, c)
        srcX = [(gX, True)] * M
        tgtX = [(gX, True)] * (M * M) if D == R else [(gX, True)]
        srcY = [(gY, True)] * M
        tgtY = [(gY, True)] if D == R else [(gY, True)] * (M * M)
        rels += [conjW(g, srcT, tgtT), conjW(g, srcX, tgtX), conjW(g, srcY, tgtY)]
    kc = lambda g: [(gK, True), (g, True), (gK, False), (g, False)]
    rels.append(kc(gT))
    rels += [kc(3 + j) for j in range(n)]
    return n + 4, rels


def comm_word(n, al, be):
    gK = n + 3
    tw = t_word(al, be)
    return [(gK, True)] + tw + [(gK, False)] + inv_word(tw)


# ---------- two generators ----------

def wW(i):
    A, T = 0, 1
    return ([(T, True), (T, True)] + [(A, False)] * i + [(T, False), (A, True), (T, True)] +
            [(A, True)] * i + [(T, False), (T, False)] + [(A, False)] * i +
            [(T, True), (A, False), (T, False)] + [(A, True)] * i)


def two_gen_word(u, wfun=wW):
    out = []
    for (g, s) in u:
        w = wfun(g + 1)
        out += w if s else inv_word(w)
    return out


def free_reduce(w):
    st = []
    for x in w:
        if st and st[-1][0] == x[0] and st[-1][1] != x[1]:
            st.pop()
        else:
            st.append(x)
    return st


# ---------- Tang side ----------

def gmat(j):
    return (1 + 16 * j, -64 * j * j, 4, 1 - 16 * j)


def adj2(m):
    a, b, c, d = m
    return (d, -b, -c, a)


def mmul(m, n):
    a, b, c, d = m
    e, f, g, h = n
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


# Gen 2 letters: ('x',), ('pad',e), ('t',i), ('s',i); idx as in PingPong.lean
def gen_idx(q):
    if q[0] == 'x':
        return 1
    if q[0] == 'pad':
        return 2 + q[1]
    if q[0] == 't':
        return 4 + 2 * q[1]
    return 5 + 2 * q[1]


def substW(u):
    out = []
    for (i, s) in u:
        if s:
            out += [(('t', i), True), (('s', i), True)]
        else:
            out += [(('s', i), False), (('t', i), False)]
    return out


def all_gens(k):
    g = [('x',), ('pad', 0), ('pad', 1)]
    for i in range(k):
        g += [('t', i), ('s', i)]
    return g


def wmat(w, letter=None):
    if letter is None:
        letter = lambda q: gmat(gen_idx(q))
    m = (1, 0, 0, 1)
    cache = {}
    for (q, s) in w:
        key = (q, s)
        if key not in cache:
            g = letter(q)
            cache[key] = g if s else adj2(g)
        m = mmul(m, cache[key])
    return m


def bil(x, y):
    # V4 order (00,01,10,11) = (a,b,c,d)
    return x[0] * y[3] - x[1] * y[2] - x[2] * y[1] + x[3] * y[0]


def bits(z):
    return abs(z).bit_length()


def maxbits(m):
    return max(bits(z) for z in m)


def g_list(k, rels):
    gens = all_gens(k)
    sub = [substW(r) for r in rels]
    TW = [[(q, True)] for q in gens] + sub + [[(q, True)] + s for q in gens for s in sub]
    return [[]] + TW


def build(Q, nS, delta, tape=()):
    M, quads, a0 = sim_std(Q, nS, delta)
    k, rels = pres_rels(M, quads)
    n = len(quads)
    MS = M
    beta = 0
    for s in reversed(tape):
        beta = s + 1 + MS * beta
    u = comm_word(n, a0, beta)
    return dict(M=M, quads=quads, k=k, rels=rels, u=u)


if __name__ == '__main__':
    tm = sys.argv[1] if len(sys.argv) > 1 else '1RA---'
    Q, nS, delta = parse_bb(tm)
    d = build(Q, nS, delta)
    print('M', d['M'], 'quads', len(d['quads']), 'k', d['k'], 'r', len(d['rels']))
