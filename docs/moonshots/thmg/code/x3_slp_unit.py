"""x3 (exact): unit test of the SLP top reduction of xaccelr.py on synthetic numbers games.
A realisation: lattice Z^(r+1), form S0 with the r x r block = A (symmetric GCM), S0[r][j] = p_j, S0[r][r] = 2,
heights h_j > 0 (rationals, as constant polynomials in Z[rho]) and H = h(y) for y = e_r. We run the top reduction of
y modulo S = {e_0..e_{r-1}} (a) fast (closed-form A~1 runs, A~2 jump) and (b) naive (single SLP firings), with the
same g, and require identical final y (the jump/runs compress exactly the SLP play). Also: the end is a T-position
(p <= 0, or the SLP's next firing is case 2) and the macro-step counts are recorded vs X = log2(H/min h).
usage: x3_slp_unit.py OUT NGAMES SEED"""
import sys, json, random, math
from fractions import Fraction as Fr
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/thmg/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
import xaccelr as XA, xalgn
import mutation_acyclic as M

R0 = M.Rho([-2, 0, 1], Fr(1), Fr(2))          # sqrt 2 (only used for signs of constant polynomials)


def fake_state(A, p, h, H):
    r = len(A); n = r + 1
    st = xalgn.XState.__new__(xalgn.XState)
    st.R = R0; st.n = n
    S0 = [[0] * n for _ in range(n)]
    for i in range(r):
        for j in range(r): S0[i][j] = A[i][j]
        S0[i][r] = S0[r][i] = p[i]
    S0[r][r] = 2
    st.S = S0
    den = 1
    for x in list(h) + [H]: den = den * x.denominator // math.gcd(den, x.denominator)
    st.Phi = [[int(x * den)] for x in list(h) + [H]]
    st.G = M.identity(n); st.H = [st.h(v) for v in st.G]; st.zero = False
    st.Gs = M.mat_mul(M.mat_mul(st.G, st.S), M.transpose(st.G))
    return st


def runner(st, **kw):
    ar = XA.XAccelR.__new__(XA.XAccelR)
    ar.st = st; ar.n = st.n; ar.runs = kw.get('runs', True); ar.a2jump = kw.get('a2jump', True)
    ar.check = True; ar.fire_cap = kw.get('fire_cap', 10 ** 6); ar.macro_cap = 10 ** 7; ar.rule = 'slp'
    ar.gmode = kw.get('gmode', 'perron'); ar.trace = None; ar.macros = 0; ar.equiv = 0; ar.jst = kw.get('jst', True)
    return ar


FORCE = None
GCMS3 = [(1, 1, 1), (2, 0, 0), (0, 2, 0), (1, 0, 1), (2, 1, 0), (2, 2, 0), (2, 1, 1), (2, 2, 1), (2, 2, 2),
         (3, 1, 0), (3, 1, 1), (3, 2, 1), (3, 3, 3), (3, 0, 0), (4, 1, 2), (2, 0, 1), (5, 2, 3), (1, 1, 2), (1, 2, 3)]


def game(rng, r, bits):
    if r == 3:
        a, b, c = rng.choice(GCMS3)
        A = [[2, -a, -b], [-a, 2, -c], [-b, -c, 2]]
    elif FORCE == 'a2in4':
        A = [[2, -1, -1, 0], [-1, 2, -1, 0], [-1, -1, 2, 0], [0, 0, 0, 2]]
        for i in range(3):
            A[i][3] = A[3][i] = -rng.choice([0, 0, 1, 1, 2, 3])
        if all(A[i][3] == 0 for i in range(3)): A[0][3] = A[3][0] = -1
    else:
        A = [[2 if i == j else 0 for j in range(r)] for i in range(r)]
        for i in range(r):
            for j in range(i + 1, r):
                A[i][j] = A[j][i] = -rng.choice([0, 0, 1, 1, 2, 2, 3])
    h = [Fr(rng.randint(1000, 9999), rng.randint(1000, 9999)) for _ in range(r)]
    P = rng.choice([3, 10, 100, 1000])
    p = [rng.randint(-P, P) for _ in range(r)]
    if max(p) <= 0: p[rng.randrange(r)] = rng.randint(1, P)
    H = min(h) * Fr(2 ** bits) * Fr(rng.randint(1000, 1999), 1000)
    return A, p, h, H


def one(A, p, h, H, gmode, naive_cap):
    r = len(A)
    st1 = fake_state(A, p, h, H); a1 = runner(st1, gmode=gmode, fire_cap=20000)
    try: e1 = a1.top_reduce(r, list(range(r)))
    except XA.Cap: return dict(typ='?', gmode=gmode, fastcap=1)
    st2 = fake_state(A, p, h, H); a2 = runner(st2, runs=False, a2jump=False, gmode=gmode, fire_cap=naive_cap, jst=False)
    try:
        e2 = a2.top_reduce(r, list(range(r))); same = (st1.G[r] == st2.G[r]); nf = e2['fir']
    except XA.Cap:
        same = 'cap'; nf = None
    mac = e1['M1'] + e1['M2'] + e1['M3']
    mac += e1.get('M4', 0)
    return dict(typ=e1['typ'], gmode=gmode, X=e1['X'], mac=mac, M1=e1['M1'], M2=e1['M2'], M3=e1['M3'], M4=e1.get('M4', 0),
                fir=e1['fir'], naive_fir=nf, same=same, kind=e1['kind'], tl=e1['tl'], ties=e1['ties'])


if __name__ == '__main__':
    out, N, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    force = sys.argv[4] if len(sys.argv) > 4 else None          # 'a2': only A~2 games
    rng = random.Random(seed)
    if force == 'a2': GCMS3[:] = [(1, 1, 1)]
    FORCE = force
    with open(out, 'w') as f:
        for t in range(N):
            r = 3 if force == 'a2' else 4 if force == 'a2in4' else rng.choice([2, 3, 3, 3, 4])
            bits = rng.choice([4, 8, 12, 16, 40, 100, 200])
            A, p, h, H = game(rng, r, bits)
            for gmode in (('perron',) if force == 'a2in4' else ('perron', 'h')):
                try:
                    rec = one(A, p, h, H, gmode, 20000 if bits <= 16 else 3000)
                except AssertionError as ex:
                    rec = dict(err=str(ex)[:100], gmode=gmode)
                rec.update(r=r, bits=bits, A=A, p=p)
                f.write(json.dumps(rec, default=str) + '\n'); f.flush()
