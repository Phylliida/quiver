"""Adversarial search for a NON-terminating first-found adjacent run at SELECT's order, NO inputs only.
usage: sel_hunt.py family n count seed W
families:
  rand   random B (|b| <= W), kept if SELECT passes and decide() says NO
  mcyc   random B with a planted BBH mutation-cyclic triangle (then B is NO automatically)
  fnwalk random mutation walks from the Fomin-Neville quiver Q (NO, n = 4) or from a hard NO core
  plant  a hard-NO core (no vortex, no BBH triangle; found on the fly at n = 4,5) planted as a full
         subquiver of a random quiver of rank n (so B is NO), n = 6..8
s values: the user's algebraic s = 2^(1/(2(n+1))), 1.12, 0.77, and 'near-bad' rationals rounding the
pair-special s* of start pairs (|U_{i,i+1}| >= 3) to 2 and 4 digits.  Runs at dps 60 and 120 (cap 6000);
suspects (different outcome or cap) rerun at dps 240 and printed."""
import sys, random, time
sys.path.insert(0, '/home/bepis/math/quiver-mutation'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import mutation_acyclic as M
import user_v2_sim as S
import ff, tt
from mpmath import mp, mpf, eig, matrix, sqrt
from fractions import Fraction
src = open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/selected_search.py').read()
exec(src.split('rank, count, seed, W')[0].split('mp.dps = 60')[1])
fam, n, count, seed, W = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
rng = random.Random(seed); CAP = 6000

def eigen(U, dps):
    """(rho, lam_+, lam_-) with Sage normalization and the sign rule, or None."""
    mp.dps = dps; m = len(U); c = tt.coxeter(U)
    try: E, ER = eig(matrix(c).T)
    except Exception: return None
    idx = sorted(range(m), key=lambda i: abs(E[i]))
    if abs(abs(E[idx[-1]]) - abs(E[idx[-2]])) < mpf(10) ** (-dps // 3) or abs(mp.im(E[idx[-1]])) > mpf(10) ** (-dps // 3):
        return None
    rho = mp.re(E[idx[-1]])
    if abs(rho) <= 1 + mpf(10) ** -10: return None
    def vec(i):
        v = [ER[k, i] for k in range(m)]; f = next(x for x in v if abs(x) > mpf(10) ** (-dps // 2) * max(abs(y) for y in v))
        return [mp.re(x / f) for x in v]
    try: vp, vm = vec(idx[-1]), vec(idx[0])
    except Exception: return None
    w = [vp[k] + vm[k] for k in range(m)]; UiT = S.T(S.inv_unitri(U)); x = [sum(UiT[i][j] * w[j] for j in range(m)) for i in range(m)]
    wx = sum(w[i] * x[i] for i in range(m))
    if abs(wx) < mpf(10) ** (-dps // 2): return None
    if wx < 0: vm = [-t for t in vm]
    return rho, vp, vm

def genericity(U):
    """exact: V = rational kernel of lambda_+- (= ker h(c), h = chi_c / lcm(f, f*)); 'generic' if V has no
    norm-2 vector that could be a real root (mod-2 test), 'NONGENERIC?' otherwise, 'unknown' if A|V indefinite."""
    import sympy, itertools
    from certify_firstfound import mod2_orbit
    X = sympy.Symbol('x'); m = len(U); Um = sympy.Matrix(U); c = -Um.inv() * Um.T; A = Um + Um.T
    chp = sympy.Poly(c.charpoly(X).as_expr(), X)
    ed = eigen(U, 50); rho = ed[0]; mp.dps = 50
    f = None
    for fa, _ in sympy.factor_list(chp.as_expr())[1]:
        P = sympy.Poly(fa, X)
        if abs(sum(mpf(int(co)) * rho ** k for k, co in enumerate(reversed(P.all_coeffs())))) < mpf(10) ** -20: f = P
    fs = sympy.Poly(sympy.expand(X ** f.degree() * f.as_expr().subs(X, 1 / X)), X)
    L = sympy.lcm(f, fs); h = sympy.quo(chp, L)
    hc = sympy.zeros(m)
    for co in h.all_coeffs(): hc = hc * c + co * sympy.eye(m)
    V = hc.nullspace()
    if not V: return 'generic (V=0)'
    Vm = sympy.Matrix.hstack(*V).T.rref()[0]; k = Vm.shape[0]
    G = Vm * A * Vm.T
    orb = mod2_orbit([[int(A[i, j]) for j in range(m)] for i in range(m)])
    if all(G[:i, :i].det() > 0 for i in range(1, k + 1)):
        Gi = G.inv(); box = [int(sympy.floor(sympy.sqrt(2 * Gi[i, i]))) for i in range(k)]
        for tt_ in itertools.product(*[range(-b, b + 1) for b in box]):
            vec = sympy.Matrix([tt_]) * Vm
            if all(x.is_integer for x in vec) and (sympy.Matrix([tt_]) * G * sympy.Matrix([tt_]).T)[0] == 2:
                if tuple(int(x) % 2 for x in vec) in orb: return 'NONGENERIC? norm-2 vector %s in V' % list(vec)
        return 'generic (dim V=%d, no root in V)' % k
    if all(G[i, i] <= 0 for i in range(k)) and (k == 1 or G.det() >= 0): return 'generic (A|V <= 0)'
    return 'unknown (A|V indefinite, dim %d)' % k

def rand_B(m, w):
    B = [[0] * m for _ in range(m)]
    for i in range(m):
        for j in range(i + 1, m): x = rng.randint(-w, w); B[i][j] = x; B[j][i] = -x
    return B
TRI = [(2, 2, 2), (3, 3, 3), (2, 3, 3), (3, 3, 4), (2, 2, 2), (3, 4, 4), (4, 4, 4)]
def is_no(B):
    if M.vortex_filter(B) is not None: return 'NO(vortex)'
    if M.subquiver_filter(B) is not None: return 'NO(subquiver)'
    a = M.decide(B, verify=False).answer
    return 'NO(hard)' if a == 'NO' else a
cores = []
def hard_core():
    while True:
        m = rng.choice([4, 5]); B = rand_B(m, 3)
        if M.is_connected(B) and is_no(B) == 'NO(hard)': return B
def gen():
    if fam == 'rand':
        return rand_B(n, W)
    if fam == 'mcyc':
        B = rand_B(n, W); v = rng.sample(range(n), 3); a, b, c = rng.choice(TRI)
        for (i, j, x) in ((v[0], v[1], a), (v[1], v[2], b), (v[2], v[0], c)): B[i][j] = x; B[j][i] = -x
        return B
    if fam == 'kerB':
        B = rand_B(n, W); v = rng.sample(range(n), 3)
        for (i, j) in ((v[0], v[1]), (v[1], v[2]), (v[2], v[0])): B[i][j] = 2; B[j][i] = -2
        for l in range(n):
            if l in v: continue
            x, y = rng.randint(-W - 1, W + 1), rng.randint(-W - 1, W + 1)
            for (i, val) in ((v[0], x), (v[1], y), (v[2], -x - y)): B[l][i] = val; B[i][l] = -val
        return B
    if fam == 'fnwalk':
        B = M.from_upper((1, 2, -2, 0, -2, 2)) if (n == 4 and rng.random() < 0.5) else (hard_core() if n <= 5 else None)
        if B is None: B = rand_B(n, W)
        for _ in range(rng.randint(1, 8)): B = M.mutate(B, rng.randrange(len(B)))
        return B
    if fam == 'plant':
        core = hard_core(); k = len(core); B = rand_B(n, W); v = rng.sample(range(n), k)
        for a in range(k):
            for b in range(k): B[v[a]][v[b]] = core[a][b]
        return B
def sstars(U, ed):
    rho, lp, lm = ed; out = []
    for i in range(len(U) - 1):
        a = abs(U[i][i + 1])
        if a < 3: continue
        sg = 1 if U[i][i + 1] > 0 else -1
        for mu in ((a + sqrt(a * a - 4)) / 2, (a - sqrt(a * a - 4)) / 2):
            num = -(lm[i] - sg * mu * lm[i + 1]); den = lp[i] - sg * mu * lp[i + 1]
            if den != 0 and num / den > 0 and mpf('0.05') < sqrt(num / den) < 20: out.append(sqrt(num / den))
    return out
tally = {}; maxst = 0; t0 = time.time(); seen = 0
def bump(k): tally[k] = tally.get(k, 0) + 1
for t in range(count):
    B = gen()
    if B is None or not M.is_connected(B): continue
    try: order, why = selected_order(B)
    except Exception as e: order, why = None, 'exc'
    if order is None: bump('select:' + why.split()[0]); continue
    verdict = is_no(B) if fam not in ('mcyc', 'plant', 'kerB') else 'NO(planted)'
    bump(verdict)
    if not verdict.startswith('NO'): continue
    U = S.companion(B, list(order)); m = len(U)
    ed60 = eigen(U, 60); ed120 = eigen(U, 120)
    if ed60 is None or ed120 is None: bump('noeig'); continue
    seen += 1
    svals = [('alg', None), ('1.12', Fraction(28, 25)), ('0.77', Fraction(77, 100))]
    mp.dps = 60
    for x in sstars(U, ed60):
        for k in (2, 4): svals.append(('near-s*', Fraction(int(x * 10 ** k + mpf(1) / 2), 10 ** k)))
    for name, q in svals:
        res = []
        for dps, ed in ((60, ed60), (120, ed120)):
            mp.dps = dps
            s = ff.default_s(m) if q is None else mpf(q.numerator) / q.denominator
            psi = [s * ed[1][k] + ed[2][k] / s for k in range(m)]
            r = ff.ff_run(U, None, dps, CAP, psi=psi); res.append((r[0], r[1]))
        bump(('run', res[0][0], 'same' if res[0] == res[1] else 'DIFF'))
        maxst = max(maxst, res[0][1])
        if res[0] != res[1] or res[0][0] == 'timeout':
            ed240 = eigen(U, 240); mp.dps = 240
            s = ff.default_s(m) if q is None else mpf(q.numerator) / q.denominator
            psi = [s * ed240[1][k] + ed240[2][k] / s for k in range(m)] if ed240 else None
            r3 = ff.ff_run(U, None, 240, CAP, psi=psi)[:2] if psi else 'noeig'
            try: gen_ = genericity(U)
            except Exception as e: gen_ = 'genericity-check failed ' + type(e).__name__
            print('SUSPECT', fam, verdict, B, 'order', list(order), name, str(q), res, r3, '|', gen_, flush=True)
print(fam, n, 'W', W, 'seed', seed, 'NO inputs run', seen, 'tally', tally, 'max steps', maxst, '%.0fs' % (time.time() - t0), flush=True)
