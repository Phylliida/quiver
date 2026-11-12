"""Quick float test of the 'Perron rule':
  lambda_+ passes at class O  <=>  z^O := ker(X_O + rho X_O^T) is one-signed  (coordinates of y^- in the frame w^O)
  lambda_- passes at class O  <=>  z^O := ker(X_O + rho^-1 X_O^T) is one-signed (coordinates of y^+)
and the direct construction  O^+ = O_0 with every edge between opposite-sign vertices of z^{O_0} reversed.
Usage: python perron_test.py [set] [nproc]"""
import sys, json, itertools, signal
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/classes/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
import mpmath as mp
from transport import find_lambda, flip_class, orient, lin_ext
mp.mp.dps = 60

def vcomp(B, O):
    n = len(B)
    return [[1 if x == y else (-B[x][y] if (x, y) in O else 0) for y in range(n)] for x in range(n)]

def rho_of(B, O):
    X = vcomp(B, O); n = len(B)
    U = mp.matrix(X); c = -mp.inverse(U) * U.T
    ev = mp.eig(c, left=False, right=False)
    r = max(ev, key=lambda v: abs(v))
    if abs(mp.im(r)) > mp.mpf(10) ** -30 or mp.re(r) <= 1 + mp.mpf(10) ** -20: return None
    # strict dominance / simplicity (float check)
    others = sorted([abs(v) for v in ev], reverse=True)
    if others[1] > abs(r) - mp.mpf(10) ** -20: return None
    return mp.re(r)

def nullvec(A):
    n = A.rows
    # smallest singular vector
    U, S, V = mp.svd_r(A)
    v = V[n - 1, :]
    return [v[0, j] for j in range(n)] if V.rows == n else None

def zvec(B, O, t):
    X = mp.matrix(vcomp(B, O)); A = X + t * X.T
    U, S, V = mp.svd_r(A)
    n = len(B)
    return [V[n - 1, j] for j in range(n)]

TOL = mp.mpf(10) ** -35

def sgnv(v):
    return [0 if abs(x) < TOL else (1 if x > 0 else -1) for x in v]

def st_ok_vertex(B, O, eps):
    if 0 in eps: return False
    for g in (1, -1):
        ok = True
        for x, y in O:
            ex, ey = g * eps[x], g * eps[y]
            if (ex, ey) == (-1, 1) or (ex == ey and B[x][y] < 0): ok = False; break
        if ok: return True
    return False

def lam_signs(B, O, z):
    n = len(B)
    a = [z[y] - sum(B[x][y] * z[x] for x in range(n) if (x, y) in O) for y in range(n)]
    return sgnv(a)

def potential(B, O0, O):
    n = len(B); k = {0: 0}; st = [0]
    while st:
        x = st.pop()
        for y in range(n):
            if not B[x][y]: continue
            if (x, y) in O0: d = 0 if (x, y) in O else 1; ky = k[x] - d
            else: d = 0 if (y, x) in O else 1; ky = k[x] + d
            if y in k:
                if k[y] != ky: return None
            else: k[y] = ky; st.append(y)
    if len(k) < n: return None
    return tuple(k[x] for x in range(n))

def perron_rule(B, O0, z0):
    s = sgnv(z0)
    if 0 in s: return None
    return frozenset(((x, y) if s[x] == s[y] else (y, x)) for (x, y) in O0)

def analyse(B, max_classes=5000):
    n = len(B); lam0 = find_lambda(B)
    if lam0 is None: return dict(empty=True)
    O0 = orient(B, lam0)
    rho = rho_of(B, O0)
    if rho is None: return dict(type='nonwild')
    cls = flip_class(B, lam0, max_classes=max_classes + 1)
    out = dict(n=n, classes=len(cls))
    for tag, t in (('+', rho), ('-', 1 / rho)):
        passing = []; onesigned = []; zeros = 0
        for c in cls:
            O = c['O']; z = zvec(B, O, t); s = sgnv(z)
            if 0 in s: zeros += 1
            if 0 not in s and len(set(s)) == 1: onesigned.append(O)
            if st_ok_vertex(B, O, lam_signs(B, O, z)): passing.append(O)
        z0 = zvec(B, O0, t); Opr = perron_rule(B, O0, z0)
        out[tag] = dict(npass=len(passing), nonesigned=len(onesigned), zeros=zeros,
                        equal=set(passing) == set(onesigned),
                        rule_in_class=(Opr is not None and potential(B, O0, Opr) is not None),
                        rule_passes=(Opr in set(passing)))
    return out

def work(args):
    name, B = args
    def h(*a): raise TimeoutError()
    signal.signal(signal.SIGALRM, h); signal.alarm(600)
    try: r = analyse(B)
    except TimeoutError: r = dict(timeout=True)
    except Exception as e: r = dict(error=repr(e)[:300])
    signal.alarm(0); r['name'] = name; r['u'] = M.upper(B); return r

if __name__ == '__main__':
    from multiprocessing import Pool
    from signpass import jobs_all
    jobs = jobs_all()
    nproc = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    agg = {}
    with Pool(nproc) as pool:
        for r in pool.imap_unordered(work, jobs, chunksize=1):
            print(json.dumps(r, default=str), flush=True)
            if '+' not in r: continue
            a = agg.setdefault(r['name'], dict(cases=0))
            a['cases'] += 1
            for tag in '+-':
                for key in ('equal', 'rule_in_class', 'rule_passes'):
                    a[tag + key] = a.get(tag + key, 0) + bool(r[tag][key])
                a[tag + 'uniq'] = a.get(tag + 'uniq', 0) + (r[tag]['npass'] == 1)
    for k, a in sorted(agg.items()): print('AGG', k, a, flush=True)
