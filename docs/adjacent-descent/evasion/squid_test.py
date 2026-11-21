"""Squid forms for weight types (p_1..p_t): Kronecker pair (0,1) with G01 = -2, and t arms; arm i is a
chain of p_i - 1 vertices whose first vertex has G(0,a) = -1, G(1,a) = +1, chain entries G = -1.
Checks PSD corank, period of c_G, norm-2 vectors in P (mod-2 test) and runs iso_block-style trials."""
import sys, itertools, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
import sympy, core, proot
from iso_block import radical, psi_delta
from mpmath import mp, mpf, sqrt
w = eval(sys.argv[1]); ntr = int(sys.argv[2]) if len(sys.argv) > 2 else 6
k = 2 + sum(p - 1 for p in w)
G = [[int(i == j) for j in range(k)] for i in range(k)]
G[0][1] = -2; pos = 2
for p in w:
    first = pos
    G[0][first] = -1; G[1][first] = 1
    for t in range(p - 2): G[pos + t][pos + t + 1] = -1
    pos += p - 1
Gm = sympy.Matrix(G); A = Gm + Gm.T; c = -Gm.inv() * Gm.T
ev = [complex(e) for e in A.eigenvals(multiple=True)]
corank = sum(1 for e in ev if abs(e) < 1e-9); neg = sum(1 for e in ev if e.real < -1e-9)
per = None; M_ = sympy.eye(k)
for q in range(1, 13):
    M_ = M_ * c
    if M_ == sympy.eye(k): per = q; break
print('weights', w, 'k', k, 'neg eigenvalues', neg, 'corank', corank, 'period', per)
import latt
Pcols = (sympy.eye(k) - c).columnspace()
Pperp = sympy.Matrix.hstack(*Pcols).T.nullspace()
Nint = [[int(t * sympy.lcm([x.q for x in y])) for t in y] for y in Pperp]
PL = latt.int_kernel(Nint, k)
QP = [[sum(PL[a][i] * int(A[i, j]) * PL[b][j] for i in range(k) for j in range(k)) for b in range(len(PL))] for a in range(len(PL))]
ok_pd = all(sympy.Matrix(QP)[:i, :i].det() > 0 for i in range(1, len(PL) + 1))
vs = latt.fincke_pohst(QP, 2) if ok_pd else None
orb = proot.mod2_orbit([[int(A[i, j]) for j in range(k)] for i in range(k)])
if vs is not None:
    vecs = [[sum(x[t] * PL[t][i] for t in range(len(PL))) for i in range(k)] for x in vs]
    maybe = [v for v in vecs if tuple(t % 2 for t in v) in orb]
    print('norm<=2 vectors in P:', len(vecs), 'passing mod-2 root test:', len(maybe))
else: print('A|P not positive definite')
rng = random.Random(1); tally = {}
for tr in range(ntr):
    co = [(rng.choice([-1, 1]) * rng.randint(1, 9), rng.choice([2, 3, 5, 7]), rng.randint(1, 9)) for _ in range(2)]
    res = []
    for D in (60, 120):
        mp.dps = D + 40
        coeffs = [mpf(co[0][0]) / co[0][2], co[1][0] * sqrt(mpf(co[1][1])) / co[1][2]]
        psi = psi_delta(G, coeffs, D)
        if min(abs(x) for x in psi) < 10 ** (D // 2): res = None; break
        res.append((D, core.run(G, psi, D, cap=3000)))
    if res is None: tally['zero-psi'] = tally.get('zero-psi', 0) + 1; continue
    st = [(i['status'], i['steps']) for _, i in res]
    v = 'halt' if st[0] == st[1] and st[0][0] != 'cap' else 'DIFF/CAP'
    key = v + ('/tri' if any(i['triple'] for _, i in res) else '/notri') + ('/zero' if any(i['zero'] is not None and i['zero'] < 100 for _, i in res) else '')
    tally[key] = tally.get(key, 0) + 1
    print('  ', core.summarize(res, v))
print('TALLY', tally)
