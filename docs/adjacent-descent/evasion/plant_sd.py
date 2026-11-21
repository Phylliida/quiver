"""Plant a semidefinite block G (k x k, upper entries list) at the front of U (n x n):
   U = [[G, X], [0, Y]], X[:, j] = G^T (a_j d1 + b_j d2 + ...) with d_i an integral basis of rad(A_G),
   so P = Im(1 - c_G) lies in V.  Y random upper unitriangular, entries in [-W, W].
Runs the user's first-found descent on the FULL U at the algebraic s (ladder 60/120/240, cap CAP) and
reports: verdict, detector firings, whether any non-block position ever moved, exact dim V and
dim(V cap span(e_0..e_{k-1})).
usage: plant_sd.py "vals" n count seed W [CAP]"""
import sys, random, itertools, time
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
import core, sympy
from iso_block import block_from, radical
vals = eval(sys.argv[1]); n = int(sys.argv[2]); count = int(sys.argv[3]); seed = int(sys.argv[4]); W = int(sys.argv[5])
CAP = int(sys.argv[6]) if len(sys.argv) > 6 else 4000
k = int((1 + (1 + 8 * len(vals)) ** 0.5) / 2)
G = block_from(vals, k); R = radical(G); Gm = sympy.Matrix(G)
rng = random.Random(seed)

def build():
    U = [[int(i == j) for j in range(n)] for i in range(n)]
    for i in range(k):
        for j in range(k): U[i][j] = G[i][j]
    for j in range(k, n):
        co = [rng.randint(-W, W) for _ in R]
        d = sympy.Matrix([sum(co[t] * R[t][i] for t in range(len(R))) for i in range(k)])
        x = Gm.T * d
        for i in range(k): U[i][j] = int(x[i])
    for i in range(k, n):
        for j in range(i + 1, n): U[i][j] = rng.randint(-W, W)
    return U

def vcapM(U):
    vd = core.vdata(U)
    if vd.get('V') is None: return vd, 0
    Vm = sympy.Matrix(vd['V'])
    # dim of V cap span(e_0..e_{k-1}) = dim V - rank of V projected to outside coords
    outside = Vm[:, k:]
    return vd, Vm.shape[0] - outside.rank()

tally = {}; t0 = time.time()
for t in range(count):
    U = build()
    out, verdict = core.ladder(U, 'alg', cap=CAP, tail=6, kblock=k)
    if not out:
        tally[verdict[:12]] = tally.get(verdict[:12], 0) + 1; continue
    trip = any(i['triple'] for _, i in out)
    lo = [i['last_out'] for _, i in out]
    key = verdict + ('/tri' if trip else '/notri') + ('/blockonly' if all(x is None for x in lo) else ('/transient' if max(x for x in lo if x is not None) < 100 else '/outmoved'))
    tally[key] = tally.get(key, 0) + 1
    if verdict == 'halt' and not trip: continue
    try:
        vd, dm = vcapM(U); info = 'dimV=%s VcapM=%d kerB=%s chi=%s' % (vd.get('dimV'), dm, vd.get('dimkerB'), vd.get('chi_c'))
    except Exception as e:
        info = 'vdata-exc ' + str(e)[:60]
    if verdict == 'halt' and not trip: continue
    print(key, U, core.summarize(out, verdict), 'last_out', lo, 'n_out', [i['n_out'] for _, i in out], info, flush=True)
print('SUMMARY', vals, n, W, tally, '%.0fs' % (time.time() - t0), flush=True)
