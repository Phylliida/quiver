import sys, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
src = open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/kerB_test.py').read().split('\nrng =')[0]
exec(src)
from mpmath import mp, mpf
mp.dps = 400
sys.path.insert(0,'/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
import core
def chi(U, x, y): return sum(x[i]*U[i][j]*y[j] for i in range(len(U)) for j in range(len(U)))
def prec_clo(Vs, U):
    n = len(Vs); clo = [[i != j and chi(U, Vs[i], Vs[j]) != 0 for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(n):
            if clo[i][k]:
                for j in range(n):
                    if clo[k][j]: clo[i][j] = True
    return clo
def nc_splits(Vs, U):
    n = len(Vs); A = [[U[i][j]+U[j][i] for j in range(n)] for i in range(n)]
    bil = lambda x, y: sum(x[i]*A[i][j]*y[j] for i in range(n) for j in range(n))
    clo = prec_clo(Vs, U); out = []
    for mask in range(1 << n):
        P = [i for i in range(n) if mask >> i & 1]; N = [i for i in range(n) if not mask >> i & 1]
        if any(bil(Vs[a], Vs[b]) > 0 for S in (P, N) for a, b in itertools.combinations(S, 2)): continue
        if any(clo[b][a] for a in P for b in N): continue
        out.append(P)
    return out
EX = {
 'D':  [[1,2,2,-2,-3],[0,1,2,0,-3],[0,0,1,2,0],[0,0,0,1,-3],[0,0,0,0,1]],
 "D'": [[1,-2,2,4,-2],[0,1,-2,0,5],[0,0,1,-4,-3],[0,0,0,1,4],[0,0,0,0,1]],
 "D''":[[1,2,2,0,-3,3],[0,1,2,-2,-2,3],[0,0,1,-2,1,0],[0,0,0,1,2,-3],[0,0,0,0,1,1],[0,0,0,0,0,1]],
 'U8': [[1,-2,-1,-1,-1,-1,-1,1],[0,1,1,1,1,1,1,-3],[0,0,1,0,0,0,0,-1],[0,0,0,1,0,0,0,-1],[0,0,0,0,1,0,0,-1],[0,0,0,0,0,1,0,-1],[0,0,0,0,0,0,1,3],[0,0,0,0,0,0,0,1]],
 'U10': [[1,-2,-1,0,-1,0,-1,0,-4,2],[0,1,1,0,1,0,1,0,7,-5],[0,0,1,-1,0,0,0,0,1,-1],[0,0,0,1,0,0,0,0,1,-1],[0,0,0,0,1,-1,0,0,1,-1],[0,0,0,0,0,1,0,0,1,-1],[0,0,0,0,0,0,1,-1,1,-1],[0,0,0,0,0,0,0,1,1,-1],[0,0,0,0,0,0,0,0,1,3],[0,0,0,0,0,0,0,0,0,1]],
 'E':  [[1,-1,-2,0,-2,2],[0,1,-2,-1,0,1],[0,0,1,0,0,0],[0,0,0,1,-2,2],[0,0,0,0,1,-2],[0,0,0,0,0,1]],
}
STEPS = int(sys.argv[1]) if len(sys.argv) > 1 else 300
for name, U in [(k,v) for k,v in EX.items() if k in sys.argv[2:] or len(sys.argv)<3]:
    n = len(U); s = mpf(2)**(mpf(1)/(2*(n+1))); bv, err = core.beacon_rel(U, s)
    if err: print(name, 'beacon err', err); continue
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-x for x in v] if sum(v[k]*bv[k] for k in range(n)) < 0 else v for v in C]
    ncsteps = []; first = None
    for st in range(STEPS):
        sp = nc_splits(C, U)
        if sp:
            ncsteps.append(st)
            if first is None or st < 3 or len(ncsteps) <= 3:
                G = mat(C, U)
                print(name, 'step', st, 'NC splits P=', sp[:4], 'maxentry', max(abs(x) for r in C for x in r))
                print('   C =', C); print('   G =', G)
        nxt = first_found(C, bv, U)
        if nxt is None: print(name, 'stopped at', st); break
        C = nxt
    print(name, 'noncrossing at %d of %d steps; steps:' % (len(ncsteps), STEPS), ncsteps[:30])
