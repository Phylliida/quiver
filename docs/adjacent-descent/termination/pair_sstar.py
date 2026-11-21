"""Search for the pair mechanism: U with a wiggle-adjacent start pair (i,j), |U_ij| >= 3, and s*>0 with
psi_{s*} vanishing on an isotropic vector of span(e_i,e_j)."""
import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import tt
from mpmath import mp, mpf, sqrt
mp.dps = 50
rank, count, seed, wmax = map(int, sys.argv[1:5]); rng = random.Random(seed)
found = 0; tally = {}
for t in range(count):
    U = [[1 if i == j else 0 for j in range(rank)] for i in range(rank)]
    for i in range(rank):
        for j in range(i + 1, rank): U[i][j] = rng.randint(-wmax, wmax)
    ed = tt.eigdata(U)
    if ed is None: continue
    rho, lp, lm = ed
    sig = tt.signature(U)
    lor = (rho > 0 and sig == (rank - 1, 1, 0)) or (rho < 0 and sig == (1, rank - 1, 0))
    R = tt.prec_matrix(U)
    hits = []
    for i in range(rank):
        for j in range(i + 1, rank):
            u = U[i][j]
            if abs(u) < 3 or any(R[i][r] and R[r][j] for r in range(i + 1, j)): continue
            for sg in (1, -1):
                tr = (-u + sg * sqrt(u * u - 4)) / 2
                den = lp[i] + tr * lp[j]
                s2 = -(lm[i] + tr * lm[j]) / den
                if s2 > 0: hits.append((i, j, u, sg, s2))
    key = ('lor' if lor else 'bad', 'rho+' if rho > 0 else 'rho-', bool(hits))
    tally[key] = tally.get(key, 0) + 1
    if hits and found < 6:
        found += 1; print('HIT', U, 'sig', sig, 'rho', mp.nstr(rho, 12), [(h[0], h[1], h[2], h[3], mp.nstr(sqrt(h[4]), 15)) for h in hits], flush=True)
print(tally)
