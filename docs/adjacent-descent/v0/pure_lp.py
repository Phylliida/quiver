"""Pure-cycling itinerary of a sig(1,2) rank-3 frame in pattern P2: alternately
P2: v = g0 - x g1, new (g1, v, g2);  P3: v = g2 - Z g1, new (g0, v, g1).
Feasibility of {psi : psi(e_i) > 0, psi(v_n) > 0, n <= N} by exact LP (fractions, 3 variables)."""
import sys, itertools
from fractions import Fraction as F
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/v0')
import ff

def itinerary(U, N):
    C = [[1,0,0],[0,1,0],[0,0,1]]; vs = []
    for n in range(N):
        G = ff.gram(C, U)
        x, y, z = G[0][1], G[0][2], G[1][2]
        if x > 0 and y < 0 and z < 0:     # P2
            v = [C[0][k] - x*C[1][k] for k in range(3)]; C = [C[1], v, C[2]]
        elif x < 0 and y < 0 and z > 0:   # P3
            v = [C[2][k] - z*C[1][k] for k in range(3)]; C = [C[0], v, C[1]]
        else:
            raise ValueError('pattern', (x, y, z))
        vs.append(v)
    return vs

def feasible(vecs):
    """Is there psi with psi(v) > 0 for all v (3-dim)? Check via vertex enumeration of the closed cone with
    psi(v) >= 0 and normalization: try psi as cross products of pairs (extreme rays) and test strictness."""
    cand = []
    for a, b in itertools.combinations(vecs, 2):
        c = [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]]
        for s in (1, -1):
            p = [s*t for t in c]
            if all(sum(p[k]*v[k] for k in range(3)) >= 0 for v in vecs): cand.append(p)
    if not cand: return None
    # interior point = sum of extreme rays; strict if positive on all
    p = [sum(c[k] for c in cand) for k in range(3)]
    return p, all(sum(p[k]*v[k] for k in range(3)) > 0 for v in vecs), len(cand)

if __name__ == '__main__':
    x, y, z = map(int, sys.argv[1:4])
    U = [[1, x, y], [0, 1, z], [0, 0, 1]]
    vs = itinerary(U, int(sys.argv[4]))
    E = [[1,0,0],[0,1,0],[0,0,1]]
    for N in range(1, len(vs)+1):
        r = feasible(E + vs[:N])
        print(N, 'v_N =', vs[N-1] if N < 8 else '...', 'feasible' if r else 'INFEASIBLE', r[1:] if r else '')
        if not r: break
