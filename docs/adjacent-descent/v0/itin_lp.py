"""Prescribed itinerary of a sig(1,2) rank-3 frame starting in P2 with first-found:
phase j (alternately P2 sigma^-1-type at (0,1), P3 sigma-type at (1,2)) = k_j crossing steps + 1 transition.
All conditions are linear in psi; exact feasibility in 3 variables; report decay exponents of produced vectors.
usage: python3 itin_lp.py x y z k1,k2,...   (start frame e0,e1,e2 must be in pattern P2)"""
import sys, itertools, math
from fractions import Fraction as F
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/v0')
import ff

def build(U, ks):
    C = [[1,0,0],[0,1,0],[0,0,1]]
    cons = [[1,0,0],[0,1,0],[0,0,1]]   # psi(e_i) > 0
    made = []
    lin = lambda a, u, b, w: [a*u[k] + b*w[k] for k in range(3)]
    for k in ks:
        for step in range(k + 1):
            G = ff.gram(C, U); x, y, z = G[0][1], G[0][2], G[1][2]
            if x > 0 and y < 0 and z < 0:          # P2: sigma inadmissible, sigma^-1 at (0,1)
                g0, g1, g2 = C
                cons.append(lin(x, g0, -2, g1))      # x h0 - 2 h1 > 0
                if step < k:                          # crossing: v = x g1 - g0, 0 < h(v) < h0
                    v = lin(x, g1, -1, g0); cons += [v, lin(2, g0, -x, g1)]
                else:
                    v = lin(1, g0, -x, g1); cons.append(v)
                C = [g1, v, g2]
            elif x < 0 and y < 0 and z > 0:        # P3: sigma at (1,2)
                g0, g1, g2 = C
                if step < k:
                    v = lin(z, g1, -1, g2); cons += [v, lin(2, g2, -z, g1)]
                else:
                    v = lin(1, g2, -z, g1); cons.append(v)
                C = [g0, v, g1]
            else:
                raise ValueError(('pattern', x, y, z))
            made.append(v)
    return cons, made, C

def cone(cons):
    """exact clipping of the cone {psi >= 0 on cons} (3-dim), rays kept in cyclic order."""
    from math import gcd
    def red(r):
        g = gcd(gcd(abs(r[0]), abs(r[1])), abs(r[2])) or 1
        return [t // g for t in r]
    rays = [[1,0,0],[0,1,0],[0,0,1]]
    dot = lambda r, v: r[0]*v[0] + r[1]*v[1] + r[2]*v[2]
    for v in cons:
        vals = [dot(r, v) for r in rays]
        if all(t >= 0 for t in vals): continue
        out = []; m = len(rays)
        for i in range(m):
            r1, r2, a, b = rays[i], rays[(i+1) % m], vals[i], vals[(i+1) % m]
            if a >= 0: out.append(r1)
            if (a > 0 > b) or (a < 0 < b):
                out.append(red([abs(b)*r1[k] + abs(a)*r2[k] for k in range(3)]))
        rays = out
        if len(rays) < 2: return None
    # centroid with rays normalised to comparable size (sum of rays scaled by 1/max entry, rationally)
    from fractions import Fraction as Fr
    p = [sum(Fr(r[k], max(abs(t) for t in r)) for r in rays) for k in range(3)]
    den = 1
    for t in p: den = den * t.denominator // gcd(den, t.denominator)
    p = [int(t * den) for t in p]
    return p, all(dot(p, v) > 0 for v in cons)

if __name__ == '__main__':
    x, y, z = map(int, sys.argv[1:4]); ks = [int(t) for t in sys.argv[4].split(',')]
    U = [[1,x,y],[0,1,z],[0,0,1]]
    cons, made, C = build(U, ks)
    r = cone(cons)
    if r is None: print('INFEASIBLE'); sys.exit()
    p, strict = r
    print('feasible, strict =', strict, ' #vectors', len(made))
    s = max(abs(t) for t in p)
    lg = lambda q: math.log(q.numerator) - math.log(q.denominator)
    out = []
    for n, v in enumerate(made):
        h = F(sum(p[k]*v[k] for k in range(3)), s); L = math.log(max(abs(t) for t in v))
        out.append('%d:%.2f' % (n, -lg(h)/L if L > 0 else 0))
    print(' '.join(out))
