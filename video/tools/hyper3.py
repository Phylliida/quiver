"""Hyperbolic-plane data for the rank-3 example: Q0 = (2,2,2) acyclic (ideal triangle group).
Outputs video/data/hyper3.json with walls (ideal endpoints), chambers (ideal vertices, acyclic flag, on-axis flag),
axis endpoints, descent walls for B = (58,-574,10)."""
import sys, json, math, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic_float as M
from mpmath import mp, mpf, matrix as mpm, eig, sqrt
mp.dps = 50

U0 = [[1,-2,-2],[0,1,-2],[0,0,1]]
S0 = [[U0[i][j]+U0[j][i] for j in range(3)] for i in range(3)]
def chi(x, y): return sum(x[i]*U0[i][j]*y[j] for i in range(3) for j in range(3))
def sf(x, y): return sum(x[i]*S0[i][j]*y[j] for i in range(3) for j in range(3))
def refl(v, x): a = sf(v, x); return [x[k]-a*v[k] for k in range(3)]

# orthonormal frame: f0 timelike
f0 = [1/math.sqrt(6)]*3; f1 = [1/math.sqrt(8), -1/math.sqrt(8), 0]; f2 = [1/math.sqrt(24), 1/math.sqrt(24), -2/math.sqrt(24)]
def klein_of_functional_vector(x):
    T = -sf(x, f0); X = sf(x, f1); Y = sf(x, f2)
    return (X/T, Y/T)
def wall_line(beta):
    # S0(x,beta)=0 with x = X f1 + Y f2 + T f0 -> a X + b Y + c T = 0
    return (sf(f1, beta), sf(f2, beta), sf(f0, beta))
def ideal_endpoints(beta):
    a, b, c = wall_line(beta)   # a X + b Y + c = 0 in Klein coords
    # closest point to origin on the line: -c (a,b)/(a^2+b^2)
    r2 = a*a+b*b; px, py = -c*a/r2, -c*b/r2; d2 = px*px+py*py
    if d2 >= 1: return None
    t = math.sqrt((1-d2)/r2)
    return [(px - b*t, py + a*t), (px + b*t, py - a*t)]

def tri_ok(P):
    G = [[chi(P[i], P[j]) for j in range(3)] for i in range(3)]
    o = M.tri_order(G)
    if o is None: return False
    return all(G[o[a]][o[b]] <= 0 for a in range(3) for b in range(a+1, 3))

# Coxeter data
U0i = M.inv_unitri(U0); Phi = [[-x for x in r] for r in M.mat_mul(U0i, M.transpose(U0))]
E, ER = eig(mpm(Phi))
vals = [complex(E[i]) for i in range(3)]
i_rho = max(range(3), key=lambda i: abs(vals[i])); i_inv = min(range(3), key=lambda i: abs(vals[i]))
rho = vals[i_rho].real
yp = [float(ER[k, i_rho].real) for k in range(3)]; ym = [float(ER[k, i_inv].real) for k in range(3)]
if sum(yp) < 0: yp = [-x for x in yp]
if sum(ym) < 0: ym = [-x for x in ym]
print('rho', rho, 'y+', yp, 'y-', ym, 'S(y+,y+)', sf(yp, yp))

# BFS chambers from the fundamental simple system
start = (tuple((1,0,0)), tuple((0,1,0)), tuple((0,0,1)))
seen = {frozenset(start): start}; frontier = [start]; depth = {frozenset(start): 0}
MAXD = 9
while frontier:
    nf = []
    for P in frontier:
        d = depth[frozenset(P)]
        if d >= MAXD: continue
        for i in range(3):
            Q = tuple(tuple(-x for x in P[i]) if j == i else tuple(refl(P[i], P[j])) for j in range(3))
            k = frozenset(Q)
            if k not in seen:
                seen[k] = Q; depth[k] = d+1; nf.append(Q)
    frontier = nf
print('chambers', len(seen))

def ideal_vertex(a, b):
    # x with S0(x,a)=S0(x,b)=0: x = S0^{-1}(a x b) up to scale; isotropic here
    Sa = [sum(S0[i][j]*a[j] for j in range(3)) for i in range(3)]
    Sb = [sum(S0[i][j]*b[j] for j in range(3)) for i in range(3)]
    cr = [Sa[1]*Sb[2]-Sa[2]*Sb[1], Sa[2]*Sb[0]-Sa[0]*Sb[2], Sa[0]*Sb[1]-Sa[1]*Sb[0]]
    # cr is a vector orthogonal (Euclidean) to Sa, Sb: i.e. a^T S0 cr = 0. good.
    T = -sf(cr, f0); X = sf(cr, f1); Y = sf(cr, f2)
    return (X/T, Y/T)

# axis: functional phi_u = u q - p, p = -chi(y-, .), q = -chi(y+, .)
S0inv = [[float(x) for x in r] for r in (mpm(S0)**-1).tolist()]
def axis_point(u):
    phi = [-u*chi(yp, e) + chi(ym, e) for e in ([1,0,0],[0,1,0],[0,0,1])]
    x = [sum(S0inv[i][j]*phi[j] for j in range(3)) for i in range(3)]
    return x
def chamber_contains(P, x): return all(sf(x, p) > 0 for p in P)

us = [math.exp(t) for t in [k*0.01 for k in range(-1200, 1201)]]
axis_pts = [axis_point(u) for u in us]
chambers = []
for k, P in seen.items():
    verts = [ideal_vertex(P[0], P[1]), ideal_vertex(P[1], P[2]), ideal_vertex(P[0], P[2])]
    on_axis = any(chamber_contains(P, x) for x in axis_pts)
    chambers.append(dict(simple=[list(p) for p in P], verts=verts, acyclic=tri_ok(P), on_axis=on_axis, depth=depth[k]))
print('acyclic chambers', sum(c['acyclic'] for c in chambers), 'on axis', sum(c['on_axis'] for c in chambers),
      'on-axis & not acyclic', sum(c['on_axis'] and not c['acyclic'] for c in chambers))
walls = {}
for c in chambers:
    for p in c['simple']:
        key = tuple(p) if p > [-x for x in p] else tuple(-x for x in p)
        if key not in walls:
            ep = ideal_endpoints(list(key))
            if ep: walls[key] = ep
print('walls', len(walls))
ax = [klein_of_functional_vector(x) for x in axis_pts[::100]]
print('axis klein samples', ax[:3], ax[-3:])
def kl_vec(v):
    T = -sf(v, f0); return (sf(v, f1)/T, sf(v, f2)/T)
json.dump(dict(rho=rho, yp=yp, ym=ym, yp_klein=kl_vec(yp), ym_klein=kl_vec(ym),
               chambers=chambers, walls=[dict(root=list(k), ends=v) for k, v in walls.items()],
               axis=[klein_of_functional_vector(x) for x in axis_pts[::20]]),
          open('/home/bepis/math/quiver-mutation/video/data/hyper3.json', 'w'))
