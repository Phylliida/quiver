"""Coordinator sanity check (NOT a proof): GHKK Thm 1.13-type positivity for our algebraic CSD element.
For each primitive n in the cone (degree <= D), psi_n(g_s) = exp(sum_j c_j z^{jn}) acts by z^m -> z^m f_n^{w(n,m)} with
log f_n = sum_j j c_j z^{jn}. Positivity: f_n = prod_j (1+z^{jn})^{e_j} with e_j nonnegative INTEGERS.
Uses sc_mi_check.Seed (faithful truncated rep, arithmetic mod P); integers reconstructed from the symmetric range."""
import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/formalization-survey/coordinator-checks')
import numpy as np
from sc_mi_check import Seed, P, inv, primitive

def sym(v):
    v %= P
    return v - P if v > P // 2 else v

def perp_basis(n):
    """Integer basis of {v : v.n = 0} (exact, via sympy nullspace)."""
    import sympy as sp
    from math import lcm
    ns = sp.Matrix([list(n)]).nullspace()
    out = []
    for v in ns:
        den = lcm(*[int(sp.fraction(x)[1]) for x in v])
        out.append([int(x * den) for x in v])
    return out

def wall_points(n, rnd):
    B = perp_basis(n)
    pts = []
    irr = [1.0, 2 ** 0.5, 3 ** 0.5, 5 ** 0.5]
    for _ in range(4):
        coeffs = [rnd.choice([-3, -2, -1, 1, 2, 3]) * irr[i] for i in range(len(B))]
        z = [sum(c * b[j] for c, b in zip(coeffs, B)) for j in range(len(n))]
        pts.append(z)
    return pts

def wall_exponents(s, L, n, z):
    _, L0, _ = s.decomp(L, z)
    ps = {m: c for m, c in L0.items() if primitive(m)[0] == tuple(n)}
    J = max([sum(abs(x) for x in m) // max(1, sum(abs(x) for x in n)) for m in ps] + [0])
    # a_m = m * c_m  (log f_n coefficients), m = multiple index
    a = {}
    for m, c in ps.items():
        _, j = primitive(m)
        a[j] = c * j % P
    e = {}
    jmax = max(a.keys(), default=0)
    for m in range(1, jmax + 1):
        val = a.get(m, 0)
        for j in range(1, m):
            if m % j == 0:
                r = m // j
                val = (val - e.get(j, 0) * ((1 if r % 2 else P - 1) * inv(r) % P)) % P
        e[m] = val
    return {j: sym(v) for j, v in e.items() if v % P}, jmax

def run(W, D):
    r = len(W)
    s = Seed(W, np.eye(r, dtype=np.int64), D)
    g = s.csd()
    import random
    rnd = random.Random(7)
    prims = sorted({primitive(m)[0] for m in s.mons}, key=s.deg)
    bad, walls = [], 0
    for n in prims:
        for z in wall_points(n, rnd):
            assert any(abs(c) > 1e-9 for c in z)
            ex, _ = wall_exponents(s, g, n, z)
            if ex:
                walls += 1
                if any(v < 0 for v in ex.values()):
                    bad.append((n, [round(t, 2) for t in z], ex))
                elif r == 2 and s.deg(n) <= 5:
                    print('   wall', n, ex)
    return walls, bad

if __name__ == '__main__':
    D = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    for name, W in [('rank2 b=2 (Kronecker)', [[0, 2], [-2, 0]]), ('rank2 b=3', [[0, 3], [-3, 0]]),
                    ('rank3 Markov', [[0, 2, -2], [-2, 0, 2], [2, -2, 0]]), ('rank3 wild acyclic', [[0, 2, 1], [-2, 0, 2], [-1, -2, 0]])]:
        Dn = D if len(W) == 2 else min(D, 6)
        walls, bad = run(W, Dn)
        print(f'=== {name}, D={Dn}: nontrivial (wall, point) samples {walls}, NEGATIVE exponents {len(bad)}', bad[:5]); sys.stdout.flush()
