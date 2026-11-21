"""First-found adjacent descent = faithful port of user-impl/is_mutation_acyclic_adj.sage::descend_adjacent.

Order of trial: pairs (a,b) in itertools.combinations order; skip if G_ab <= 0 or not wiggle-adjacent;
for each pair try sigma (moved = b, pivot = a) first, then sigma^-1 (moved = a, pivot = b); take the
FIRST move with |psi(new)| < psi(old) (strict).  The reordering is list(range(a)) + L + [a,b] + R + rest.
Eigen data: Sage normalization (first nonzero entry 1) + sign rule, from tt.eigdata.
Default s = 2^(1/(2(n+1))) as in is_mutation_acyclic.

Admissibility uses a relative tolerance 10^(-2dps/3): exact ties |h_m - al h_p| = h_m (which occur when
2 gamma_m - al gamma_p lies in the rational kernel V of lambda_+, lambda_-) are thereby treated as
NOT admissible, as in exact arithmetic; genuine decreases are far above the tolerance.
"""
import sys, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import tt
from mpmath import mp, mpf

def default_s(n): return mpf(2) ** (mpf(1) / (2 * (n + 1)))

def chi(U, x, y):
    n = len(U); return sum(x[i] * U[i][j] * y[j] for i in range(n) for j in range(n) if U[i][j] and x[i] and y[j])

def prec_matrix(G):
    n = len(G); P = [[False] * n for _ in range(n)]
    for a in reversed(range(n)):
        for b in range(a + 1, n):
            P[a][b] = G[a][b] != 0 or any(P[a][r] and P[r][b] for r in range(a + 1, b))
    return P

def ff_step(U, C, psi, tol):
    """One user step. Returns (move, newC) or None. move = (a, b, kind, alpha), kind 1 = sigma (moved b)."""
    n = len(C); ht = lambda v: sum(psi[k] * v[k] for k in range(n) if v[k])
    G = [[chi(U, C[a], C[b]) for b in range(n)] for a in range(n)]
    P = prec_matrix(G)
    for a, b in itertools.combinations(range(n), 2):
        al = G[a][b]
        if al <= 0 or any(P[a][r] and P[r][b] for r in range(a + 1, b)): continue
        L = [r for r in range(a + 1, b) if P[r][b]]; R = [r for r in range(a + 1, b) if not P[r][b]]
        rows = [C[i] for i in list(range(a)) + L + [a, b] + R + list(range(b + 1, n))]
        p = a + len(L)
        for kind, (moved, pivot) in ((1, (b, a)), (2, (a, b))):
            r = [C[moved][k] - al * C[pivot][k] for k in range(n)]
            hr, hm = ht(r), ht(C[moved])
            if abs(hr) < hm * (1 - tol):
                v = [-t for t in r] if hr < 0 else r
                rows = list(rows)
                if moved == b: rows[p], rows[p + 1] = v, C[a]
                else: rows[p], rows[p + 1] = C[b], v
                return (a, b, kind, al), rows
    return None

def ff_run(U, s=None, dps=60, max_steps=10000, ed=None, psi=None, start=None, trace=None):
    """Returns (status, steps, final C). status: 'obtuse' | 'stall' | 'timeout' | 'noeig'."""
    mp.dps = dps; n = len(U)
    if psi is None:
        if ed is None: ed = tt.eigdata(U)
        if ed is None: return 'noeig', 0, None
        s = default_s(n) if s is None else (mpf(s) if not isinstance(s, str) else mpf(eval(s.replace('/', '*mpf(1)/'))))
        psi = tt.beacon(ed, s)
    tol = mpf(10) ** (-(2 * dps) // 3)
    ht = lambda v: sum(psi[k] * v[k] for k in range(n) if v[k])
    C = [list(v) for v in start] if start else [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-x for x in v] if ht(v) < 0 else v for v in C]
    for step in range(max_steps):
        res = ff_step(U, C, psi, tol)
        if res is None:
            G = [[chi(U, C[a], C[b]) for b in range(n)] for a in range(n)]
            obt = all(G[a][b] <= 0 for a in range(n) for b in range(a + 1, n))
            return ('obtuse' if obt else 'stall'), step, C
        if trace is not None: trace.append((res[0], [float(ht(v)) for v in C]))
        C = res[1]
    return 'timeout', max_steps, C

def rat(sstr):
    from fractions import Fraction
    q = Fraction(sstr); return mpf(q.numerator) / q.denominator

if __name__ == '__main__':
    import ast
    U = ast.literal_eval(sys.argv[1]); s = sys.argv[2] if len(sys.argv) > 2 else 'alg'
    for dps in (60, 120, 240):
        mp.dps = dps
        sv = None if s == 'alg' else rat(s)
        st, k, C = ff_run(U, sv, dps)
        print(dps, st, k)
