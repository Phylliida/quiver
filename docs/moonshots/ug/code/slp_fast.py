"""SLP with closed-form A~1 runs (exact rationals). Same play as slp.slp, but a maximal run of SLP firings
alternating on a pair {x,y} with A_xy = -2 is computed in O(log length) closed-form evaluations.
Closed forms (D = P_x + P_y is invariant; b = -A_xk, c = -A_yk; firings x,y,x,y,...):
  after 2n firings: P_x + 2nD, P_y - 2nD, P_k + n((b+2c)P_x + cP_y) + (b+c) D n(n-1);
  firing 2n (node x) has value P_x + 2nD, firing 2n+1 (node y) has value P_y + 2P_x + 2nD.
These hold for p (z-positions) and q (f'-positions) alike (linear)."""
from fractions import Fraction as Fr
import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/ug/code')
from slp import fire_vec

def state_after(P, x, y, k, b, c, m):
    """positions after m alternating firings x,y,x,... starting from P (list indexed by node)."""
    n = m // 2; D = P[x] + P[y]
    Q = list(P)
    Q[x] = P[x] + 2 * n * D; Q[y] = P[y] - 2 * n * D
    Q[k] = P[k] + n * ((b + 2 * c) * P[x] + c * P[y]) + (b + c) * D * n * (n - 1)
    if m % 2 == 1:
        v = Q[x]; Q[x] = -v; Q[y] = Q[y] + 2 * v; Q[k] = Q[k] + b * v
    return Q

def cost_after(p, x, y, hx, hy, m):
    """total height spent by the first m firings (x at even steps, y at odd steps)."""
    D = p[x] + p[y]
    ne = (m + 1) // 2          # number of x-firings: steps 0,2,..: values p_x + 2nD, n = 0..ne-1
    no = m // 2                # y-firings: values p_y + 2p_x + 2nD, n = 0..no-1
    sx = ne * p[x] + D * ne * (ne - 1)
    sy = no * (p[y] + 2 * p[x]) + D * no * (no - 1)
    return sx * hx + sy * hy

def step_ok(A, p, q, H, h, x, y, k, b, c, m):
    """is firing number m (m >= 1) of the run an SLP firing that is legal and case 1?"""
    pm = state_after(p, x, y, k, b, c, m); qm = state_after(q, x, y, k, b, c, m)
    node = x if m % 2 == 0 else y
    if pm[node] <= 0: return False
    Hm = H - cost_after(p, x, y, h[x], h[y], m)
    if Hm - pm[node] * h[node] <= 0: return False
    if pm[k] > 0:
        if (Fr(-qm[k], pm[k]), k) < (Fr(-qm[node], pm[node]), node): return False
    return True

def run_length(A, p, q, H, h, x, y):
    """maximal m such that firings 1..m-1 of the alternating run x,y,x,... are SLP/legal/case-1 (firing 0 = x
    assumed ok). Assumes the good steps form an initial segment (convexity argument; checked in tests)."""
    k = 3 - x - y; b = -A[x][k]; c = -A[y][k]
    if not step_ok(A, p, q, H, h, x, y, k, b, c, 1): return 1
    lo = 1; hi = 2
    while step_ok(A, p, q, H, h, x, y, k, b, c, hi): lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if step_ok(A, p, q, H, h, x, y, k, b, c, mid): lo = mid
        else: hi = mid
    return lo + 1               # firings 0..lo are ok

def slp_fast(A, p, h, H, g=None, cap=10 ** 6):
    r = len(A); assert r == 3
    p = list(p); g = list(h) if g is None else list(g); h = [Fr(x) for x in h]
    q = [-Fr(x) for x in g]; H = Fr(H); macros = 0; firings = 0; runs = 0
    while macros < cap:
        pos = [i for i in range(r) if p[i] > 0]
        if not pos: return dict(kind='dominant', p=p, q=q, H=H, macros=macros, firings=firings, runs=runs)
        i = min(pos, key=lambda k: (Fr(-q[k], p[k]), k))
        if H - p[i] * h[i] <= 0: return dict(kind='T', p=p, q=q, H=H, macros=macros, firings=firings, runs=runs)
        # one naive firing of i, then see whether the SLP continues with an A~1 partner of i
        H1 = H - p[i] * h[i]; p1 = fire_vec(p, i, A); q1 = fire_vec(q, i, A)
        pos1 = [j for j in range(r) if p1[j] > 0]
        j = min(pos1, key=lambda k: (Fr(-q1[k], p1[k]), k)) if pos1 else None
        if j is not None and A[i][j] == -2:
            m = run_length(A, p, q, H, h, i, j)
            k = 3 - i - j; b = -A[i][k]; c = -A[j][k]
            H = H - cost_after(p, i, j, h[i], h[j], m)
            p = state_after(p, i, j, k, b, c, m); q = state_after(q, i, j, k, b, c, m)
            firings += m; runs += 1
        else:
            p, q, H = p1, q1, H1; firings += 1
        macros += 1
    return dict(kind='cap', p=p, q=q, H=H, macros=macros, firings=firings, runs=runs)
