"""General-rank straight-line play (SLP), exact integer arithmetic.

State: p = z-positions (integers), q = f'-positions (integers; q = -g initially, g positive integers),
H = current height (integer; heights h_i positive integers).  lambda_T = f' + T z has positions q + T p; the
next wall is argmin_{i: p_i > 0} (-q_i/p_i, i).  A firing is allowed iff p_i > 0 and H - p_i h_i > 0 (case 1);
the SLP stops before a case-2 crossing (kind 'T') or when p <= 0 (kind 'dominant').

slp_naive: one firing per step (optionally records crossed roots beta_t = w_{t-1} alpha_{i_t}).
slp_fast : same play, but maximal SLP runs alternating on a pair {x,y} with A_xy = -2 (A~1 runs) are computed
           in closed form (binary search over the run length), in any rank.
"""
import random


def fire(v, i, A):
    vi = v[i]
    Ai = A[i]
    return [v[k] - vi * Ai[k] for k in range(len(v))]


def better(qa, pa, a, qb, pb, b):
    """(-qa/pa, a) < (-qb/pb, b) for pa, pb > 0."""
    l = -qa * pb
    r = -qb * pa
    return l < r or (l == r and a < b)


def next_wall(p, q):
    best = None
    for i in range(len(p)):
        if p[i] > 0 and (best is None or better(q[i], p[i], i, q[best], p[best], best)):
            best = i
    return best


def slp_naive(A, p, h, H, g=None, cap=10 ** 6, roots=False):
    r = len(A)
    p = list(p)
    g = list(h) if g is None else list(g)
    q = [-x for x in g]
    seq, vals = [], []
    M = [[int(i == j) for j in range(r)] for i in range(r)] if roots else None   # columns = w alpha_j
    betas = [] if roots else None
    while len(seq) < cap:
        i = next_wall(p, q)
        if i is None:
            return dict(kind='dominant', seq=seq, vals=vals, p=p, q=q, H=H, betas=betas)
        if H - p[i] * h[i] <= 0:
            return dict(kind='T', seq=seq, vals=vals, p=p, q=q, H=H, betas=betas)
        H -= p[i] * h[i]
        vals.append(p[i])
        seq.append(i)
        if roots:
            coli = [M[k][i] for k in range(r)]
            betas.append(tuple(coli))
            for j in range(r):
                a = A[i][j]
                if a:
                    for k in range(r):
                        M[k][j] -= a * coli[k]
        p = fire(p, i, A)
        q = fire(q, i, A)
    return dict(kind='cap', seq=seq, vals=vals, p=p, q=q, H=H, betas=betas)


# ---------- A~1 runs in closed form (any rank) ----------

def run_state(P, x, y, A, m):
    """positions after m alternating firings x, y, x, ... starting from P (A_xy = -2)."""
    n = m // 2
    D = P[x] + P[y]
    Q = list(P)
    Q[x] = P[x] + 2 * n * D
    Q[y] = P[y] - 2 * n * D
    for k in range(len(P)):
        if k == x or k == y:
            continue
        b = -A[x][k]
        c = -A[y][k]
        if b or c:
            Q[k] = P[k] + n * ((b + 2 * c) * P[x] + c * P[y]) + (b + c) * D * n * (n - 1)
    if m % 2 == 1:
        v = Q[x]
        Q = fire(Q, x, A)
    return Q


def run_cost(p, x, y, hx, hy, m):
    D = p[x] + p[y]
    ne = (m + 1) // 2
    no = m // 2
    sx = ne * p[x] + D * ne * (ne - 1)
    sy = no * (p[y] + 2 * p[x]) + D * no * (no - 1)
    return sx * hx + sy * hy


def run_ok(A, p, q, H, h, x, y, m):
    """is firing number m (0-based; firing 0 = x) of the alternating run an SLP firing that is legal, case 1?"""
    pm = run_state(p, x, y, A, m)
    qm = run_state(q, x, y, A, m)
    node = x if m % 2 == 0 else y
    if pm[node] <= 0:
        return False
    if H - run_cost(p, x, y, h[x], h[y], m) - pm[node] * h[node] <= 0:
        return False
    for k in range(len(p)):
        if k != node and pm[k] > 0 and better(qm[k], pm[k], k, qm[node], pm[node], node):
            return False
    return True


def run_length(A, p, q, H, h, x, y):
    """number of firings of the maximal SLP run x, y, x, ... (firing 0 assumed ok; good firings form an initial
    segment by convexity of the star of the face {x,y}, NOTES (I4))."""
    if not run_ok(A, p, q, H, h, x, y, 1):
        return 1
    lo, hi = 1, 2
    while run_ok(A, p, q, H, h, x, y, hi):
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if run_ok(A, p, q, H, h, x, y, mid):
            lo = mid
        else:
            hi = mid
    return lo + 1


def slp_fast(A, p, h, H, g=None, cap=10 ** 6, trace=False):
    r = len(A)
    p = list(p)
    g = list(h) if g is None else list(g)
    q = [-x for x in g]
    macros = firings = runs = 0
    tr = [] if trace else None
    while macros < cap:
        i = next_wall(p, q)
        if i is None:
            return dict(kind='dominant', p=p, q=q, H=H, macros=macros, firings=firings, runs=runs, trace=tr)
        if H - p[i] * h[i] <= 0:
            return dict(kind='T', p=p, q=q, H=H, macros=macros, firings=firings, runs=runs, trace=tr)
        H1 = H - p[i] * h[i]
        p1 = fire(p, i, A)
        q1 = fire(q, i, A)
        j = next_wall(p1, q1)
        if j is not None and A[i][j] == -2 and H1 - p1[j] * h[j] > 0:
            m = run_length(A, p, q, H, h, i, j)
            if trace:
                tr.append(('run', i, j, m, p[i]))
            H = H - run_cost(p, i, j, h[i], h[j], m)
            p = run_state(p, i, j, A, m)
            q = run_state(q, i, j, A, m)
            firings += m
            runs += 1
        else:
            if trace:
                tr.append(('fire', i, p[i]))
            p, q, H = p1, q1, H1
            firings += 1
        macros += 1
    return dict(kind='cap', p=p, q=q, H=H, macros=macros, firings=firings, runs=runs, trace=tr)


# ---------- GCM utilities ----------

def inertia(A):
    """exact inertia (n_plus, n_minus, n_zero) of a symmetric integer matrix via fraction-free symmetric
    elimination with pivoting (Sylvester)."""
    from fractions import Fraction as Fr
    n = len(A)
    M = [[Fr(A[i][j]) for j in range(n)] for i in range(n)]
    pos = neg = 0
    idx = list(range(n))
    while idx:
        # pick a nonzero diagonal pivot if possible
        piv = next((i for i in idx if M[i][i] != 0), None)
        if piv is None:
            # find nonzero off-diagonal pair (i,j); use 2x2 block -> one pos one neg
            pair = next(((i, j) for i in idx for j in idx if i < j and M[i][j] != 0), None)
            if pair is None:
                break
            i, j = pair
            # replace row/col i by i + j (congruence) -> diagonal 2 M_ij != 0
            for k in range(n):
                M[i][k] += M[j][k]
            for k in range(n):
                M[k][i] += M[k][j]
            continue
        d = M[piv][piv]
        if d > 0:
            pos += 1
        else:
            neg += 1
        idx.remove(piv)
        for i in idx:
            f = M[i][piv] / d
            if f:
                for k in idx:
                    M[i][k] -= f * M[piv][k]
        for i in idx:
            M[piv][i] = M[i][piv] = Fr(0)
    return pos, neg, n - pos - neg


def random_gcm(r, entries, rng, connected=True):
    while True:
        A = [[2 if i == j else 0 for j in range(r)] for i in range(r)]
        for i in range(r):
            for j in range(i + 1, r):
                e = rng.choice(entries)
                A[i][j] = A[j][i] = -e
        if not connected or is_connected(A):
            return A


def is_connected(A):
    r = len(A)
    seen = {0}
    st = [0]
    while st:
        i = st.pop()
        for j in range(r):
            if A[i][j] and j not in seen:
                seen.add(j)
                st.append(j)
    return len(seen) == r


def affine_subsets(A, maxsize=None):
    """connected index subsets J with A_J affine (psd with 1-dim kernel), by brute force (small r)."""
    from itertools import combinations
    r = len(A)
    out = []
    for s in range(2, (maxsize or r) + 1):
        for J in combinations(range(r), s):
            B = [[A[i][j] for j in J] for i in J]
            if not is_connected(B):
                continue
            pp, nn, zz = inertia(B)
            if nn == 0 and zz == 1:
                out.append(J)
    return out
