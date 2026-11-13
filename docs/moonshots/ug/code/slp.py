"""Straight-line play (SLP) for the height-bounded numbers game (exact rationals; any rank).
State: p = z-positions (integers), q = f'-positions (q = -g initially, g > 0 any positive vector; default g = h).
lambda_T = f' + T z has positions q + T p; the next wall crossed is argmin_{i: p_i > 0} (-q_i/p_i).
A firing is allowed iff p_i > 0 and H - p_i h_i > 0 (case 1); SLP stops before a case-2 crossing (T-position)
or when no p_i > 0 (dominant)."""
from fractions import Fraction as Fr

def fire_vec(v, i, A):
    vi = v[i]; return [v[k] - vi * A[i][k] for k in range(len(v))]

def slp(A, p, h, H, g=None, cap=10 ** 6, record=False):
    r = len(A); p = list(p); g = list(h) if g is None else list(g)
    q = [-Fr(x) for x in g]; H = Fr(H); T = Fr(0); seq = []; Ts = []; vals = []
    while len(seq) < cap:
        pos = [i for i in range(r) if p[i] > 0]
        if not pos: return dict(kind='dominant', seq=seq, Ts=Ts, vals=vals, p=p, H=H)
        i = min(pos, key=lambda k: (Fr(-q[k], p[k]), k))
        Ti = Fr(-q[i], p[i])
        assert Ti >= T, (Ti, T)
        if H - p[i] * Fr(h[i]) <= 0: return dict(kind='T', seq=seq, Ts=Ts, vals=vals, p=p, H=H)
        H -= p[i] * Fr(h[i]); vals.append(p[i]); seq.append(i); Ts.append(Ti); T = Ti
        p = fire_vec(p, i, A); q = fire_vec(q, i, A)
    return dict(kind='cap', seq=seq, Ts=Ts, vals=vals, p=p, H=H)

def macro_count(seq, A):
    """single crossings, with each maximal alternating run on a pair {i,j} with A_ij = -2 (A~1 run) counted once."""
    m = 0; t = 0
    while t < len(seq):
        if t + 1 < len(seq) and A[seq[t]][seq[t + 1]] == -2:
            u = t + 2; pair = {seq[t], seq[t + 1]}
            while u < len(seq) and seq[u] in pair and seq[u] != seq[u - 1]: u += 1
            m += 1; t = u
        else:
            m += 1; t += 1
    return m
