"""SLP with closed-form affine star blocks (any rank, any connected affine sub-diagram J of type A~, D~, E~).

Same play as slpr.slp_naive, but a maximal run of consecutive SLP crossings inside the star v W_J C of the face
F_J (J connected affine, containing the next wall) is computed in closed form:
  P(T) := [ (lam_T, delta_J) < 0, u = locate(lam_T), u^{-1} lam_T in C (star), height after u > 0 ]
is true exactly on an initial interval of T (star convex, NOTES (I4); heights decrease along the play), and the
state at a generic T is (u^{-1} p, u^{-1} q, H + h(u^{-1} y - y)) (affine.AffineBlock).  The block end is found by
bisection on T, each step O(poly(r)) exact operations.  Among the affine J containing the next wall, the block that
crosses the most walls is used; macro-step count = #blocks + #single firings.
"""
import sys
from fractions import Fraction as Fr
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/ugr/code')
from slpr import fire, next_wall, better
from affine import AffineBlock, affine_components


def legal_next(p, q, H, h):
    i = next_wall(p, q)
    if i is None:
        return None, 'dominant'
    if H - p[i] * h[i] <= 0:
        return i, 'T'
    return i, 'ok'


def block_state(blk, p, q, H, h, T):
    """state at time T if lam_T is in the star of F_J (relative to the frame of (p, q)) with positive height."""
    r = len(p)
    mu = [q[k] + T * p[k] for k in range(r)]
    u = blk.locate(mu)
    if u is None:
        return None
    p2, inc = blk.apply(u, p, [0] * r)
    q2 = blk.apply(u, q)
    H2 = H + sum(inc[l] * h[l] for l in range(r))
    if H2 <= 0:
        return None
    for k in range(r):
        v = q2[k] + T * p2[k]
        if v > 0:
            return None
        if v == 0:
            return 'tie'
    return (p2, q2, H2, blk.crossings(mu))


def run_block(blk, p, q, H, h, maxit=4000):
    """maximal SLP run inside the star of F_J starting at state (p, q, H), whose next wall is in J and legal.
    Returns (p, q, H, number of firings, iterations)."""
    J = set(blk.J)
    i, st = legal_next(p, q, H, h)
    assert st == 'ok' and i in J
    T1 = Fr(-q[i], p[i])
    # fire the first wall naively
    H1 = H - p[i] * h[i]
    p1 = fire(p, i, A_of(blk))
    q1 = fire(q, i, A_of(blk))
    lo = (p1, q1, H1, 0)
    Tlo = T1
    nfired = 1
    # exponential search for T_hi with P(T_hi) false
    d = max(T1, Fr(1))
    Thi = T1 + d
    it = 0
    while True:
        s = block_state(blk, p1, q1, H1, h, Thi)
        if s == 'tie':
            Thi += d / 7
            continue
        if s is None:
            break
        j, st2 = legal_next(s[0], s[1], s[2], h)
        if st2 != 'ok' or j not in J:
            return s[0], s[1], s[2], nfired + s[3], it
        lo = s
        d *= 2
        Thi = T1 + d
        it += 1
        if it > maxit:
            raise RuntimeError('no exit found')
    base = (p1, q1, H1)
    # bisection (with one naive look-ahead firing per step, so that ties / short last gaps cannot stall it)
    A = A_of(blk)
    while it < maxit:
        it += 1
        pl, ql, Hl, nl = lo
        j, st2 = legal_next(pl, ql, Hl, h)
        if st2 != 'ok' or j not in J:
            return pl, ql, Hl, nfired + nl, it
        s1 = (fire(pl, j, A), fire(ql, j, A), Hl - pl[j] * h[j], nl + 1)
        j2, st3 = legal_next(s1[0], s1[1], s1[2], h)
        if st3 != 'ok' or j2 not in J:
            return s1[0], s1[1], s1[2], nfired + s1[3], it
        T2 = Fr(-s1[1][j2], s1[0][j2])
        if T2 >= Thi:
            raise RuntimeError('inconsistent bracket')
        Tm = (T2 + Thi) / 2
        s = block_state(blk, base[0], base[1], base[2], h, Tm)
        k = 0
        while s == 'tie' and k < 20:
            Tm = Tm + (Thi - Tm) / 1000
            s = block_state(blk, base[0], base[1], base[2], h, Tm)
            k += 1
        if s == 'tie':
            raise RuntimeError('tie')
        if s is None:
            Thi = Tm
            lo = s1
        else:
            lo = s
    raise RuntimeError('bisection did not converge')


_A_REG = {}


def A_of(blk):
    return blk.A


def slp_aff(A, p, h, H, g=None, cap=10 ** 5, blocks=None, trace=False):
    r = len(A)
    p = list(p)
    g = list(h) if g is None else list(g)
    q = [-x for x in g]
    if blocks is None:
        blocks = [AffineBlock(A, J) for J in affine_components(A)]
    macros = firings = nblocks = 0
    tr = [] if trace else None
    iters = 0
    while macros < cap:
        i, st = legal_next(p, q, H, h)
        if st == 'dominant':
            return dict(kind='dominant', p=p, q=q, H=H, macros=macros, firings=firings, blocks=nblocks, trace=tr, iters=iters)
        if st == 'T':
            return dict(kind='T', p=p, q=q, H=H, macros=macros, firings=firings, blocks=nblocks, trace=tr, iters=iters)
        best = None
        for blk in blocks:
            if i in blk.J:
                res = run_block(blk, p, q, H, h)
                iters += res[4]
                if best is None or res[3] > best[3]:
                    best = res
        if best is not None and best[3] >= 2:
            if trace:
                tr.append(('block', i, best[3], p[i]))
            p, q, H = best[0], best[1], best[2]
            firings += best[3]
            nblocks += 1
        else:
            if trace:
                tr.append(('fire', i, p[i]))
            H -= p[i] * h[i]
            p = fire(p, i, A)
            q = fire(q, i, A)
            firings += 1
        macros += 1
    return dict(kind='cap', p=p, q=q, H=H, macros=macros, firings=firings, blocks=nblocks, trace=tr, iters=iters)
