#!/usr/bin/env python3
"""Explicit divide families of FPST (arXiv:1711.10598), as exact polylines.

* lissajous(a, b, c): FPST Def 16.1 (def:lissajous).  A (b-1) x (a-1) grid of unit squares, checkerboard colouring
  c in {0, 1} (square (i, j) is black iff (i + j) % 2 == c); every black square is replaced by a crossing (its two
  diagonals); the remaining grid segments are the outer sides of the white squares (interior sides are sides of a
  black square and disappear).  Represents x^a + y^b = 0 (a real form of it).
* wiring(a, b, c): FPST Def 16.3 (def:wiring-a-ac), alternating wiring diagram: (b-1) x a grid, crossings in black
  squares, all remaining vertical segments removed.  For b | a it represents x^a + y^b (FPST §16).
* chain(K, left, right, lines): two strands crossing K times (nodes at x = 1..K), ends 'open' (two free ends) or
  'closed' (a cap), plus vertical lines at the given x positions.  The A_n divides of FPST Prop 18.7 / Fig 64
  are chain(K, ., .) and the D_n divides (Fig 65) are chain + one vertical line.
"""
from fractions import Fraction as Fr
from divides import Divide


def _grid_divide(rows, cols, black, keep_vertical=True, name=''):
    segs = []
    for i in range(rows):
        for j in range(cols):
            if black(i, j):
                segs.append(((j, i), (j + 1, i + 1)))
                segs.append(((j, i + 1), (j + 1, i)))
            else:
                if i == 0:
                    segs.append(((j, 0), (j + 1, 0)))
                if i == rows - 1:
                    segs.append(((j, rows), (j + 1, rows)))
                if keep_vertical:
                    if j == 0:
                        segs.append(((0, i), (0, i + 1)))
                    if j == cols - 1:
                        segs.append(((cols, i), (cols, i + 1)))
    return Divide([([p, q], False) for p, q in segs], name=name)


def lissajous(a, b, c=0):
    assert a >= 2 and b >= 2
    return _grid_divide(b - 1, a - 1, lambda i, j: (i + j) % 2 == c, True, 'Lissajous(%d,%d;c=%d)' % (a, b, c))


def wiring(a, b, c=0):
    return _grid_divide(b - 1, a, lambda i, j: (i + j) % 2 == c, False, 'Wiring(%d,%d;c=%d)' % (a, b, c))


def chain(K, left='open', right='open', lines=(), name=''):
    """Two strands P, Q crossing at (j, 0), j = 1..K; between crossings j and j+1, P is at (j + 1/2, s_j) and Q
    at (j + 1/2, -s_j) with s_j = (-1)^j.  Ends: 'open' (free ends at x = 0 or K + 1) or 'closed' (a cap)."""
    h = Fr(1, 2)
    s = lambda j: 1 if j % 2 == 0 else -1
    P, Q = [], []
    for j in range(1, K + 1):
        P.append((j, 0)); Q.append((j, 0))
        if j < K:
            P.append((j + h, s(j))); Q.append((j + h, -s(j)))
    if left == 'open':
        P = [(0, 2 * s(0))] + P; Q = [(0, -2 * s(0))] + Q
    else:
        P = [(h, s(0))] + P; Q = [(h, -s(0))] + Q
    if right == 'open':
        P = P + [(K + 1, 2 * s(K))]; Q = Q + [(K + 1, -2 * s(K))]
    else:
        P = P + [(K + h, s(K))]; Q = Q + [(K + h, -s(K))]
    if left == 'open' and right == 'open':
        curves = [(P, False), (Q, False)]
    elif left == 'closed' and right == 'closed':
        curves = [(P + [(K + 1, 0)] + list(reversed(Q)) + [(0, 0)], True)]
    elif left == 'closed':
        curves = [(list(reversed(P)) + [(0, 0)] + Q, False)]
    else:
        curves = [(P + [(K + 1, 0)] + list(reversed(Q)), False)]
    for x in lines:
        curves.append(([(Fr(x), -3), (Fr(x), 3)], False))
    return Divide(curves, name=name or 'chain(%d,%s,%s,%s)' % (K, left, right, [str(x) for x in lines]))


def A_divides(n):
    """FPST Prop 18.7 (Callahan, Chislenko): the divides of type A_n (Fig 64)."""
    out = []
    if n % 2 == 1:
        k = (n + 1) // 2                 # (i): two intervals crossing k times
        out.append(('A%d(i)' % n, chain(k, 'open', 'open')))
        if n >= 3:                       # (ii): closed curve with (n-1)/2 self-crossings
            out.append(('A%d(ii)' % n, chain((n - 1) // 2, 'closed', 'closed')))
        else:
            from divides import circle
            out.append(('A1(ii)', Divide([(circle((0, 0), 1, 16), True)], name='circle')))
    else:
        out.append(('A%d(iii)' % n, chain(n // 2, 'open', 'closed')))
    return out


def D_divides(n):
    """FPST Prop 18.7: the floor(n/2) divides of type D_n (Fig 65): an A_{n-3} divide overlaid with a
    vertical line, through one region (up to symmetry) or across the two free tails at an open end."""
    m = n - 3
    out = []
    h = Fr(1, 2)
    if m == 0:
        raise ValueError
    if m % 2 == 1:
        k = (m + 1) // 2                 # type (i): K = k crossings, bigons between consecutive crossings
        nb = k - 1
        for j in range(1, (nb + 1) // 2 + 1):      # bigon between crossings j, j+1 (up to symmetry)
            out.append(('D%d(i,bigon%d)' % (n, j), chain(k, 'open', 'open', [j + h])))
        out.append(('D%d(i,tails)' % n, chain(k, 'open', 'open', [k + Fr(3, 4)])))
        K = (m - 1) // 2                 # type (ii): closed, regions = K + 1 (caps + bigons)
        if K == 0:
            from divides import circle
            out.append(('D%d(ii,reg1)' % n, Divide([(circle((0, 0), 1, 24), True),
                                                       ([(0, -3), (0, 3)], False)], name='circle+line')))
        else:
            regs = [Fr(1, 2)] + [j + h for j in range(1, K)] + [K + h]   # x positions inside regions
            for idx in range((len(regs) + 1) // 2):
                out.append(('D%d(ii,reg%d)' % (n, idx + 1), chain(K, 'closed', 'closed', [regs[idx]])))
    else:
        K = m // 2                       # type (iii): open left, closed right; regions = K
        regs = [j + h for j in range(1, K)] + [K + h]
        for idx, x in enumerate(regs):
            out.append(('D%d(iii,reg%d)' % (n, idx + 1), chain(K, 'open', 'closed', [x])))
        out.append(('D%d(iii,tails)' % n, chain(K, 'open', 'closed', [Fr(1, 4)])))
    return out
