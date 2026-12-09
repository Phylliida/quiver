#!/usr/bin/env python3
"""Check the Lean encodings of FPST's (6,4) and (8,4) figure scans (TransLiss/Figures.lean).

* fig84L, fig84R = liss 8 4 1: FPST Fig. fig:link-equivalent=>mutation-equivalent draws the two divides AND their
  quivers.  We transcribe the drawn quivers (picture coordinates of the \\vector commands in fpst14.tex) and compare
  them with the scan quivers (closed form of ../../fpst-conj/scripts/scan.py = Lean scanQuiver), up to isomorphism
  (and up to reversal = the other global sign convention).
* fig64B1, fig64B2, fig64D (Fig. fig:transforming-into-scannable, bottom row): no quiver is drawn; we check the
  number of quiver vertices is the Milnor number 15 of x^6 + y^4, and print the braid words.
Usage: python3 -I check_figures.py
"""
import sys
import os

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', '..', 'fpst-conj', 'scripts'))
sys.path.insert(0, os.path.join(here, '..', '..', 'fpst', 'scripts'))

from scan import Scan  # noqa: E402
from qutil import isomorphism, neg  # noqa: E402

# Left quiver of the figure (unitlength 2.4pt): arrows (tail, head) by vertex coordinates.
LEFT = [((10, 0), (0, 0)), ((10, 20), (0, 20)),
        ((10, 0), (20, 0)), ((10, 10), (20, 10)), ((10, 20), (20, 20)),
        ((30, 10), (20, 10)), ((30, 10), (40, 10)), ((50, 10), (40, 10)), ((50, 10), (60, 10)),
        ((40, 0), (20, 0)), ((40, 20), (20, 20)), ((40, 0), (60, 0)), ((40, 20), (60, 20)),
        ((70, 0), (80, 0)), ((70, 20), (80, 20)),
        ((70, 0), (60, 0)), ((70, 10), (60, 10)), ((70, 20), (60, 20)),
        ((10, 20), (10, 10)), ((20, 20), (20, 10)), ((60, 20), (60, 10)), ((70, 20), (70, 10)), ((40, 10), (40, 0)),
        ((10, 0), (10, 10)), ((20, 0), (20, 10)), ((60, 0), (60, 10)), ((70, 0), (70, 10)), ((40, 10), (40, 20)),
        ((20, 10), (10, 20)), ((20, 10), (10, 0)), ((60, 10), (70, 20)), ((60, 10), (70, 0)),
        ((40, 20), (30, 10)), ((40, 20), (50, 10)), ((40, 0), (30, 10)), ((40, 0), (50, 10)),
        ((20, 10), (40, 20)), ((20, 10), (40, 0)), ((60, 10), (40, 20)), ((60, 10), (40, 0))]
LEFT_V = [(40, 20), (40, 0)] + [(x, 20) for x in (0, 10, 20, 60, 70, 80)] + [(x, 10) for x in range(10, 80, 10)] \
    + [(x, 0) for x in (0, 10, 20, 60, 70, 80)]

RIGHT = []
for y in (0, 10, 20):
    for x0 in (0, 20, 40):
        RIGHT.append(((x0, y), (x0 + 10, y)))
    for x0 in (20, 40, 60):
        RIGHT.append(((x0, y), (x0 - 10, y)))
for x in range(0, 70, 10):
    RIGHT.append(((x, 0), (x, 10)))
    RIGHT.append(((x, 20), (x, 10)))
for x0 in (10, 30, 50):
    for dx in (-10, 10):
        for dy in (-10, 10):
            RIGHT.append(((x0, 10), (x0 + dx, 10 + dy)))
RIGHT_V = [(x, y) for x in range(0, 70, 10) for y in (0, 10, 20)]


def matrix(V, arrows):
    idx = {v: i for i, v in enumerate(V)}
    assert len(idx) == len(V)
    B = [[0] * len(V) for _ in V]
    for s, t in arrows:
        B[idx[s]][idx[t]] += 1
        B[idx[t]][idx[s]] -= 1
    return B


def compare(name, sc, V, arrows):
    B, col, _ = sc.ag_quiver()
    D = matrix(V, arrows)
    same = isomorphism(B, D) is not None
    rev = isomorphism(B, neg(D)) is not None
    print('%-7s n=%d drawn n=%d  isomorphic: %s  reversed: %s' % (name, len(B), len(D), same, rev))
    return same or rev


def bw(sc):
    return sc.L + sc.w + sc.R + sc.w[::-1]


def main():
    ok = True
    fig84L = Scan(4, [], [1, 3, 2, 1, 3, 2, 2, 1, 3, 2, 1, 3], [])
    fig84R = Scan(4, [1, 3], [2, 1, 3, 2, 1, 3, 2, 1, 3, 2], [1, 3])
    ok &= compare('fig84L', fig84L, LEFT_V, LEFT)
    ok &= compare('fig84R', fig84R, RIGHT_V, RIGHT)
    for name, w in (('fig64B1', [1, 3, 1, 2, 1, 3, 2, 2]), ('fig64B2', [1, 3, 2, 1, 2, 3, 2, 2]),
                    ('fig64D', [1, 3, 2, 1, 3, 2, 3, 2])):
        sc = Scan(4, [], w, [1, 3])
        B, _, _ = sc.ag_quiver()
        print('%-7s n=%d (Milnor number of x^6+y^4: 15)  braid word %s' % (name, len(B), bw(sc)))
        ok &= len(B) == 15
    print('ALL OK' if ok else 'MISMATCH')


if __name__ == '__main__':
    main()
