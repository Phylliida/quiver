#!/usr/bin/env python3
"""Check the Lean encoding of the transposed Lissajous divides against the polyline construction of FPST Def 16.1.

Lean `FPSTConj.transLiss a b c = liss b a c`: the Lissajous divide of x^a + y^b scanned along the y-axis, a
scannable divide on a strands: left caps P_c, columns j = 0..b-2 with crossings at the levels of parity c+1+j,
right caps P_{c+b} (levels in [1, a-1]).

Ground truth: the polyline divide `generators.lissajous(a, b, cp)` of ../../fpst/scripts/generators.py (the
(b-1) x (a-1) grid, b horizontal strands), with its coordinates swapped (x, y) -> (y, x) so that the a vertical
strands become horizontal, and the exact AG quiver of ../../fpst/scripts/divides.py.  The scan quiver is the closed
form of FPCONJ (../../fpst-conj/scripts/scan.py `ag_quiver`, = Lean `scanQuiver`).  For each (a, b, c) we report
which polyline colourings cp give an isomorphic quiver (node/region colours respected; 'reversed' = opposite quiver,
i.e. the other global sign convention for the regions, as in ../../fpst-conj2/scripts/check_wiring.py).
Result (amax = 9, bmax = 7): every transLiss a b c matches the transposed polyline with cp = c (96 / 96).
Usage: python3 -I check_transliss.py [amax] [bmax]
"""
import sys
import os

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', '..', 'fpst-conj', 'scripts'))
sys.path.insert(0, os.path.join(here, '..', '..', 'fpst', 'scripts'))

from scan import Scan, same_up_to_reversal  # noqa: E402
from divides import Divide  # noqa: E402
import generators  # noqa: E402


def P(q, k):
    return [l for l in range(1, k) if l % 2 == q % 2]


def trans_liss_scan(a, b, c):
    """Lean transLiss a b c = liss b a c (a strands)."""
    w = []
    for j in range(b - 1):
        w += P(c + 1 + j, a)
    return Scan(a, P(c, a), w, P(c + b, a))


def transposed_polyline(a, b, cp):
    D = generators.lissajous(a, b, cp)
    curves = [([(y, x) for (x, y) in pts], closed) for pts, closed in D.curves]
    return Divide(curves, name='Lissajous(%d,%d;c=%d) transposed' % (a, b, cp))


def main():
    amax = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    bmax = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    total = ok = 0
    for a in range(2, amax + 1):
        for b in range(2, bmax + 1):
            for c in (0, 1):
                B, col, _ = trans_liss_scan(a, b, c).ag_quiver()
                matches = []
                for cp in (0, 1):
                    for tag, D in (('T', transposed_polyline(a, b, cp)), ('', generators.lissajous(a, b, cp))):
                        res, _ = same_up_to_reversal(B, col, D.B, D.colours)
                        if res is not None:
                            matches.append('%scp=%d:%s' % (tag, cp, res))
                good = any(m.startswith('Tcp=%d:' % c) for m in matches)
                total += 1
                ok += good
                print('transLiss a=%d b=%d c=%d n=%3d  polyline matches: %s'
                      % (a, b, c, len(B), ' '.join(matches) if matches else 'NONE'))
    print('matched by the transposed polyline with the same colouring cp = c (up to reversal) %d / %d'
          % (ok, total))


if __name__ == '__main__':
    main()
