#!/usr/bin/env python3
"""Check the scan-word encodings used in Lean against the polyline constructions of FPST.

* Lean `FPSTConj.wiring a b c` = scannable divide with b strands, no caps, columns j = 0..a-1 with crossings at the
  levels l in [1, b-1] of parity c+1+j  (FPST Def 16.3, alternating wiring diagram);
* Lean `FPSTConj.liss a b c` = left caps P_c, columns P_{c+1+j} (j < a-1), right caps P_{c+a} (FPST Def 16.1).

Ground truth: the polyline divides of ../../fpst/scripts/generators.py (wiring, lissajous) and the exact quiver
computation of ../../fpst/scripts/divides.py.  The scan quiver is the closed form of FPCONJ (scan.py ag_quiver,
= Lean scanQuiver, verified against divides.py on random scannable divides).  For every (a, b, c) we report which
polyline colourings give the same quiver (up to isomorphism respecting node/region colours, or up to reversal).
Usage: python3 -I check_wiring.py [amax] [bmax]
"""
import sys
import os

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', '..', 'fpst-conj', 'scripts'))
sys.path.insert(0, os.path.join(here, '..', '..', 'fpst', 'scripts'))

from scan import Scan, same_up_to_reversal  # noqa: E402
import generators  # noqa: E402


def P(q, b):
    return [l for l in range(1, b) if l % 2 == q % 2]


def wiring_scan(a, b, c):
    w = []
    for j in range(a):
        w += P(c + 1 + j, b)
    return Scan(b, [], w, [])


def liss_scan(a, b, c):
    w = []
    for j in range(a - 1):
        w += P(c + 1 + j, b)
    return Scan(b, P(c, b), w, P(c + a, b))


def main():
    amax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    bmax = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    total = ok = 0
    for fam, scanf, polyf in (('wiring', wiring_scan, generators.wiring), ('liss', liss_scan, generators.lissajous)):
        for a in range(2, amax + 1):
            for b in range(2, bmax + 1):
                for c in (0, 1):
                    sc = scanf(a, b, c)
                    B, col, _ = sc.ag_quiver()
                    matches = []
                    for cp in (0, 1):
                        try:
                            D = polyf(a, b, cp)
                        except Exception as e:  # not a valid divide for divides.py
                            matches.append((cp, 'error: %s' % e))
                            continue
                        res, _ = same_up_to_reversal(B, col, D.B, D.colours)
                        if res is not None:
                            matches.append((cp, res))
                    good = any(isinstance(r, str) and r in ('same', 'reversed') for _, r in matches)
                    total += 1
                    ok += good
                    tag = 'b|a' if a % b == 0 else '   '
                    print('%-6s a=%2d b=%d c=%d %s n=%3d  polyline colourings matching: %s'
                          % (fam, a, b, c, tag, len(B), matches if matches else 'NONE'))
    print('matched %d / %d' % (ok, total))


if __name__ == '__main__':
    main()
