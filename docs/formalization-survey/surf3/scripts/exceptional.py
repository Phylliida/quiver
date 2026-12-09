"""The eleven exceptional quivers of FeST Thm 6.1 (arrow lists; labelling matches the Lean files)."""
import sys, time
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/formalization-survey/surf3/scripts')
from quivers import *

ARROWS = {}
SIZE = {}

def T(arms):
    """tree: branch vertex 0, arms of the given lengths, arrows pointing away from 0"""
    arrows = []; n = 1
    for a in arms:
        prev = 0
        for _ in range(a):
            arrows.append((prev, n, 1)); prev = n; n += 1
    return n, arrows

def ell(tails):
    """DO §1.5: a = 0, c = 1, c => a, arms b with a -> b -> c, tails t_m -> ... -> t_1 -> b"""
    arrows = [(1, 0, 2)]
    n = 2
    for t in tails:
        b = n; n += 1
        arrows += [(0, b, 1), (b, 1, 1)]
        prev = b
        for _ in range(t):
            x = n; n += 1
            arrows.append((x, prev, 1)); prev = x
    return n, arrows

DEF = {
    'E6': T([1, 2, 2]), 'E7': T([1, 2, 3]), 'E8': T([1, 2, 4]),
    'tE6': T([2, 2, 2]), 'tE7': T([1, 3, 3]), 'tE8': T([1, 2, 5]),
    'E6_11': ell([1, 1, 1]), 'E7_11': ell([2, 0, 2]), 'E8_11': ell([1, 0, 4]),
    # DO §3: x = 0, y1 = 1, z1 = 2, y2 = 3, z2 = 4, w = 5 (X7: w1 = 6? no: x -> 5 => 6 -> x)
    'X6': (6, [(0, 1, 1), (1, 2, 2), (2, 0, 1), (0, 3, 1), (3, 4, 2), (4, 0, 1), (5, 0, 1)]),
    'X7': (7, [(0, 1, 1), (1, 2, 2), (2, 0, 1), (0, 3, 1), (3, 4, 2), (4, 0, 1), (0, 5, 1), (5, 6, 2), (6, 0, 1)]),
}
Q = {}
for name, (n, arrows) in DEF.items():
    ARROWS[name] = arrows
    SIZE[name] = n
    Q[name] = from_arrows(n, arrows)

if __name__ == '__main__':
    for name in sys.argv[1:] or Q:
        t = time.time()
        L = mutclass(Q[name], limit=50000, bound=2)
        print(name, len(Q[name]), None if L is None else len(L), '%.1fs' % (time.time() - t), flush=True)
