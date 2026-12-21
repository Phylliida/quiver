# Coordinator check (2026-12-21): additivity at a mark u of dimension 1. Blocks B1 = {b} (2 arrows b -> u) and
# B2 = {c -> d} (arrows c -> u, 2 x d -> u). Exceptionals on B1 u B2 u {u} with u-dimension 1 should be exactly the
# products of exceptionals on B1 u {u} and B2 u {u} with u-dimension 1 (each possibly the bare simple at u).
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end


def exc(n, arrows, ranges, rng):
    q = lambda x: sum(y * y for y in x) - sum(x[s] * x[h] for s, h in arrows)
    return {x for x in product(*ranges) if q(x) == 1 and dim_end(x, arrows, rng) == 1}


def main(B=6):
    rng = random.Random(29)
    # order: u=0, b=1, c=2, d=3
    full = [(1, 0), (1, 0), (2, 3), (2, 0), (3, 0), (3, 0)]
    one = [(1, 0), (1, 0)]
    two = [(2, 3), (2, 0), (3, 0), (3, 0)]
    E = exc(4, full, [[1], range(B + 1), range(B + 1), range(B + 1)], rng)
    E1 = exc(2, one, [[1], range(B + 1)], rng)
    E2 = exc(4, [(1, 2), (1, 0), (2, 0), (2, 0)], [[1], range(B + 1), range(B + 1)], rng)
    prod = {(1, x[1], y[1], y[2]) for x in E1 for y in E2}
    print('block 1 options (u, b):', sorted(E1))
    print('block 2 options (u, c, d):', sorted(E2))
    print('glued exceptionals with u = 1:', len(E), ' products:', len(prod), ' equal:', E == prod)
    assert E == prod
    print('OK')


if __name__ == '__main__':
    main()
