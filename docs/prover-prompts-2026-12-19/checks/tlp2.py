# TLP with lookahead (literal reading of NT Def 1.23 + the definition of a linearly proper mutation sequence):
# for EVERY index sequence s (length <= d) there EXISTS a realization by proper mutations and wiggles
# (each mutated index satisfies (+) or (-) in some wiggle-equivalent order) whose final matrix is linearly proper.
import itertools, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, tup, orient, moves, lin_proper, cut_classes
from functools import lru_cache
@lru_cache(maxsize=None)
def mv(Bt, alpha, i): return frozenset(moves(Bt, alpha, i))
@lru_cache(maxsize=None)
def lp(Bt, alpha): return lin_proper(Bt, alpha)
def tlp2(B, alpha, d):
    n = len(B); start = (tup(B), alpha)
    if not lp(*start): return False
    for L in range(1, d + 1):
        for seq in itertools.product(range(n), repeat=L):
            fr = {start}
            for i in seq:
                fr = {s2 for s in fr for s2 in mv(s[0], s[1], i)}
                if not fr: return False
            if not any(lp(*s) for s in fr): return False
    return True
def tlp2_classes(B, d):
    n = len(B); out = set(); seen = set()
    for O in itertools.permutations(range(n)):
        a = orient(B, O)
        if a in seen: continue
        seen.add(a)
        if tlp2(B, a, d): out.add(a)
    return out
if __name__ == '__main__':
    sys.path.insert(0, '.')
    from tlp_conj import predicted
    from tlp_conj2 import predicted2
    d = int(sys.argv[1])
    E = [[1, 0, -2, 0], [0, 1, -2, 0], [0, 0, 1, -2], [0, 0, 0, 1]]
    S = [[E[j][i] - E[i][j] for j in range(4)] for i in range(4)]
    tests = [S, mut(S, 2), [[0, 0, -2, 0], [0, 0, 2, -1], [2, -2, 0, 0], [0, 1, 0, 0]], [[0, -2, 0, -1], [2, 0, 0, 0], [0, 0, 0, -1], [1, 0, 1, 0]],
             [[0, 0, -2, 1], [0, 0, 0, 1], [2, 0, 0, -4], [-1, -1, 4, 0]], [[0, 6, -2, -1], [-6, 0, 3, 0], [2, -3, 0, 0], [1, 0, 0, 0]],
             [[0, 1, 0, 2], [-1, 0, 1, 0], [0, -1, 0, 3], [-2, 0, -3, 0]]]
    for B in tests:
        T = tlp2_classes(B, d); P = predicted(B); P2 = predicted2(B)
        rel = lambda X, Y: 'eq' if X == Y else ('<' if X < Y else ('>' if X > Y else 'differ'))
        print('TLP2', len(T), '| vs proper-tearings', len(P), rel(T, P), '| vs proper+winding', len(P2), rel(T, P2))
