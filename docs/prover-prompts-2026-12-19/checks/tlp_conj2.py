# Conjecture T': TLP classes = tearings of cyclic orderings that are vertex-proper AND have the totally proper
# winding numbers on every chordless cycle (FN Cor 14.10: 1 along an oriented cycle, -1 against, 0 otherwise).
import itertools, sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, tlp_classes, good, cut_classes
from tlp_conj import proper_cyclic, chordless_cycles
def wind(B, sigma, cyc):
    pos = {v: p for p, v in enumerate(sigma)}; L = len(cyc)
    wraps = sum(1 for t in range(L) if pos[cyc[(t+1) % L]] < pos[cyc[t]])
    ell = sum(1 for t in range(L) if B[cyc[t]][cyc[(t+1) % L]] < 0)
    return wraps - ell
def tp_ok(B, sigma):
    for cyc in chordless_cycles(B):
        L = len(cyc); s = [B[cyc[t]][cyc[(t+1) % L]] > 0 for t in range(L)]
        target = 1 if all(s) else (-1 if not any(s) else 0)
        if wind(B, sigma, cyc) != target: return False
    return True
def predicted2(B):
    n = len(B); out = set()
    for s in itertools.permutations(range(n)):
        if s[0] != 0: continue
        if proper_cyclic(B, list(s)) and tp_ok(B, list(s)): out |= cut_classes(list(s), B)
    return out
if __name__ == '__main__':
    mism = [[[0, 0, -2, 0], [0, 0, 2, -1], [2, -2, 0, 0], [0, 1, 0, 0]], [[0, -2, 0, -1], [2, 0, 0, 0], [0, 0, 0, -1], [1, 0, 1, 0]],
            [[0, 0, -2, 1], [0, 0, 0, 1], [2, 0, 0, -4], [-1, -1, 4, 0]], [[0, -2, -3, 4], [2, 0, 0, 0], [3, 0, 0, -1], [-4, 0, 1, 0]],
            [[0, -3, 2, 0], [3, 0, 0, 0], [-2, 0, 0, 3], [0, 0, -3, 0]], [[0, 3, -1, 0], [-3, 0, 0, 3], [1, 0, 0, 0], [0, -3, 0, 0]],
            [[0, 0, 0, 1], [0, 0, 2, 3], [0, -2, 0, 0], [-1, -3, 0, 0]], [[0, 6, -2, -1], [-6, 0, 3, 0], [2, -3, 0, 0], [1, 0, 0, 0]],
            [[0, 1, 0, 2], [-1, 0, 1, 0], [0, -1, 0, 3], [-2, 0, -3, 0]]]
    d = int(sys.argv[1])
    for B in mism:
        good.cache_clear(); T = tlp_classes(B, d); P = predicted2(B)
        print(len(T), len(P), 'equal' if T == P else ('T<P' if T < P else ('T>P' if T > P else 'differ')))
