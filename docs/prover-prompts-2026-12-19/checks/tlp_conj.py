# Test: TLP classes (depth-d approximation) == tearings of the cyclic orderings in which every vertex is proper
# (FN right-turn condition, no wiggles) and whose chordless cycles have the totally proper winding numbers.
import itertools, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, tup, orient, tlp_classes, cut_classes, good
def proper_cyclic(B, sigma):
    n = len(B)
    for i in range(n):
        p = sigma.index(i); lin = sigma[p+1:] + sigma[:p]   # cyclic shift starting right after i
        # i is proper: exists a cut where in-neighbours precede i and out-neighbours follow i:
        # equivalently, going around from i, all out-neighbours come before all in-neighbours.
        seen_in = False; ok = True
        for k in lin:
            if B[i][k] < 0: seen_in = True
            elif B[i][k] > 0 and seen_in: ok = False; break
        if not ok: return False
    return True
def chordless_cycles(B):
    n = len(B); adj = {i: {j for j in range(n) if B[i][j] != 0} for i in range(n)}; out = []
    for L in range(3, n + 1):
        for cyc in itertools.permutations(range(n), L):
            if cyc[0] != min(cyc) or cyc[1] > cyc[-1]: continue
            if not all(cyc[(t+1) % L] in adj[cyc[t]] for t in range(L)): continue
            if any(cyc[b] in adj[cyc[a]] for a in range(L) for b in range(L) if (b - a) % L not in (1, L - 1) and a != b): continue
            out.append(cyc)
    return out
def wind(B, sigma, cyc):
    # winding number of the cycle cyc (traversed in its order) w.r.t. cyclic order sigma: count steps that go 'down'
    # in a linear cut, minus the number of edges traversed against their arrow (FN Def 2.10 style via periods)
    pos = {v: p for p, v in enumerate(sigma)}; L = len(cyc); w = 0
    for t in range(L):
        a, b = cyc[t], cyc[(t+1) % L]
        k = 0 if pos[a] < pos[b] else 1           # arrow-free 'backward step' indicator along traversal
        w += k
    back = sum(1 for t in range(L) if B[cyc[t]][cyc[(t+1) % L]] < 0)
    return w - back
def tp_windings_ok(B, sigma):
    for cyc in chordless_cycles(B):
        L = len(cyc); s = [B[cyc[t]][cyc[(t+1) % L]] > 0 for t in range(L)]
        target = 1 if all(s) else (-1 if not any(s) else 0)
        # with our convention a forward-oriented cycle has wind 1, backward -1 (after subtracting backward arrows)
        if wind(B, sigma, cyc) - (0 if all(s) or not any(s) else 0) != target and not (not any(s) and wind(B, sigma, cyc) == 1 - L + L - 1):
            return False
    return True
def predicted(B):
    n = len(B); out = set()
    for s in itertools.permutations(range(n)):
        if s[0] != 0: continue
        if proper_cyclic(B, list(s)): out |= cut_classes(list(s), B)
    return out
if __name__ == '__main__':
    d = int(sys.argv[1])
    tests = {}
    E = [[1, 0, -2, 0], [0, 1, -2, 0], [0, 0, 1, -2], [0, 0, 0, 1]]
    S = [[E[j][i] - E[i][j] for j in range(4)] for i in range(4)]
    tests['star'] = S; tests['mu_c star'] = mut(S, 2); tests['mu_l3 mu_c star'] = mut(mut(S, 2), 3)
    E5 = [[1, 0, 0, -2, 0], [0, 1, 0, -2, 0], [0, 0, 1, -2, 0], [0, 0, 0, 1, -2], [0, 0, 0, 0, 1]]
    tests['star3in'] = [[E5[j][i] - E5[i][j] for j in range(5)] for i in range(5)]
    for name, B in tests.items():
        if len(B) == 5 and d > 4: continue
        T = tlp_classes(B, d); P = predicted(B)
        print(name, 'TLP', len(T), 'tearings of proper cyclic orders', len(P), 'equal' if T == P else ('T<P' if T < P else ('T>P' if T > P else 'differ')))
