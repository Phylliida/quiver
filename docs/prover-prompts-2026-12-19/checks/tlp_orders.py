# Totally linearly proper (TLP) orders in the sense of Neville-Thomas (spth.tex, Defs 1.8-1.23, Prop 1.18), up to
# linear wiggles (= acyclic orientations of the underlying graph K_B), approximated by mutation sequences of length <= d.
# (+)_i: all out-neighbours of i come after i and before every in-neighbour that comes after i;
# (-)_i: all in-neighbours come before i and after every out-neighbour that comes before i.
# mu_i^+: move i up just past the last out-neighbour; mu_i^-: move i down just before the first in-neighbour.
# linearly proper: every i satisfies (+)_i or (-)_i in some wiggle-equivalent order.
import itertools, sys
from functools import lru_cache
sys.setrecursionlimit(10000)
def mut(B, k):
    n = len(B); Y = [r[:] for r in B]
    for i in range(n):
        for j in range(n):
            if i == k or j == k: Y[i][j] = -B[i][j]
            else:
                a, b = B[i][k], B[k][j]
                if a > 0 and b > 0: Y[i][j] = B[i][j] + a * b
                elif a < 0 and b < 0: Y[i][j] = B[i][j] - a * b
    return Y
def tup(B): return tuple(tuple(r) for r in B)
def orient(B, O):
    pos = {v: p for p, v in enumerate(O)}; n = len(B)
    return frozenset((a, b) for a in range(n) for b in range(n) if B[a][b] != 0 and pos[a] < pos[b])
def reps(Bt, alpha):
    n = len(Bt)
    return [O for O in itertools.permutations(range(n)) if orient(Bt, O) == alpha]
def plus_ok(B, O, i):
    p = O.index(i); after = O[p+1:]; before = O[:p]
    if any(B[i][k] > 0 for k in before): return None
    seen_in = False; last = i
    for k in after:
        if B[i][k] < 0: seen_in = True
        elif B[i][k] > 0:
            if seen_in: return None
            last = k
    return last
def minus_ok(B, O, i):
    p = O.index(i); after = O[p+1:]; before = O[:p]
    if any(B[i][k] < 0 for k in after): return None
    seen_out = False; first = i
    for k in reversed(before):
        if B[i][k] > 0: seen_out = True
        elif B[i][k] < 0:
            if seen_out: return None
            first = k
    return first
def moves(Bt, alpha, i):
    B = [list(r) for r in Bt]; res = set()
    for O in reps(Bt, alpha):
        j = plus_ok(B, O, i)
        if j is not None:
            L = [v for v in O if v != i]; q = L.index(j) + 1 if j != i else O.index(i); L.insert(q, i)
            B2 = mut(B, i); res.add((tup(B2), orient(B2, L)))
        j = minus_ok(B, O, i)
        if j is not None:
            L = [v for v in O if v != i]; q = L.index(j) if j != i else O.index(i); L.insert(q, i)
            B2 = mut(B, i); res.add((tup(B2), orient(B2, L)))
    return res
def lin_proper(Bt, alpha):
    B = [list(r) for r in Bt]; R = reps(Bt, alpha)
    return all(any(plus_ok(B, O, i) is not None or minus_ok(B, O, i) is not None for O in R) for i in range(len(B)))
@lru_cache(maxsize=None)
def good(Bt, alpha, d):
    if not lin_proper(Bt, alpha): return False
    if d == 0: return True
    return all(any(good(b2, a2, d - 1) for (b2, a2) in moves(Bt, alpha, i)) for i in range(len(Bt)))
def tlp_classes(B, d):
    n = len(B); out = set()
    for O in itertools.permutations(range(n)):
        a = orient(B, O)
        if a not in out and good(tup(B), a, d): out.add(a)
    return out
def cut_classes(sigma, B):
    n = len(sigma); return {orient(B, tuple(sigma[i:] + sigma[:i])) for i in range(n)}
if __name__ == '__main__':
    d = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    names = ['l1', 'l2', 'c', 'l3']
    E = [[1, 0, -2, 0], [0, 1, -2, 0], [0, 0, 1, -2], [0, 0, 0, 1]]
    B = [[E[j][i] - E[i][j] for j in range(4)] for i in range(4)]
    for ks in [[], [2]]:
        X = [r[:] for r in B]
        for k in ks: X = mut(X, k)
        T = tlp_classes(X, d)
        cov = [s for s in itertools.permutations(range(4)) if s[0] == 0 and T <= cut_classes(list(s), X)]
        print('B=mu%s' % ks, 'd=%d' % d, 'TLP classes', len(T), 'covering cyclic orders', cov)
        for a in T: print('   ', sorted(names[x] + '<' + names[y] for x, y in a))
