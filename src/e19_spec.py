"""spectral necessary condition for mutation-acyclicity: some linear order sigma has charpoly(c'(sigma)) equal to the Coxeter polynomial
of a connected acyclic quiver. (tr Phi_0 = -n + sum w^2 + nonneg terms, so sum w^2 <= n + tr Phi: finite table.)"""
import sys, itertools
sys.path.insert(0, 'src')
from e19_axis import *

def acyclic_table(n, bound):
    """dict: Coxeter polynomial (tuple, highest first) -> set of reflection classes of connected acyclic quivers with sum w^2 <= bound."""
    m = n*(n-1)//2; tab = {}
    wmax = int(bound**0.5)
    def rec(pre, left):
        if len(pre) == m:
            B = mat_from_tuple(pre, n)
            seen = {0}; st = [0]
            while st:
                i = st.pop()
                for j in range(n):
                    if B[i][j] and j not in seen: seen.add(j); st.append(j)
            if len(seen) < n: return
            U = companion(B, list(range(n)))
            tab.setdefault(tuple(charpoly(coxeter(U))), set()).add(refl_class(B))
            return
        for w in range(0, wmax+1):
            if w*w > left: break
            rec(pre + (w,), left - w*w)
    rec((), bound)
    return tab

def spec_candidates(B, tab, bound):
    """-> dict order -> set of acyclic classes with the same Coxeter polynomial; raises if the table is too small for some order."""
    n = len(B); out = {}
    for o in itertools.permutations(range(n)):
        U = companion(B, list(o)); cp = tuple(charpoly(coxeter(U)))
        if n - cp[1] > bound: raise RuntimeError('table too small: need bound %d' % (n - cp[1]))
        if cp in tab: out[o] = tab[cp]
    return out

if __name__ == '__main__':
    n = 4; bound = int(sys.argv[1]); tab = acyclic_table(n, bound)
    print('table: polys', len(tab), 'classes', len(set().union(*tab.values())))
    unk = [(-2, -2, 0, -1, 2, -2), (-2, -2, 1, -1, 2, -2), (-2, -2, 1, 0, -2, 1), (-2, -2, 1, 0, -2, 2), (-2, -1, 0, -1, 2, -2), (-2, -1, 0, 1, -2, 2), (-2, -1, 1, -1, 1, -2), (-2, -1, 1, 0, -2, 1), (-2, -1, 1, 0, -2, 2), (-2, -1, 1, 0, 0, -2), (-2, -1, 1, 1, -2, 2), (-2, -1, 2, -2, -1, -2), (-2, -1, 2, -1, 0, -2), (-2, -1, 2, 0, -1, -2), (-2, 0, 0, -1, 1, -2), (-2, 0, 1, -2, 1, -2), (-2, 0, 1, -1, 0, -2), (-2, 0, 2, -2, 0, -2), (-2, 0, 2, 1, -1, -1)]
    for q in unk:
        c = spec_candidates(mat_from_tuple(q, n), tab, bound)
        cls = set().union(*c.values()) if c else set()
        print(q, 'orders with acyclic-matching charpoly:', len(c), 'candidate classes:', sorted(cls)[:6])
