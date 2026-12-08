#!/usr/bin/env python3
"""QH braid words: beta(Lissajous), beta(wiring), and certificates for K(b): A(0,b) == A(1,b) in the positive
braid monoid (commutations + braid moves), found by BFS over words (canonical forms modulo commutation)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import deque


def P(q, b):
    return [l for l in range(1, b) if l % 2 == q % 2]


def A(p, n, b):
    out = []
    for t in range(n):
        out += P(p + t, b)
    return out


def liss_scan(a, b, c):
    """Lissajous(a,b;c) as scan divide (k=b strands): L = P_c, columns j: P_{c+1+j}, R = P_{c+a}."""
    L = P(c, b); w = []
    for j in range(a - 1):
        w += P(c + 1 + j, b)
    R = P(c + a, b)
    return b, L, w, R


def wiring_scan(a, b, c):
    w = []
    for j in range(a):
        w += P(c + 1 + j, b)
    return b, [], w, []


def beta_scan(k, L, w, R):
    return list(L) + list(w) + list(R) + list(reversed(w))


def foata(word):
    """Cartier-Foata normal form modulo commutation of letters with |i-j|>=2 (canonical representative)."""
    word = list(word); out = []
    while word:
        # letters that can move to the front: no earlier letter adjacent/equal
        layer = []
        rest = []
        blocked = set()
        for x in word:
            if x not in blocked and all(abs(x - y) >= 2 for y in layer):
                ok = True
                for y in rest:
                    if abs(x - y) <= 1:
                        ok = False; break
                if ok:
                    layer.append(x); continue
            rest.append(x)
        layer.sort(); out.append(tuple(layer)); word = rest
    return tuple(out)


def flat(nf):
    return [x for layer in nf for x in layer]


def braid_neighbours(word):
    """Words obtained by one braid move: x B1 y B2 x -> B1 y x y B2 where |x-y| = 1 and B1, B2 commute with x
    (B1 y B2 are the letters strictly between two consecutive non-commuting-with-x letters ... see code)."""
    n = len(word); res = []
    for s in range(n):
        x = word[s]
        t = next((r for r in range(s + 1, n) if abs(word[r] - x) <= 1), None)
        if t is None or word[t] == x:
            continue
        y = word[t]
        u = next((r for r in range(t + 1, n) if abs(word[r] - x) <= 1), None)
        if u is None or word[u] != x:
            continue
        new = word[:s] + word[s + 1:t] + [y, x, y] + word[t + 1:u] + word[u + 1:]
        res.append(new)
    return res


def find_path(w1, w2, maxn=200000):
    s, t = foata(w1), foata(w2)
    if s == t:
        return []
    prev = {s: None}; dq = deque([s])
    while dq:
        u = dq.popleft()
        for v in braid_neighbours(flat(u)):
            fv = foata(v)
            if fv not in prev:
                prev[fv] = u
                if fv == t:
                    path = [fv]
                    while prev[path[-1]] is not None:
                        path.append(prev[path[-1]])
                    return list(reversed(path))
                dq.append(fv)
                if len(prev) > maxn:
                    return None
    return None


if __name__ == '__main__':
    for a in range(2, 9):
        for b in range(2, 7):
            for c in (0, 1):
                k, L, w, R = liss_scan(a, b, c)
                beta = beta_scan(k, L, w, R)
                target = A(c, 2 * a, b)
                assert foata(beta) == foata(target), (a, b, c)
    print('beta(Liss(a,b;c)) == (P_c P_{c+1})^a modulo commutation: OK (a<=8, b<=6)')
    for b in range(2, int(sys.argv[1]) if len(sys.argv) > 1 else 7):
        path = find_path(A(0, b, b), A(1, b, b))
        print('K(%d):' % b, 'path length', None if path is None else len(path) - 1)
