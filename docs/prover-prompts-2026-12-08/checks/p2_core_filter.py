"""Coordinator check (NOT a proof): scan-form cores L·W·R·rev(W) (L, R commuting cap sets, every index 1..n-1 used at
least twice) with mu = len - n + 1 <= MU, filtered by component count and the Alexander polynomial (reduced Burau,
exact evaluation at t = 2 and t = 3, equal up to a common unit ±t^k) against A_mu, D_mu (mu >= 4), E6 (mu = 6).
Reports counts of words, of rotation+commutation classes and of positive cyclic (rotation+Artin) classes."""
import sys, itertools
from fractions import Fraction
from collections import deque, defaultdict
MU = int(sys.argv[1]) if len(sys.argv) > 1 else 6
def burau_det(word, n, t):
    m = n - 1
    if m == 0: return 1
    M = [[int(i == j) for j in range(m)] for i in range(m)]
    for g in word:
        i = g - 1
        S = [[int(a == b) for b in range(m)] for a in range(m)]
        S[i] = [0] * m
        if i - 1 >= 0: S[i][i - 1] = t
        S[i][i] = -t
        if i + 1 < m: S[i][i + 1] = 1
        M = [[sum(M[a][c] * S[c][b] for c in range(m)) for b in range(m)] for a in range(m)]
    A = [[Fraction(int(a == b) - M[a][b]) for b in range(m)] for a in range(m)]
    det = Fraction(1)
    for c in range(m):
        p = next((r for r in range(c, m) if A[r][c] != 0), None)
        if p is None: return 0
        if p != c: A[c], A[p] = A[p], A[c]; det = -det
        det *= A[c][c]
        for r in range(c + 1, m):
            f = A[r][c] / A[c][c]
            A[r] = [A[r][k] - f * A[c][k] for k in range(m)]
    return int(det)
def alex(word, n, t):
    d = burau_det(word, n, t); s = sum(t ** k for k in range(n))
    return Fraction(d, s)
def comps(word, n):
    p = list(range(n))
    for g in word: p[g - 1], p[g] = p[g], p[g - 1]
    perm = {p[i]: i for i in range(n)}; seen = set(); c = 0
    for i in range(n):
        if i not in seen:
            c += 1; j = i
            while j not in seen: seen.add(j); j = perm[j]
    return c
targets = {}
for mu in range(1, MU + 1):
    targets[('A', mu)] = ((1,) * (mu + 1), 2)
    if mu >= 4: targets[('D', mu)] = ((1, 2) * 3 + (1,) * (mu - 4), 3)
targets[('E', 6)] = ((1, 2) * 4, 3)
tdata = {k: (comps(w, n), alex(w, n, 2), alex(w, n, 3), sum(1 for _ in w) - n + 1) for k, (w, n) in targets.items()}
assert all(tdata[k][3] == k[1] for k in tdata)
def unit_match(a2, a3, b2, b3):
    if b2 == 0 or b3 == 0: return a2 == 0 and a3 == 0 and b2 == 0 and b3 == 0
    if a2 == 0 or a3 == 0: return False
    r2, r3 = a2 / b2, a3 / b3
    for k in range(-30, 31):
        for s in (1, -1):
            if r2 == s * Fraction(2) ** k and r3 == s * Fraction(3) ** k: return True
    return False
def capsets(n):
    gens = range(1, n)
    out = []
    for r in range(0, n):
        for S in itertools.combinations(gens, r):
            if all(b - a >= 2 for a, b in zip(S, S[1:])): out.append(S)
    return out
def nbrs(w, artin):
    out = set(); n = len(w)
    out.add(w[1:] + w[:1]); out.add(w[-1:] + w[:-1])
    for i in range(n - 1):
        a, b = w[i], w[i + 1]
        if abs(a - b) >= 2: out.add(w[:i] + (b, a) + w[i + 2:])
    if artin:
        for i in range(n - 2):
            a, b, c = w[i], w[i + 1], w[i + 2]
            if a == c and abs(a - b) == 1: out.add(w[:i] + (b, a, b) + w[i + 3:])
    return out
def canon(w, artin, cap=200000):
    seen = {w}; dq = deque([w])
    while dq:
        for y in nbrs(dq.popleft(), artin):
            if y not in seen:
                seen.add(y); dq.append(y)
                if len(seen) > cap: return None
    return min(seen)
res = defaultdict(set); triples = defaultdict(int)
for mu in range(1, MU + 1):
    for n in range(2, mu + 2):
        total = mu + n - 1; caps = capsets(n)
        for L in caps:
            for R in caps:
                rem = total - len(L) - len(R)
                if rem < 0 or rem % 2: continue
                for W in itertools.product(range(1, n), repeat=rem // 2):
                    word = tuple(L) + W + tuple(R) + W[::-1]
                    if any(word.count(g) < 2 for g in range(1, n)): continue
                    c = comps(word, n)
                    cand = [k for k, v in tdata.items() if k[1] == mu and v[0] == c]
                    if not cand: continue
                    a2, a3 = alex(word, n, 2), alex(word, n, 3)
                    for k in cand:
                        if unit_match(a2, a3, tdata[k][1], tdata[k][2]):
                            triples[(k, n)] += 1; res[(k, n)].add(word)
rotc = defaultdict(set)
for key, words in res.items():
    for w in words: rotc[key[0][1]].add(min(w[c:] + w[:c] for c in range(len(w))))
print('rotation-only classes per mu:', {m: len(v) for m, v in sorted(rotc.items())}, flush=True)
import os
if os.environ.get('ROTONLY'): sys.exit(0)
print(f'scan-form cores with mu <= {MU} passing the component + Alexander filter:')
for key in sorted(res, key=lambda x: (x[0][1], x[0][0], x[1])):
    words = res[key]
    comm = {canon(w, False) for w in words}
    art = {canon(w, True) for w in words}
    print(f'  {key[0][0]}_{key[0][1]:<2} n={key[1]}: {triples[key]:6} (L,W,R) triples, {len(words):6} words, '
          f'{len(comm):5} rot+comm classes, {len(art):4} positive cyclic classes{" (some capped)" if None in art else ""}', flush=True)
