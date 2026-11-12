"""Test Conjecture H on exact ball data.  For nodes X with d = D (exact, D <= Rdone-1) and every i such that mu_i
keeps no maximal entry of X: enumerate ALL geodesic words w (A acyclic, X = mu_w A, |w| = D) and check the profile
condition for each (strong H) and for at least one (weak H).  usage: hball.py n D dumpfiles..."""
import sys
from collections import Counter
sys.path.insert(0, __import__('os').path.dirname(__file__))
from load import load, mutate, Mx, acyclic_on
n = int(sys.argv[1]); D = int(sys.argv[2]); paths = sys.argv[3:]
V = list(range(n)); cnt = Counter(); ex = {}


def note(k, v):
    cnt[k] += 1
    if k not in ex:
        ex[k] = v


memo = {}


def dist_le(B, r, last=-1):
    if acyclic_on(B, V):
        return True
    if r == 0:
        return False
    return any(x != last and dist_le(mutate(B, x), r - 1, x) for x in V)


def geo_words(X, d):
    """all (w, quivers) with X = mu_w A, A acyclic, |w| = d; returned as list of reversed paths"""
    if d == 0:
        return [[]] if acyclic_on(X, V) else []
    out = []
    for x in V:
        Y = mutate(X, x)
        if dist_le(Y, d - 1):
            for tail in geo_words(Y, d - 1):
                out.append(tail + [x])   # word read from A: tail then x
    return out


def keeps(Z, Y):
    m = Mx(Z)
    return any(abs(Z[p][q]) == m and abs(Y[p][q]) >= m for p in V for q in V if p < q)


for (path, seed, Rdone, d, X, nd) in load(paths, n, maxd=D):
    if d != D or d > Rdone - 1:
        continue
    cnt['nodes'] += 1
    bad = [i for i in V if not keeps(X, mutate(X, i))]
    if not bad:
        continue
    words = geo_words(X, D)
    cnt['geodesic words'] += len(words)
    for i in bad:
        cnt['nonkeep moves'] += 1
        cnt['nonkeep nd=%d' % (nd[i] - d)] += 1
        oks = []
        for w in words:
            if w[-1] == i:
                oks.append(True)   # i closer via this word (empty profile)
                continue
            # rebuild quivers from A
            A = X
            for x in reversed(w):
                A = mutate(A, x)
            Qs = [A]
            for x in w:
                Qs.append(mutate(Qs[-1], x))
            if i not in w:
                oks.append(False); continue
            t = max(s for s in range(D) if w[s] == i)
            prof = [abs(Qs[s][i][w[s]]) for s in range(t + 1, D)]
            oks.append(all(x <= 1 for x in prof) and sum(1 for x in prof if x == 1) <= 1)
        if not all(oks):
            note('strong H fail (some geodesic word violates)', (X, i, words[:3]))
        if not any(oks):
            note('weak H FAIL (no geodesic word explains)', (X, i))
for k in sorted(cnt):
    print(k, cnt[k], ex.get(k, '') if 'fail' in k.lower() else '')
