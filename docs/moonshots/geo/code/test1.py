"""Test lemma candidates on ballinfo dumps.  usage: test1.py n dumpfiles..."""
import sys, itertools
from collections import Counter
from load import load, mutate, Mx, acyclic_on

n = int(sys.argv[1])
paths = sys.argv[2:]
cnt = Counter()
ex = {}


def note(key, B, d, extra=''):
    cnt[key] += 1
    if key not in ex:
        ex[key] = (B, d, extra)


for (path, seed, Rdone, d, B, nd) in load(paths, n):
    if d == 0 or d > Rdone - 1:
        continue
    cnt['nodes'] += 1
    m = Mx(B)
    C = [k for k in range(n) if nd[k] == d - 1]
    S = [k for k in range(n) if nd[k] == d]
    A = [k for k in range(n) if nd[k] == d + 1]
    K = C + S
    cnt['|C|=%d' % len(C)] += 1
    cnt['|S|=%d' % len(S)] += 1
    # T1 SK1
    if not acyclic_on(B, A):
        note('SK1 fail', B, d)
    # T2 V - C acyclic
    if not acyclic_on(B, [v for v in range(n) if v not in C]):
        note('V-C cyclic', B, d)
    # T4 closer set pairwise non-adjacent
    if any(B[a][b] != 0 for a, b in itertools.combinations(C, 2)):
        note('C adjacent pair', B, d)
    if any(B[a][b] != 0 for a, b in itertools.combinations(K, 2)):
        note('K adjacent pair', B, d)
    # T5 every oriented 3-cycle contains exactly one closer vertex / >=1 K vertex
    for a, b, c in itertools.combinations(range(n), 3):
        if (B[a][b] > 0 and B[b][c] > 0 and B[c][a] > 0) or (B[a][b] < 0 and B[b][c] < 0 and B[c][a] < 0):
            nc = sum(1 for v in (a, b, c) if v in C)
            nk = sum(1 for v in (a, b, c) if v in K)
            note('3cyc #C=%d' % nc, B, d)
            note('3cyc #K=%d' % nk, B, d)
    # T6 M-lowering moves classification
    for k in range(n):
        Y = mutate(B, k)
        if Mx(Y) < m:
            typ = 'closer' if nd[k] == d - 1 else ('same' if nd[k] == d else 'AWAY')
            note('Mlower ' + typ, B, d, 'k=%d' % k)
        elif Mx(Y) == m:
            typ = 'closer' if nd[k] == d - 1 else ('same' if nd[k] == d else 'away')
            note('Mequal ' + typ, B, d, 'k=%d' % k)
    # T7: is Z - {c} acyclic for some closer c
    if not any(acyclic_on(B, [v for v in range(n) if v != c]) for c in C):
        note('no closer c with Z-c acyclic', B, d)
    if not acyclic_on(B, [v for v in range(n) if v not in K]):
        note('V-K cyclic', B, d)

for k in sorted(cnt):
    print(k, cnt[k], ('  e.g. ' + str(ex[k]) if k in ex and k not in ('nodes',) else ''))
