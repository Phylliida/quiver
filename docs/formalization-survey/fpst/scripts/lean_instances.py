#!/usr/bin/env python3
"""Generate Lean instance certificates (explicit mutation sequences + relabellings) for FPSTData/Instances.lean.

For a quiver B (catalogue) and a target T, find ks and a permutation pi with mutateSeq ks B = relabel pi T exactly
(Lean conventions: relabel pi T = T.submatrix pi pi, i.e. (relabel pi T)[i][j] = T[pi i][pi j]).
Method: the decider's mutation path to an acyclic quiver, then breadth-first search over sink/source reflections
until the orientation is isomorphic to T; pi from the isomorphism.  Everything is re-checked exactly.
"""
import json, os, sys, itertools
from collections import deque
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qutil import mutate, mutate_seq, relabel, isomorphism, neg, is_acyclic

ROOT = '/home/bepis/math/quiver-mutation'
sys.path.insert(0, ROOT)
DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')


def dynE(n):
    B = [[0] * n for _ in range(n)]
    for i in range(n - 2):
        B[i][i + 1] = 1; B[i + 1][i] = -1
    B[n - 4][n - 1] = 1; B[n - 1][n - 4] = -1
    return B


def dynA(n):
    B = [[0] * n for _ in range(n)]
    for i in range(n - 1):
        B[i][i + 1] = 1; B[i + 1][i] = -1
    return B


def dynD(n):
    B = [[0] * n for _ in range(n)]
    for i in range(n - 2):
        B[i][i + 1] = 1; B[i + 1][i] = -1
    B[n - 3][n - 1] = 1; B[n - 1][n - 3] = -1
    return B


def is_sink_or_source(B, k):
    return all(x >= 0 for x in B[k]) or all(x <= 0 for x in B[k])


def to_target(B, T, max_states=200000):
    """ks, pi with mutate_seq(B, ks) == relabel(T, pi), or None."""
    import mutation_acyclic as ma
    r = ma.decide(B)
    if r.answer != 'YES':
        return None
    c = r.certificate
    if c['kind'] == 'mutation-path':
        path = list(c['path'])
    elif 'path' in c:
        path = list(c['path'])
    elif is_acyclic(B)[0]:
        path = []
    else:
        return None
    A = mutate_seq(B, path)
    assert is_acyclic(A)[0]
    # BFS over reflections
    start = tuple(map(tuple, A))
    seen = {start: []}
    dq = deque([start])
    while dq:
        M = dq.popleft()
        Ml = [list(r) for r in M]
        p = isomorphism(T, Ml)    # Ml[i][j] == T[p[i]][p[j]]
        if p is not None:
            ks = path + seen[M]
            assert mutate_seq(B, ks) == relabel(T, p)
            return ks, p
        if len(seen) > max_states:
            break
        for k in range(len(Ml)):
            if is_sink_or_source(Ml, k):
                N = tuple(map(tuple, mutate(Ml, k)))
                if N not in seen:
                    seen[N] = seen[M] + [k]
                    dq.append(N)
    return None


def perm_to_swaps(p):
    """Write the permutation i -> p[i] as a product of swaps s_1 * s_2 * ... * s_r (composition right to left:
    (s_1 * s_2)(i) = s_1(s_2(i))), returned as a list of pairs."""
    n = len(p); cur = list(range(n)); swaps = []
    # we want P = s_1 * ... * s_r with P(i) = p[i]; build by selection sort on the inverse
    target = list(p)
    # apply swaps on the right: P * s = (i -> P(s(i)))
    P = list(range(n))
    for i in range(n):
        if P[i] != target[i]:
            j = P.index(target[i])
            # right-multiply by swap(i, j): new P(i) = P(j)
            P[i], P[j] = P[j], P[i]
            swaps.append((i, j))
    assert P == target
    return swaps


def lean_mat(B):
    return '!![' + '; '.join(', '.join(str(x) for x in r) for r in B) + ']'


def lean_perm(p):
    sw = perm_to_swaps(p)
    if not sw:
        return '1'
    return ' * '.join('Equiv.swap %d %d' % (a, b) for a, b in sw)


if __name__ == '__main__':
    cat = json.load(open(os.path.join(DATA, 'catalogue.json')))
    Q = cat['quivers']
    out = {}
    for name, q in Q.items():
        s = q['sing']
        if s and s[0] == 'E':
            n = s[1]
            r = to_target(q['B'], dynE(n))
            out[name] = dict(n=n, B=q['B'], ks=r[0] if r else None, pi=r[1] if r else None, target='dynE %d' % n)
            print(name, n, 'found' if r else 'NONE', r)
    json.dump(out, open(os.path.join(DATA, 'lean_instances_E.json'), 'w'), indent=0)
