#!/usr/bin/env python3
"""For the E-type matrices of FPSTData/EInstances.lean, find scan words (scannable divides) with the same coloured
quiver (nodes first, then + regions, then - regions in FPC's order), up to global reversal and relabelling
respecting the node/region colouring."""
import sys, os, re, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'fpst', 'scripts'))
from scan import Scan
from qutil import isomorphism, neg

src = open(os.path.join(os.path.dirname(__file__), '..', '..', '..', '..', 'lean', 'QuiverMutation', 'FPSTData', 'EInstances.lean')).read()
mats = {}
for m in re.finditer(r'def (e\d+div\d) : Mat (\d+) := !!\[(.*?)\]', src):
    name, n, body = m.group(1), int(m.group(2)), m.group(3)
    rows = [[int(x) for x in r.split(',')] for r in body.split(';')]
    mats[name] = rows

def caps_sets(k):
    out = [[]]
    for r in range(1, k):
        for S in itertools.combinations(range(1, k), r):
            if all(b - a >= 2 for a, b in zip(S, S[1:])):
                out.append(list(S))
    return out

def search(B, nodes_count, kmax=4):
    n = len(B)
    for k in range(2, kmax + 1):
        for L in caps_sets(k):
            for R in caps_sets(k):
                for wl in range(nodes_count, nodes_count + 1):
                    for w in itertools.product(range(1, k), repeat=wl):
                        sc = Scan(k, L, list(w), R)
                        Bs, col, V = sc.ag_quiver()
                        if len(Bs) != n:
                            continue
                        c1 = ['o' if c == 'o' else 'r' for c in col]
                        c2 = ['o'] * nodes_count + ['r'] * (n - nodes_count)
                        p = isomorphism(Bs, B, c1, c2)
                        if p is not None:
                            return (k, L, list(w), R, 'same', p)
                        p = isomorphism(Bs, neg(B), c1, c2)
                        if p is not None:
                            return (k, L, list(w), R, 'neg', p)
    return None

if __name__ == '__main__':
    for name, B in mats.items():
        n = len(B)
        # nodes count: FPC order nodes first; nodes are vertices with no node neighbours... use rank info: try all
        found = None
        for nc in range(1, n):
            # nodes are an independent set at the start
            if all(B[i][j] == 0 for i in range(nc) for j in range(nc)):
                r = search(B, nc)
                if r:
                    found = (nc, r); break
        print(name, found, flush=True)
