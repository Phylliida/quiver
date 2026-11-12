"""Is the chordless GF(2) cycle basis of select_lib.chordless_cycle_basis a Z-basis of H_1(G;Z)?
FN Thm 2.16 (LP construction) assumes the cycles span H_1(G;Z). We compute |det| of the basis in coordinates of the
fundamental cycles of a spanning tree (coefficient of each non-tree edge). |det| = index of the sublattice.
Usage: python a3_cyclebasis.py trials seed
"""
import sys, random, json
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/select/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/audit2/code')
import select_lib as SL
from alib2 import det_frac, is_connected

def index_of_basis(B, cycles):
    n = len(B)
    # spanning tree by DFS from 0
    par = {0: None}; st = [0]; tree = set()
    while st:
        x = st.pop()
        for y in range(n):
            if B[x][y] and y not in par: par[y] = x; tree.add(frozenset((x, y))); st.append(y)
    nontree = [(a, b) for a in range(n) for b in range(a + 1, n) if B[a][b] and frozenset((a, b)) not in tree]
    idx = {e: i for i, e in enumerate(nontree)}
    M = []
    for cyc in cycles:
        row = [0] * len(nontree); k = len(cyc)
        for i in range(k):
            a, b = cyc[i], cyc[(i + 1) % k]
            if (a, b) in idx: row[idx[(a, b)]] += 1
            elif (b, a) in idx: row[idx[(b, a)]] -= 1
        M.append(row)
    if len(M) != len(nontree): return None, len(M), len(nontree)
    return abs(det_frac(M)), len(M), len(nontree)

if __name__ == '__main__':
    trials, seed = int(sys.argv[1]), int(sys.argv[2]); rnd = random.Random(seed); NLO, NHI = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (5, 12)
    hist = {}; ex = []
    for t in range(trials):
        n = rnd.randint(NLO, NHI); p = rnd.choice([0.3, 0.45, 0.6, 0.8, 0.95])
        while True:
            B = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    if rnd.random() < p: v = rnd.choice([1, -1, 2]); B[i][j] = v; B[j][i] = -v
            if is_connected(B): break
        cyc = SL.chordless_cycle_basis(B)
        d, m, r = index_of_basis(B, cyc)
        key = str(d); hist[key] = hist.get(key, 0) + 1
        if d is not None and d != 1 and len(ex) < 3:
            ex.append(dict(n=n, u=[B[i][j] for i in range(n) for j in range(i + 1, n)], det=str(d), cycles=cyc))
    print(json.dumps(hist))
    for e in ex: print('EXAMPLE', json.dumps(e))
