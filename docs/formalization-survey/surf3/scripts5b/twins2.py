"""SURF5b experiment: min non-decomposable quivers with exact twins (orders <= 7). Parallel."""
import sys, itertools, pickle
from multiprocessing import Pool
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/formalization-survey/surf3/scripts4')
from certlib import find_fibsys
from qlib import canon, conn, tri_ok

def dec(M): return find_fibsys(M) is not None
def sub(M, keep): return tuple(tuple(M[i][j] for j in keep) for i in keep)
def ext(R, col):
    n = len(R)
    return tuple(tuple(R[i]) + (col[i],) for i in range(n)) + (tuple(-c for c in col) + (0,),)

def exts(R):
    n = len(R) + 1; out = set()
    for col in itertools.product(range(-2, 3), repeat=n - 1):
        if not any(col): continue
        if any(not tri_ok(R[a][b], col[b], -col[a]) for a in range(n-1) for b in range(a+1, n-1)): continue
        M = ext(R, col)
        C = canon(M)[0]
        if C in out: continue
        if dec(M): out.add(C)
    return out

def twin_test(Q):
    res = []
    n = len(Q)
    for u in range(n):
        col = [Q[i][u] for i in range(n)]
        # new vertex = twin of u: row equal to row of u
        S = ext(Q, [Q[i][u] for i in range(n)])
        if dec(S): continue
        ok = True
        for x in range(n + 1):
            keep = [i for i in range(n + 1) if i != x]
            if not dec(sub(S, keep)): ok = False; break
        if ok: res.append(S)
    return res

if __name__ == '__main__':
    maxn = int(sys.argv[1])
    levels = {1: {((0,),)}}
    with Pool(60) as pool:
        for n in range(2, maxn + 1):
            out = set()
            for s in pool.imap_unordered(exts, list(levels[n - 1]), chunksize=4): out |= s
            levels[n] = out
            print('dec', n, len(out), flush=True)
        pickle.dump(levels, open(f'/home/bepis/math/quiver-mutation/docs/formalization-survey/surf3/scripts5b/dec_{maxn}.pkl', 'wb'))
        for n in range(3, maxn + 1):
            Qs = [Q for Q in levels[n] if conn(Q)]
            found = []
            for r in pool.imap_unordered(twin_test, Qs, chunksize=4): found += r
            print('twin-minnondec order', n + 1, len(found), flush=True)
            for S in found[:5]: print(S, flush=True)
