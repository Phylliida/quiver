"""SURF5b experiment: minimal non-decomposable quivers with twins (orders <= 7)."""
import sys, itertools, pickle
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/formalization-survey/surf3/scripts4')
from certlib import find_fibsys
from qlib import canon, conn, tri_ok

def dec(M):
    return find_fibsys(M) is not None

def sub(M, keep):
    return tuple(tuple(M[i][j] for j in keep) for i in keep)

def ext(R, col):
    n = len(R)
    return tuple(tuple(R[i]) + (col[i],) for i in range(n)) + (tuple(-c for c in col) + (0,),)

def gen_dec(maxn):
    levels = {1: {((0,),)}}
    for n in range(2, maxn + 1):
        out = set()
        for R in levels[n - 1]:
            for col in itertools.product(range(-2, 3), repeat=n - 1):
                if not any(col): continue
                ok = True
                for a in range(n - 1):
                    for b in range(a + 1, n - 1):
                        if not tri_ok(R[a][b], col[b], -col[a]): ok = False
                if not ok: continue
                M = ext(R, col)
                C = canon(M)[0]
                if C in out: continue
                if dec(M): out.add(C)
        levels[n] = out
        print(n, len(out), flush=True)
    return levels

if __name__ == '__main__':
    maxn = int(sys.argv[1])
    levels = gen_dec(maxn)
    pickle.dump(levels, open(f'dec_{maxn}.pkl', 'wb'))
