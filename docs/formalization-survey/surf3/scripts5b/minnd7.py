"""SURF5b: all minimal non-decomposable quivers of order 7 (S = connected dec Q of order 6 + vertex)."""
import sys, itertools, pickle
from multiprocessing import Pool
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/formalization-survey/surf3/scripts4')
from certlib import find_fibsys
from qlib import canon, conn, tri_ok
D = '/home/bepis/math/quiver-mutation/docs/formalization-survey/surf3/scripts5b/'
def dec(M): return find_fibsys(M) is not None
def sub(M, keep): return tuple(tuple(M[i][j] for j in keep) for i in keep)
def ext(R, col):
    n = len(R)
    return tuple(tuple(R[i]) + (col[i],) for i in range(n)) + (tuple(-c for c in col) + (0,),)
def work(Q):
    n = len(Q); out = {}
    for col in itertools.product(range(-2, 3), repeat=n):
        if not any(col): continue
        if any(not tri_ok(Q[a][b], col[b], -col[a]) for a in range(n) for b in range(a+1, n)): continue
        S = ext(Q, col)
        C = canon(S)[0]
        if C in out: continue
        if dec(S): out[C] = False; continue
        ok = all(dec(sub(S, [i for i in range(n+1) if i != x])) for x in range(n+1))
        out[C] = ok
    return {C for C, v in out.items() if v}
if __name__ == '__main__':
    m = int(sys.argv[1])
    levels = pickle.load(open(D + 'dec_6.pkl', 'rb'))
    Qs = [Q for Q in levels[m - 1] if conn(Q)]
    res = set()
    with Pool(62) as pool:
        for s in pool.imap_unordered(work, Qs, chunksize=1): res |= s
    print('minnondec order', m, len(res), flush=True)
    pickle.dump(res, open(D + f'minnd{m}.pkl', 'wb'))
