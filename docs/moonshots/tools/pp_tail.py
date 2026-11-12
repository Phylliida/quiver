import sys, random, signal
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/tools'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from tp_classes import classes
from pp_single import orient
from multiprocessing import Pool
def _h(*a): raise TimeoutError()
def dec1(B, lam):
    signal.signal(signal.SIGALRM, _h); signal.alarm(30)
    try: return M._decide_connected(B, [lam]).answer == 'YES'
    except TimeoutError: return None
    finally: signal.alarm(0)
def build(tri, tail, orients):
    n = 3 + tail; B = [[0] * n for _ in range(n)]
    a, b, c = tri; B[0][1], B[1][2], B[2][0] = a, b, c
    for i in range(tail):
        u, v = (2 + i, 3 + i)
        w = 1 if orients[i] else -1; B[u][v] = w
    for i in range(n):
        for j in range(n):
            if B[i][j]: B[j][i] = -B[i][j]
    return B
def work(args):
    tri, tail, orients = args; B = build(tri, tail, orients); n = len(B)
    cl = classes(B); cert = {orient(B, lam): dec1(B, lam) for lam in cl}
    bad = [lam for lam in cl if not any(cert[orient(B, lam[r:] + lam[:r])] for r in range(n))]
    return tri, tail, orients, len(cl), sum(1 for v in cert.values() if v), sum(1 for v in cert.values() if v is None), bad
if __name__ == '__main__':
    import itertools
    jobs = [((1, 2, 2), t, o) for t in (2, 3) for o in itertools.product((0, 1), repeat=t)] + [((1, 3, 3), 2, o) for o in itertools.product((0, 1), repeat=2)] + [((2, 2, 1), 3, o) for o in itertools.product((0, 1), repeat=3)]
    with Pool(14) as pool:
        for r in pool.imap_unordered(work, jobs, chunksize=1):
            tri, tail, o, k, c, to, bad = r
            print(tri, 'tail', tail, o, 'classes', k, 'certifying', c, 'timeouts', to, "P' ok" if not bad else 'P-PRIME FAILS for %s' % (bad[:2],), flush=True)
