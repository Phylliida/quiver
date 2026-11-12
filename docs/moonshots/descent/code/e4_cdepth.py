"""E4: growth of Sum_j dp(|c_j|) (depth w.r.t. the initial acyclic seed) along random mutation sequences, vs L and log of
entries. usage: python3 e4_cdepth.py"""
import random, math, sys
import dlib
import mutation_acyclic as M

def cdepths(B0, C):
    n = len(B0); S0 = M.sym(M.companion(B0, list(range(n))))
    out = []
    for j in range(n):
        col = [C[i][j] for i in range(n)]
        if all(x <= 0 for x in col): col = [-x for x in col]
        out.append(dlib.depth(col, S0))
    return out

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    print('n W | L: Sum dp - n (max over j dp) log10 maxC')
    for trial in range(24):
        n = rng.choice([3, 4, 5, 6]); W = rng.choice([1, 2, 3])
        B0 = dlib.rand_acyclic(n, W, rng); B = [r[:] for r in B0]; C = M.identity(n); prev = None
        row = []
        for L in range(1, 31):
            k = rng.choice([v for v in range(n) if v != prev]); prev = k
            B, C = M.extended_mutate(B, C, k)
            if L % 5 == 0:
                d = cdepths(B0, C); mc = max(abs(x) for r in C for x in r)
                row.append('%d:%d(%d)%.0f' % (L, sum(d) - n, max(d), math.log10(mc)))
            if max(abs(x) for r in C for x in r) > 10 ** 12: break
        print(n, W, '|', ' '.join(row), flush=True)
