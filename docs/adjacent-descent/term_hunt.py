"""Hunt for non-terminating runs of the user's descent (user-impl/is_mutation_acyclic.sage, fixed)
at arbitrary orders. Records step counts, assert failures, and the signature of A = U + U^T.
Usage: python3 term_hunt.py RANK COUNT MAXSTEPS SEED"""
import sys, random, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import user_v2_sim as S
from mpmath import mpf
from mpmath import eigsy, matrix as mpmat

def signature(U):
    A = mpmat([[U[i][j] + U[j][i] for j in range(len(U))] for i in range(len(U))])
    ev = list(eigsy(A, eigvals_only=True))
    return sum(1 for e in ev if e > 1e-20), sum(1 for e in ev if e < -1e-20), sum(1 for e in ev if abs(e) <= 1e-20)

def instances(rank, count, rng):
    if rank == 3:
        W = count if count else 8
        for a in range(2, W + 1):
            for b in range(2, W + 1):
                for c in range(2, W + 1):
                    if count and rng.random() > 0.08: continue
                    B = [[0, a, -c], [-a, 0, b], [c, -b, 0]]
                    mc = a*a + b*b + c*c - a*b*c <= 4
                    for order in itertools.permutations(range(3)):
                        yield (a, b, c, order, 'mutation-cyclic' if mc else 'mut-acyclic'), S.companion(B, order)
    else:
        for _ in range(count):
            B = [[0] * rank for _ in range(rank)]
            for i in range(rank):
                for j in range(i + 1, rank):
                    x = rng.randint(-6, 6); B[i][j] = x; B[j][i] = -x
            yield (tuple(map(tuple, B)),), S.companion(B, list(range(rank)))

rank, count, maxsteps, seed = map(int, sys.argv[1:5])
rng = random.Random(seed)
stats = {}
for tag, U in instances(rank, count, rng):
    sig = signature(U)
    for s in (mpf('1.12'), mpf('0.77'), mpf('1.61')):
        r = S.user_run(U, s=s, max_steps=maxsteps)
        key = ('err:' + r['error'][:30]) if 'error' in r else 'halt'
        k2 = (key, sig, tag[-1] if rank == 3 else '')
        stats[k2] = stats.get(k2, 0) + 1
        if 'error' in r and r['error'].startswith('no termination'):
            print('NONTERM', tag, 'sig', sig, 's', s, 'last steps', r['steps'][-6:], flush=True)
        elif 'steps' in r:
            L = len(r['steps']); mx = stats.get(('maxsteps', sig), 0)
            if L > mx:
                stats[('maxsteps', sig)] = L
                print('MAX', L, tag, 'sig', sig, 's', s, flush=True)
for k, v in sorted(stats.items(), key=lambda kv: -kv[1]):
    print(v, k)
