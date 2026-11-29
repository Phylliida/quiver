"""Scaling of the elementary affine macro: operation counts and maximal bit sizes vs X and vs the type.
Per (type, X, level case): one macro on a fixed instance (C = affine diagram + 2 outside nodes).
Cases: pos (l=3), zero (l=0), negT (l=-1, |p| ~ 2^X, H ~ 2^X: stops at T), negE (l=-1, |p| ~ 2^X, H ~ 2^(3X): exhausts).
Also (optional) the round-9 closed macro with g = b/b(delta) as an independent cross-check.
usage: scale.py OUT [power] [closed] [Xlist] [types]"""
import sys, json, random, time, math
from fractions import Fraction as Fr
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/polytime/affine-elem')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/polytime/code')
from affine_elem import AffineComponent, Ops
import gen
from test_elem import check_invariants, closed_check, tpos

TYPES = [('A1t', 1), ('At', 2), ('At', 4), ('At', 8), ('Dt', 4), ('Dt', 6), ('Dt', 8), ('E6t', 6), ('E7t', 7),
         ('E8t', 8)]


def instance(kind, seed):
    rng = random.Random(seed)
    size, edges = gen.affine_edges(*kind)
    r = size + 2
    A = [[2 if i == j else 0 for j in range(r)] for i in range(r)]
    for (a, b, w) in edges:
        A[a][b] = A[b][a] = -w
    for o in (size, size + 1):
        for i in range(o):
            if i < size or o == size + 1:
                A[i][o] = A[o][i] = -rng.choice([0, 0, 1, 2])
    return A, list(range(size))


def start(rng, A, C, delta, case, X):
    r = len(A)
    n = len(C)
    big = case.startswith('neg')
    B = 2 ** X if big else 5
    while True:
        p = [rng.randint(-B, B) for _ in range(r)]
        tgt = {'pos': 3, 'zero': 0, 'negT': -1, 'negE': -1}[case]
        i0 = next(i for i in range(n) if delta[i] == 1)
        p[C[i0]] = tgt - sum(delta[i] * p[C[i]] for i in range(n) if i != i0)
        p[n] = -abs(p[n])                       # keep outside nodes initially nonpositive
        p[n + 1] = -abs(p[n + 1])
        if any(p[j] > 0 for j in C):
            break
    h = [rng.randint(1, 5) for _ in range(r)]
    if case == 'negE':
        H = 2 ** (3 * X + 20)
    elif case == 'negT':
        H = 2 ** (2 * X)
    else:
        H = min(h) * 2 ** X
    return p, h, H


def run(kind, X, case, power='matrix', closed=False, seed=0):
    A, C = instance(kind, seed)
    t0 = time.time()
    ac = AffineComponent(A, C, power=power, check=False)
    tpre = time.time() - t0
    pre = dict(ac.ops.c)
    rng = random.Random(1000 * X + seed)
    for _ in range(50):
        p, h, H = start(rng, A, C, ac.delta, case, X)
        if tpos(p, h, H) is None:
            break
    ac.ops = Ops()
    t0 = time.time()
    res = ac.macro(p, h, H, record=False)
    sec = time.time() - t0
    rec = dict(kind='%s%d' % kind, n=ac.n, M=ac.M, k=ac.k, shear_wordlen=ac.shear_wordlen, X=X, case=case,
               power=power, end=res['end'], letters_log2=round(math.log2(res['letters']), 2) if res['letters'] else 0,
               bisect=res.get('bisect', 0), U_bits=res.get('U_bits'), Hsep=res.get('Hsep'),
               block=len(res.get('block', [])), sec=round(sec, 3), pre_sec=round(tpre, 3), pre_ops=pre,
               ops=ac.ops.c, bits=ac.ops.maxbits,
               in_bits=max(abs(x).bit_length() for x in p + [H]))
    rec['inv'] = check_invariants(A, C, p, h, H, res)
    if closed:
        t0 = time.time()
        try:
            rec['closed'] = closed_check(A, C, p, h, H, res)
        except Exception as ex:
            rec['closed'] = 'err ' + type(ex).__name__ + ' ' + str(ex)[:100]
        rec['closed_sec'] = round(time.time() - t0, 3)
    return rec


def _wrap(a):
    try:
        return run(*a)
    except Exception as ex:
        import traceback
        return dict(kind='%s%d' % a[0], X=a[1], case=a[2], end='ERR', err=traceback.format_exc()[-800:],
                    letters_log2=0, bisect=0, ops={}, bits={}, sec=0, inv='err')


if __name__ == '__main__':
    out = sys.argv[1]
    power = sys.argv[2] if len(sys.argv) > 2 else 'matrix'
    closed = len(sys.argv) > 3 and sys.argv[3] == 'closed'
    Xs = [int(x) for x in sys.argv[4].split(',')] if len(sys.argv) > 4 else [25, 50, 100, 200, 400]
    types = TYPES if len(sys.argv) <= 5 else [t for t in TYPES if '%s%d' % t in sys.argv[5].split(',')]
    cases = ['pos', 'zero', 'negT', 'negE']
    jobs = [(t, X, c, power, closed) for t in types for X in Xs for c in cases]
    jobs.sort(key=lambda j: j[1])
    import multiprocessing as mp
    import os
    with mp.Pool(min(int(os.environ.get("NPROC", "20")), len(jobs))) as pool, open(out, 'w') as fo:
        for rec in pool.imap_unordered(_wrap, jobs):
            fo.write(json.dumps(rec, default=str) + '\n')
            fo.flush()
            print(rec['kind'], rec['X'], rec['case'], rec['end'], rec['letters_log2'], rec['bisect'],
                  rec['ops'].get('compose'), rec['bits'], rec['sec'], rec.get('closed'), rec['inv'],
                  rec.get('err', ''), flush=True)
