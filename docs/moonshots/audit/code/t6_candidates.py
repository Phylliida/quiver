"""Independent brute-force check of window/code/candidates.py: all connected acyclic quivers (any labelling) with
sum b_ij^2 <= M = n - a_1 and Coxeter polynomial f, vs the branch-and-bound output."""
import sys, random, itertools, time
argv = list(sys.argv)
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/audit/code')
from alib import *
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/window/code'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import candidates as CA
rng = random.Random(int(argv[1]))
def canon(B):
    n = len(B); best = None
    for p in itertools.permutations(range(n)):
        t = tuple(B[p[i]][p[j]] for i in range(n) for j in range(i + 1, n))
        if best is None or t < best: best = t
    return best
def cox_hi(B):  # topological labelling assumed (b_ij >= 0 for i<j)
    return charpoly(coxeter(companion(B, list(range(len(B))))))
agree = 0; disagree = []
for trial in range(int(argv[2])):
    n = rng.choice([3, 4, 4, 4, 5]); W = rng.choice([1, 2, 3]) if n < 5 else 1
    Q = rand_acyclic(n, W, rng); f_hi = cox_hi(Q); Mv = n + f_hi[1] * 1   # a_1 = f_hi[1]; M = n - a_1
    Mv = n - f_hi[1]
    f_lo = list(reversed(f_hi))
    t0 = time.time(); bb = set(canon(from_upper(t, n)) for t in CA.candidates(f_lo)); t1 = time.time() - t0
    # brute force over upper-triangular weights with sum b^2 <= M
    bf = set(); pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]; wmax = int(Mv ** 0.5)
    def rec(k, rem, b):
        if k == len(pairs):
            B = from_upper(b, n)
            if connected(B) and cox_hi(B) == f_hi: bf.add(canon(B))
            return
        for w in range(0, wmax + 1):
            if w * w > rem: break
            rec(k + 1, rem - w * w, b + [w])
    t0 = time.time(); rec(0, Mv, []); t2 = time.time() - t0
    ok = (bb == bf) and canon(Q) in bf
    if ok: agree += 1
    else: disagree.append((upper(Q), sorted(bb - bf), sorted(bf - bb)))
    print(n, upper(Q), 'M', Mv, 'cands', len(bb), 'agree' if ok else 'DISAGREE', '%.2fs/%.2fs' % (t1, t2), flush=True)
print('agree', agree, 'disagree', disagree)
