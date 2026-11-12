import random, sys
sys.path.insert(0, 'src')
from qm import *
random.seed(1)
# involution + fork lemma check
bad = 0; nf = 0
for n in (3, 4, 5):
    N = n * (n - 1) // 2
    for _ in range(20000):
        q = tuple(random.randint(-6, 6) for _ in range(N))
        for k in range(n):
            assert mutate(mutate(q, k, n), k, n) == q
        fp = fork_points(q, n)
        if fp:
            nf += 1
            assert len(fp) == 1, (q, fp)
            r = fp[0]
            for k in range(n):
                if k == r: continue
                m = mutate(q, k, n)
                if fork_points(m, n) != [k] or height(m) <= height(q):
                    bad += 1
print('forks tested', nf, 'lemma violations', bad)
