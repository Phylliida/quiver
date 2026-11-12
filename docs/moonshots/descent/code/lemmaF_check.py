"""Sanity check of Lemma F: x,y positive real roots, (x,y)<0 => dp(s_y x) > dp(x); and dihedral ray monotonicity:
for x,y positive with (x,y)>=2, if alpha*y - x is positive and lower (in a random positive functional) then dp drops."""
import random
import dlib
import mutation_acyclic as M

def rand_root(S, rng, steps):
    n = len(S); x = [0] * n; x[rng.randrange(n)] = 1
    for _ in range(steps):
        k = rng.randrange(n); p = sum(S[k][j] * x[j] for j in range(n))
        if p < 0: x[k] -= p
    return x

rng = random.Random(3); bad = 0; tested = 0; tested2 = 0
for t in range(400):
    n = rng.choice([3, 4, 5]); B0 = dlib.rand_acyclic(n, rng.choice([1, 2, 3]), rng)
    S = M.sym(M.companion(B0, list(range(n))))
    phi = [rng.random() + 0.01 for _ in range(n)]
    for _ in range(40):
        x = rand_root(S, rng, rng.randint(0, 12)); y = rand_root(S, rng, rng.randint(0, 12))
        if x == y: continue
        p = sum(x[i] * S[i][j] * y[j] for i in range(n) for j in range(n))
        if p < 0:
            z = [x[i] - p * y[i] for i in range(n)]; tested += 1
            if not dlib.depth(z, S) > dlib.depth(x, S): bad += 1; print('F FAIL', B0, x, y)
        elif p >= 2:
            z = [p * y[i] - x[i] for i in range(n)]
            if min(z) >= 0 and sum(phi[i] * z[i] for i in range(n)) < sum(phi[i] * x[i] for i in range(n)):
                tested2 += 1
                if not dlib.depth(z, S) < dlib.depth(x, S): bad += 1; print('RAY FAIL', B0, x, y)
print('Lemma F tested', tested, 'ray tested', tested2, 'failures', bad)
