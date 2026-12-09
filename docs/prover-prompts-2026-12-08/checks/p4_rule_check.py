"""Coordinator check (NOT a proof) of astraprover's P4 rule: at every seed (noncrossing family of c-vectors) with H != {},
EVERY k in H minimizing ht(c_k)^2 / d(c_k) gives size(mu_k) < size. Seeds of upper-labelled skew-symmetrizable B0 with
principal coefficients, explored by BFS. H = terms in a Hom-pair (positive a, negative b, chi(|c_a|,|c_b|) > 0)."""
import itertools, sys
def mutate_seed(B, C, k):
    n = len(B); Bn = [r[:] for r in B]; Cn = [r[:] for r in C]
    for i in range(n):
        for j in range(n):
            if i == k or j == k: Bn[i][j] = -B[i][j]
            else: Bn[i][j] = B[i][j] + (abs(B[i][k]) * B[k][j] + B[i][k] * abs(B[k][j])) // 2
    ck = [C[r][k] for r in range(n)]; sg = 1 if all(x >= 0 for x in ck) else -1
    for j in range(n):
        if j == k:
            for r in range(n): Cn[r][k] = -C[r][k]
        else:
            m = max(sg * B[k][j], 0)
            for r in range(n): Cn[r][j] = C[r][j] + m * ck[r]
    return Bn, Cn
def run(B0, d, depth):
    n = len(B0)
    U = [[d[a] if a == b else (-d[a] * B0[a][b] if a < b else 0) for b in range(n)] for a in range(n)]
    S = [[2 * d[i] if i == j else -d[i] * abs(B0[i][j]) for j in range(n)] for i in range(n)]
    chi = lambda x, y: sum(x[a] * U[a][b] * y[b] for a in range(n) for b in range(n))
    dl = lambda v: sum(v[a] * S[a][b] * v[b] for a in range(n) for b in range(n)) // 2
    seen = set(); tot = 0; fails = []
    fr = [(B0, [[int(r == c) for c in range(n)] for r in range(n)])]
    for _ in range(depth + 1):
        nf = []
        for Bt, Ct in fr:
            cs = [tuple(Ct[r][c] for r in range(n)) for c in range(n)]
            key = tuple(sorted(cs))
            if key in seen: continue
            seen.add(key)
            pos = [all(x >= 0 for x in c) for c in cs]; ab = [tuple(abs(x) for x in c) for c in cs]
            H = {x for a in range(n) for b in range(n) if pos[a] and not pos[b] and chi(ab[a], ab[b]) > 0 for x in (a, b)}
            if H:
                tot += 1
                size = sum(sum(c) for c in ab)
                ht = [sum(c) for c in ab]; dd = [dl(c) for c in ab]
                # minimize ht^2/d by cross-multiplication
                best = [k for k in H if all(ht[k] ** 2 * dd[j] <= ht[j] ** 2 * dd[k] for j in H)]
                for k in best:
                    _, Cn = mutate_seed(Bt, Ct, k)
                    if sum(abs(x) for r in Cn for x in r) >= size: fails.append((cs, k)); break
            for k in range(n): nf.append(mutate_seed(Bt, Ct, k))
        fr = nf
    return tot, fails
cfg = [(2, (1, 2, 3, 4), range(0, 5), 8), (3, (1, 2, 3), range(0, 4), 5), (4, (1, 2), range(0, 3), 4)]
grand = 0; gfail = 0
for n, ds, rg, depth in cfg:
    cnt = 0; fc = 0
    for dvec in itertools.product(ds, repeat=n):
        for ent in itertools.product(rg, repeat=n * (n - 1) // 2):
            B = [[0] * n for _ in range(n)]; ok = True; t = 0
            for i in range(n):
                for j in range(i + 1, n):
                    B[i][j] = ent[t]; t += 1
                    if (dvec[i] * B[i][j]) % dvec[j]: ok = False
                    else: B[j][i] = -(dvec[i] * B[i][j]) // dvec[j]
            if not ok or all(x == 0 for x in ent): continue
            tot, fails = run(B, dvec, depth); cnt += tot; fc += len(fails)
            if fails and fc <= 3: print('FAIL', n, dvec, B, fails[0], flush=True)
    print(f'rank {n}: seeds with H nonempty checked: {cnt}, failures of the min ht^2/d rule: {fc}', flush=True)
    grand += cnt; gfail += fc
print('total', grand, 'failures', gfail)
