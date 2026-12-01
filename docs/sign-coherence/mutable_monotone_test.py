"""Eventual sign coherence along sequences that are certifiably monotone on the MUTABLE part.
Quiver: regular tournament on 5 vertices (i -> i+1, i+2 mod 5), all weights 4.  v = 1 is a positive kernel vector,
corank 1, every budget 8 > 2, entries stay = 0 mod 4 and v stays odd (so there are no flat steps).
By KDesc Theorem A, corank 1 and no flats, distance to the source in the mutable mutation graph equals the descent
height, so every ascent sequence from the source is monotone on the mutable part.
Test: random ascent sequences (never repeating the previous vertex); frozen rows a, -a and random pairs; report
whether the pair is sign-coherent at every one of the last 100 of 400 steps."""
import random
def mutate(M, k, n):
    R = [row[:] for row in M]
    for i in range(len(M)):
        for j in range(n):
            if i == k or j == k: R[i][j] = -M[i][j]
            else: R[i][j] = M[i][j] + (abs(M[i][k]) * M[k][j] + M[i][k] * abs(M[k][j])) // 2
    return R
n = 5
B = [[0] * n for _ in range(n)]
for i in range(n):
    for d in (1, 2):
        j = (i + d) % n; B[i][j] = 4; B[j][i] = -4
def coherent(r, s):
    return all(x * y >= 0 for x, y in zip(r, s)) and all(x != 0 or y != 0 for x, y in zip(r, s))
random.seed(1)
stats = {"a,-a": [0, 0], "random pairs": [0, 0]}; freq_min = []
for trial in range(60):
    rows = []
    for _ in range(3):
        a = [random.randint(-9, 9) for _ in range(n)]
        if not any(a): a[0] = 1
        rows.append(("a,-a", a, [-x for x in a]))
        b = [random.randint(-9, 9) for _ in range(n)]
        if not any(b): b[1] = 1
        rows.append(("random pairs", a, b))
    M = [r[:] for r in B]; frs = [(lab, r[:], s[:]) for lab, r, s in rows]
    v = [1] * n; prev = None; cnt = [0] * n; ok = [True] * len(frs); T = 400
    for t in range(T):
        asc = [k for k in range(n) if k != prev and sum(max(M[i][k], 0) * v[i] for i in range(n)) > 2 * v[k]]
        k = random.choice(asc); cnt[k] += 1
        bud = sum(max(M[i][k], 0) * v[i] for i in range(n)); v[k] = -v[k] + bud
        big = M + [f[1] for f in frs] + [f[2] for f in frs]
        big = mutate(big, k, n)
        M = big[:n]; m = len(frs)
        frs = [(frs[i][0], big[n + i], big[n + m + i]) for i in range(m)]
        prev = k
        if t >= T - 100:
            for i, f in enumerate(frs):
                ok[i] &= coherent(f[1], f[2])
    freq_min.append(min(cnt) / T)
    for i, f in enumerate(frs):
        stats[f[0]][0] += ok[i]; stats[f[0]][1] += 1
for lab, (good, tot) in stats.items():
    print(f"{lab}: coherent throughout the last 100 of 400 steps in {good}/{tot} runs")
print("min vertex frequency over runs:", round(min(freq_min), 3))
