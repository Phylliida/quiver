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
def run(rule, T, last, trials, seed):
    random.seed(seed)
    stats = {"a,-a": [0, 0], "random pairs": [0, 0]}; freq_min = []; maxdig = 0
    for trial in range(trials):
        rows = []
        for _ in range(3):
            a = [random.randint(-9, 9) for _ in range(n)]
            if not any(a): a[0] = 1
            rows.append(("a,-a", a, [-x for x in a]))
            b = [random.randint(-9, 9) for _ in range(n)]
            if not any(b): b[1] = 1
            rows.append(("random pairs", a, b))
        M = [r[:] for r in B]; frs = [(lab, r[:], s[:]) for lab, r, s in rows]
        v = [1] * n; prev = None; cnt = [0] * n; ok = [True] * len(frs)
        for t in range(T):
            bud = [sum(max(M[i][k], 0) * v[i] for i in range(n)) for k in range(n)]
            asc = [k for k in range(n) if k != prev and bud[k] > 2 * v[k]]
            if rule == "random": k = random.choice(asc)
            else: k = min(asc, key=lambda k: (bud[k] - 2 * v[k], k))
            cnt[k] += 1; v[k] = -v[k] + bud[k]
            big = mutate(M + [f[1] for f in frs] + [f[2] for f in frs], k, n)
            M = big[:n]; m = len(frs)
            frs = [(frs[i][0], big[n + i], big[n + m + i]) for i in range(m)]
            prev = k
            if t >= T - last:
                for i, f in enumerate(frs): ok[i] &= coherent(f[1], f[2])
        maxdig = max(maxdig, max(abs(x).bit_length() for r in M for x in r))
        freq_min.append(min(cnt) / T)
        for i, f in enumerate(frs):
            stats[f[0]][0] += ok[i]; stats[f[0]][1] += 1
    print(f"rule={rule}, {T} steps, coherence required on the last {last}:")
    for lab, (good, tot) in stats.items(): print(f"   {lab}: {good}/{tot} runs coherent")
    print(f"   min vertex frequency {min(freq_min):.3f}; max entry bits {maxdig}", flush=True)

import sys as _s
if len(_s.argv) == 1:
    run("random", 18, 6, 60, 1)
    run("slow", 400, 100, 20, 2)

def run_detail(rule, T, last, trials, seed):
    """Per run: does every vertex occur in the last `last` steps (balance proxy), and is every frozen pair coherent
    throughout those steps?  rule 'lru' = among ascents, the least recently mutated vertex."""
    random.seed(seed); out = {"balanced": [0, 0], "unbalanced": [0, 0]}; maxdig = 0
    for trial in range(trials):
        pairs = []
        for _ in range(3):
            a = [random.randint(-9, 9) for _ in range(n)]
            if not any(a): a[0] = 1
            b = [random.randint(-9, 9) for _ in range(n)]
            if not any(b): b[1] = 1
            pairs += [(a, [-x for x in a]), (a, b)]
        M = [r[:] for r in B]; R1 = [p[0][:] for p in pairs]; R2 = [p[1][:] for p in pairs]
        v = [1] * n; prev = None; last_used = [-1] * n; seen = set(); ok = [True] * len(pairs)
        for t in range(T):
            bud = [sum(max(M[i][k], 0) * v[i] for i in range(n)) for k in range(n)]
            asc = [k for k in range(n) if k != prev and bud[k] > 2 * v[k]]
            if rule == "slow": k = min(asc, key=lambda k: (bud[k] - 2 * v[k], k))
            else: k = min(asc, key=lambda k: (last_used[k], k))
            v[k] = -v[k] + bud[k]; last_used[k] = t
            big = mutate(M + R1 + R2, k, n); m = len(pairs)
            M = big[:n]; R1 = big[n:n + m]; R2 = big[n + m:]
            prev = k
            if t >= T - last:
                seen.add(k)
                for i in range(m):
                    ok[i] &= coherent(R1[i], R2[i])
        maxdig = max(maxdig, max(abs(x).bit_length() for r in M for x in r))
        key = "balanced" if len(seen) == n else "unbalanced"
        out[key][0] += sum(ok); out[key][1] += len(ok)
    print(f"rule={rule}, {T} steps, window {last}: coherent pairs in runs where every vertex occurs in the window: "
          f"{out['balanced'][0]}/{out['balanced'][1]}; in other runs: {out['unbalanced'][0]}/{out['unbalanced'][1]}; "
          f"max bits {maxdig}", flush=True)

if __name__ == "__main__":
    import sys
    if len(sys.argv) > 1 and sys.argv[1] == "detail":
        run_detail("lru", 32, 12, 40, 3)
        run_detail("lru", 40, 15, 20, 4)
