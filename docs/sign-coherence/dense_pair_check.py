"""Dense opposite-pair quiver P = E (x) [[1,-1],[-1,1]] with E a skew 4x4 'tournament' of weight 4 (8 vertices).
Walk: complete pair moves in cyclic order of the pairs.  Checks along the walk: every single mutation is a strict
ascent of the grading v = 1 (so h(W_k) = k and the walk is monotone by the Theorem A argument, given the mod-4
no-flat lemma), pair-constant rows a and -a stay exact negatives, and whether every C-matrix entry grows."""
def mutate(M, k, n):
    R = [row[:] for row in M]
    for i in range(len(M)):
        for j in range(n):
            if i == k or j == k: R[i][j] = -M[i][j]
            else: R[i][j] = M[i][j] + (abs(M[i][k]) * M[k][j] + M[i][k] * abs(M[k][j])) // 2
    return R
def budget(B, v, k): return sum(max(B[i][k], 0) * v[i] for i in range(len(B)))
E = [[0,4,4,4],[-4,0,4,4],[-4,-4,0,4],[-4,-4,-4,0]]
m = 4; n = 2 * m
P = [[(-1) ** (a + b) * E[i][j] for j in range(m) for b in range(2)] for i in range(m) for a in range(2)]
v = [1] * n
assert all(sum(P[i][j] * v[j] for j in range(n)) == 0 for i in range(n))
src_strict = all(budget(P, v, k) > 2 * v[k] for k in range(n))
a = [x for x in (1, 2, 3, 5) for _ in range(2)]
M = [r[:] for r in P] + [[int(i == j) for j in range(n)] for i in range(n)] + [a[:], [-x for x in a]]
asc = True; neg = True; minC = []
for t in range(40):
    p = t % m
    for k in (2 * p, 2 * p + 1):
        B = [r[:] for r in M[:n]]
        asc &= budget(B, v, k) > 2 * v[k]
        v = list(v); v[k] = -v[k] + budget(B, v, k)
        M = mutate(M, k, n)
    neg &= M[2 * n] == [-x for x in M[2 * n + 1]] and any(M[2 * n])
    if (t + 1) % 8 == 0:
        minC.append(min(abs(x) for r in M[n:2 * n] for x in r))
print("source strict:", src_strict, "| every step of 80 mutations a strict ascent:", asc)
print("a, -a exact negatives after every pair move:", neg)
print("min |C entry| after 16, 32, 48, 64, 80 mutations:", minC)
