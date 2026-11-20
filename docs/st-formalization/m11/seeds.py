import random, sys
def pos(x): return max(x, 0)
def mutate(B, C, k):
    n = len(B)
    B2 = [[(-B[i][j] if (i == k or j == k) else B[i][j] + pos(B[i][k])*pos(B[k][j]) - pos(-B[i][k])*pos(-B[k][j])) for j in range(n)] for i in range(n)]
    C2 = [[(-C[i][j] if j == k else C[i][j] + pos(C[i][k])*pos(B[k][j]) - pos(-C[i][k])*pos(-B[k][j])) for j in range(n)] for i in range(n)]
    return B2, C2
def randB(n, weights=(0,0,1,1,2,3)):
    B = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            b = random.choice(weights); B[i][j] = b; B[j][i] = -b
    return B
def cols(C):
    n=len(C); return [[C[i][a] for i in range(n)] for a in range(n)]
def fl(C, lam):
    return sum(abs(sum(lam[i]*C[i][a] for i in range(len(C)))) for a in range(len(C)))
def is_sp(C):
    return all(sum(abs(x) for x in r)==1 for r in C) and all(sum(abs(C[i][a]) for i in range(len(C)))==1 for a in range(len(C)))
def random_seeds(trials, nmin=3, nmax=6, depth=40, seed=1, weights=(0,0,1,1,2,3), cap=3000):
    random.seed(seed)
    for trial in range(trials):
        n = random.randint(nmin, nmax)
        B0 = randB(n, weights)
        B = [r[:] for r in B0]
        C = [[int(i == j) for j in range(n)] for i in range(n)]
        last = None
        for step in range(random.randint(1, depth)):
            k = random.choice([x for x in range(n) if x != last]); last = k
            B, C = mutate(B, C, k)
            if sum(abs(x) for r in C for x in r) > cap: break
            yield B0, B, C
