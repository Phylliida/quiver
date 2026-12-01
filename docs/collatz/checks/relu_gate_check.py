"""Exact check of the prover's 11-vertex ReLU gate (collatz quiver.txt, batch 13) and the
opposite-column pair formula x_i' = -x_i, x_j' = x_j + |E_ij| x_i, y_j' = y_j + E_ij*Phi(x_i, y_i)."""
import random

def mutate(B, k):
    n = len(B)
    C = [row[:] for row in B]
    for i in range(n):
        for j in range(n):
            if i == k or j == k:
                C[i][j] = -B[i][j]
            else:
                C[i][j] = B[i][j] + (abs(B[i][k]) * B[k][j] + B[i][k] * abs(B[k][j])) // 2
    return C

def build(E, x, y):
    m = len(E); n = 2 * m + 1; f = 2 * m
    B = [[0] * n for _ in range(n)]
    for i in range(m):
        for a in range(2):
            for j in range(m):
                for b in range(2):
                    B[2*i+a][2*j+b] = (-1) ** (a + b) * E[i][j]
    for i in range(m):
        q = (x[i] + y[i], x[i] - y[i])
        for a in range(2):
            B[f][2*i+a] = q[a]; B[2*i+a][f] = -q[a]
    return B

def read(B, m):
    f = 2 * m
    q = [(B[f][2*i], B[f][2*i+1]) for i in range(m)]
    return [(a + b) // 2 for a, b in q], [(a - b) // 2 for a, b in q]

def fire_pair(B, i):
    B = mutate(mutate(B, 2*i), 2*i+1)
    n = len(B); p = list(range(n)); p[2*i], p[2*i+1] = p[2*i+1], p[2*i]
    return [[B[p[r]][p[c]] for c in range(n)] for r in range(n)]

E = [[0,0,0,0,2],[0,0,0,0,2],[0,0,0,0,2],[0,0,0,0,2],[-2,-2,-2,-2,0]]
bad = 0; tests = 0
for lam in list(range(-6, 7)) + [10**50, -10**50, 10**200 + 7]:
    for eps in (1, -1):
        Bs = abs(lam) + random.randint(0, 5)
        d = random.randint(-10**6, 10**6)
        x = [2*eps*lam, -2*eps*lam, 2*eps*Bs, -2*eps*Bs, 0]
        y = [2*lam, -2*lam, 2*lam, -2*lam, 16*d]
        B0 = build(E, x, y); B = B0
        for i in range(4):
            B = fire_pair(B, i)
        xs, ys = read(B, 5)
        want = build(E, [-v for v in x[:4]] + [0], y[:4] + [16*(d + eps*max(lam, 0))])
        tests += 1
        if B != want: bad += 1
        # inverse: run again with the new clock sign
        for i in range(4):
            B = fire_pair(B, i)
        lam_pos = max(lam, 0)
        # firing again (clock now -eps) subtracts ReLU, restoring the source
        if B != B0: bad += 1
print("ReLU gate:", tests, "cases (each forward + inverse),", bad, "failures")

# pair formula on random all-even skew E
def Phi(x, y): return (abs(x + y) - abs(x - y)) // 2
bad = 0
for _ in range(300):
    m = 4
    E = [[0]*m for _ in range(m)]
    for i in range(m):
        for j in range(i+1, m):
            v = 2*random.randint(-5, 5); E[i][j] = v; E[j][i] = -v
    x = [random.randint(-50, 50) for _ in range(m)]
    y = [random.randint(-50, 50) for _ in range(m)]
    # parity: q entries must be integers; x+y and x-y always integers
    i = random.randrange(m)
    B = fire_pair(build(E, x, y), i)
    xe = [x[j] + abs(E[i][j]) * x[i] if j != i else -x[i] for j in range(m)]
    ye = [y[j] + E[i][j] * Phi(x[i], y[i]) if j != i else y[i] for j in range(m)]
    if B != build(E, xe, ye): bad += 1
print("pair formula: 300 random cases,", bad, "failures")
