# Numerical sanity check of reduction (A) (slim gadgets), end to end for the (<=) direction:
# build M6S (main component, markers, 4 data rows, gadgets only for unordered marker-data and data-data
# pairs), run a random word of pair moves, check that marker-marker entries stay 0, that every
# frozen-frozen entry is a multiple of 16, then clear the frozen-frozen block with slim gadget words
# (actual mutations) and compare with M6S(E, Y) relabelled by sigma on the main component.
import random
pos = lambda x: max(x, 0)
def corr(x, y): return pos(x)*pos(y) - pos(-x)*pos(-y)
def mutate(B, k):
    # in place; only rows/columns adjacent to k change (besides row/column k, which are negated)
    n = len(B)
    nb = [i for i in range(n) if B[i][k] != 0]
    for i in nb:
        bik = B[i][k]
        for j in nb:
            if j != i:
                B[i][j] += corr(bik, B[k][j])
    for i in range(n):
        B[i][k] = -B[i][k]; B[k][i] = -B[k][i]
    return B
sg = lambda e: -1 if e else 1
P = [[0,2,0,-2],[-2,0,2,0],[0,-2,0,2],[2,0,-2,0]]; QF = [2,-2,2,-2]; QG = [0,2,-2,0]

def build(E, d, m, R):
    kp = [(s, e) for s in range(m) for e in (0, 1)]
    nK = 2*m
    frz = [('m', s) for s in range(m)] + [('d', c) for c in range(R)]
    pairs = [(('m', s), ('d', c)) for s in range(m) for c in range(R)] + \
            [(('d', c), ('d', c2)) for c in range(R) for c2 in range(c+1, R)]
    nG = 4*len(pairs)
    idx_fr = {f: nK + nG + i for i, f in enumerate(frz)}
    n = nK + nG + len(frz)
    B = [[0]*n for _ in range(n)]
    for a, (s, e) in enumerate(kp):
        for b, (u, f) in enumerate(kp): B[a][b] = sg(e)*sg(f)*E[s][u]
    for s in range(m):
        for a, (u, e) in enumerate(kp):
            if u == s: B[idx_fr[('m', s)]][a] = 4*sg(e); B[a][idx_fr[('m', s)]] = -4*sg(e)
    for c in range(R):
        for a, (u, e) in enumerate(kp):
            B[idx_fr[('d', c)]][a] = 4*d[c][u]; B[a][idx_fr[('d', c)]] = -4*d[c][u]
    for pi, (f, g) in enumerate(pairs):
        base = nK + 4*pi
        for i in range(4):
            for j in range(4): B[base+i][base+j] = P[i][j]
            F, G = idx_fr[f], idx_fr[g]
            B[F][base+i] = QF[i]; B[base+i][F] = -QF[i]
            B[G][base+i] = QG[i]; B[base+i][G] = -QG[i]
    return B, kp, pairs, idx_fr, nK

def Dof(E, s, t): return 2 if s == t else -abs(E[s][t])
def rowRefl(E, s, x): return [x[t] - Dof(E, s, t)*x[s] for t in range(len(x))]

random.seed(11)
ok = 0; mm_seen = 0; trials = 120
for trial in range(trials):
    m = random.choice([3, 4]); R = 4
    E = [[0]*m for _ in range(m)]
    for i in range(m):
        for j in range(i+1, m):
            x = 2*random.choice([-1, 1]); E[i][j] = x; E[j][i] = -x
    X = [[random.randint(-2, 2) for _ in range(m)] for _ in range(R)]
    B, kp, pairs, idx_fr, nK = build(E, X, m, R)
    pos_of = {(s, e): 2*s + e for s in range(m) for e in (0, 1)}  # sigma^{-1}: label -> current vertex
    Y = [row[:] for row in X]
    for step in range(random.randint(1, 4)):
        s = random.randrange(m)
        k0, k1 = pos_of[(s, 0)], pos_of[(s, 1)]
        B = mutate(mutate(B, k0), k1)
        pos_of[(s, 0)], pos_of[(s, 1)] = k1, k0
        Y = [rowRefl(E, s, y) for y in Y]
    frz = list(idx_fr.values())
    mk = [idx_fr[('m', s)] for s in range(m)]
    mm_seen += sum(1 for f in mk for g in mk if B[f][g] != 0)
    assert all(B[f][g] % 16 == 0 for f in frz for g in frz)
    mx = max(abs(B[f][g]) for f in frz for g in frz)
    if trial < 5: print('trial', trial, 'max |ff| =', mx, flush=True)
    # clear frozen-frozen block with slim gadget words (word 0,2,1,3 adds 8 to b_fg; reverse subtracts)
    for pi, (f, g) in enumerate(pairs):
        F, G = idx_fr[f], idx_fr[g]; base = nK + 4*pi
        while B[F][G] != 0:
            word = [0, 2, 1, 3] if B[F][G] < 0 else [3, 1, 2, 0]
            for w in word: B = mutate(B, base + w)
    assert all(B[f][g] == 0 for f in frz for g in frz)
    # compare with M6S(E, Y) relabelled: vertex pos_of[a] of B plays the role of a in the target
    T, *_ = build(E, Y, m, R)
    n = len(B)
    perm = list(range(n))
    for a, lab in enumerate(kp): perm[a] = pos_of[lab]   # target index a  <->  current vertex
    good = all(B[perm[i]][perm[j]] == T[i][j] for i in range(n) for j in range(n))
    ok += good
print(f"(A) slim gadgets, (<=) direction: {ok}/{trials} instances restored exactly; "
      f"nonzero marker-marker entries seen after pair moves: {mm_seen}")
