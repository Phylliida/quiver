"""Sanity check (evidence only) of the relative descent of BLUEPRINT.md:
random acyclic B0, random seed t, random vertex set I.  Repeatedly mutate at a relative descent
index (an element of H_I of minimal total dimension) until H_I is empty.  Check that
size_I strictly drops each step, every I-class weakly shrinks, and that at the end the
restriction t.B|_I is upper labelled in the order (negatives by exceptional rank, then positives).
Hom/Ext between the terms are reconstructed from the classes (chi, [ST, L 4.1]) as in
docs/st-formalization/m11/nc.py.  Usage: python3 reldescent_check.py SEED TRIALS MAXRANK DEPTH"""
import random, sys
def pos(x): return max(x, 0)
def mutate(B, C, k):
    n = len(B)
    B2 = [[(-B[i][j] if (i == k or j == k) else B[i][j] + pos(B[i][k])*pos(B[k][j]) - pos(-B[i][k])*pos(-B[k][j])) for j in range(n)] for i in range(n)]
    C2 = [[(-C[i][j] if j == k else C[i][j] + pos(C[i][k])*pos(B[k][j]) - pos(-C[i][k])*pos(-B[k][j])) for j in range(n)] for i in range(n)]
    return B2, C2
def chi(B0, x, y):
    n = len(B0)
    return sum(x[i]*y[i] for i in range(n)) - sum(B0[i][j]*x[i]*y[j] for i in range(n) for j in range(i+1, n))
def family(B0, C):
    n = len(C); fam = []
    for a in range(n):
        col = [C[i][a] for i in range(n)]
        s = 1 if all(x >= 0 for x in col) else -1
        assert all(s*x >= 0 for x in col)
        fam.append((s, [abs(x) for x in col]))
    hom = [[0]*n for _ in range(n)]; ext = [[0]*n for _ in range(n)]
    for a in range(n):
        for b in range(n):
            if a == b: continue
            sa, xa = fam[a]; sb, xb = fam[b]; c = chi(B0, xa, xb)
            if sa == sb:
                assert c <= 0; ext[a][b] = -c
            elif sa == 1 and sb == -1:
                hom[a][b] = max(c, 0); ext[a][b] = max(-c, 0)
            else:
                assert c == 0
    return fam, hom, ext
def run(seed, trials, maxrank, depth):
    random.seed(seed); stats = {'cases': 0, 'steps': 0, 'maxsteps': 0}
    for _ in range(trials):
        n = random.randint(3, maxrank)
        B0 = [[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i+1, n):
                b = random.choice((0, 0, 1, 1, 2, 3)); B0[i][j] = b; B0[j][i] = -b
        B = [r[:] for r in B0]; C = [[int(i == j) for j in range(n)] for i in range(n)]
        for _ in range(random.randint(1, depth)):
            B, C = mutate(B, C, random.randrange(n))
            if sum(abs(x) for r in C for x in r) > 5000: break
        I = [a for a in range(n) if random.random() < 0.6]
        if len(I) < 2: continue
        stats['cases'] += 1; steps = 0
        while True:
            fam, hom, ext = family(B0, C)
            H = [c for c in I if any(d in I and ((fam[c][0] == 1 and fam[d][0] == -1 and hom[c][d] > 0) or
                                             (fam[d][0] == 1 and fam[c][0] == -1 and hom[d][c] > 0)) for d in range(n))]
            if not H: break
            c = min(H, key=lambda a: sum(fam[a][1]))
            size = lambda CC: sum(abs(CC[i][a]) for a in I for i in range(n))
            B2, C2 = mutate(B, C, c)
            for a in I:
                assert all(abs(C2[i][a]) <= abs(C[i][a]) for i in range(n)), "I-class grew"
            assert size(C2) < size(C), "size_I did not drop"
            B, C = B2, C2; steps += 1
        # final: exceptional rank via chi (order: x before y if hom or ext from x to y nonzero)
        fam, hom, ext = family(B0, C)
        # positions: topological sort of the Hom/Ext relation among all terms
        n_ = len(C); R = {(a, b) for a in range(n_) for b in range(n_) if a != b and (hom[a][b] or ext[a][b])}
        order = []; rem = set(range(n_))
        while rem:
            src = [a for a in rem if not any((b, a) in R for b in rem)]
            assert src, "cycle"
            order.append(min(src)); rem.remove(min(src))
        rank = {a: (0 if fam[a][0] == -1 else n_) + order.index(a) for a in I}
        for a in I:
            for b in I:
                if rank[a] < rank[b]:
                    assert B[a][b] >= 0, ("not upper labelled", B0, C, I, a, b)
        stats['steps'] += steps; stats['maxsteps'] = max(stats['maxsteps'], steps)
    print(stats)
if __name__ == '__main__':
    run(*map(int, sys.argv[1:5]))
