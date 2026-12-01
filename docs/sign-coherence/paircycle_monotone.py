"""Is a sequence of complete opposite-column pair moves monotone (a geodesic ray in the exchange graph of the
principal framing)?  Test case: the opposite-pair quiver P = E (x) [[1,-1],[-1,1]] for a skew E.
Also checks that pair-constant frozen rows a and -a stay exact negatives along pair moves (permanent incoherence)."""
import sys
from collections import deque

def mutate(M, k, n):
    """M: list of rows of an (n+m) x n extended exchange matrix (mutable rows first)."""
    R = [row[:] for row in M]
    for i in range(len(M)):
        for j in range(n):
            if i == k or j == k:
                R[i][j] = -M[i][j]
            else:
                R[i][j] = M[i][j] + (abs(M[i][k]) * M[k][j] + M[i][k] * abs(M[k][j])) // 2
    return R

def key(M): return tuple(x for row in M for x in row)

def opp_pair_quiver(E):
    m = len(E); n = 2 * m
    return [[(-1) ** (a + b) * E[i][j] for j in range(m) for b in range(2)] for i in range(m) for a in range(2)]

def run(E, word_pairs, R):
    B = opp_pair_quiver(E); n = len(B)
    framed = [row[:] for row in B] + [[int(i == j) for j in range(n)] for i in range(n)]
    # BFS in the exchange graph of the principal framing
    dist = {key(framed): 0}; layer = [framed]
    for d in range(1, R + 1):
        nxt = []
        for M in layer:
            for k in range(n):
                N = mutate(M, k, n); kk = key(N)
                if kk not in dist: dist[kk] = d; nxt.append(N)
        layer = nxt
    # walk along the pair-move word
    walk = [framed]; seq = []
    for p in word_pairs:
        for v in (2 * p, 2 * p + 1):
            if len(seq) >= R: break
            seq.append(v); walk.append(mutate(walk[-1], v, n))
    res = [(k, dist.get(key(walk[k]))) for k in range(len(walk))]
    return len(dist), seq, res

def negation_check(E, word_pairs, a_pairs):
    B = opp_pair_quiver(E); n = len(B)
    a = [x for x in a_pairs for _ in range(2)]
    M = [row[:] for row in B] + [a[:], [-x for x in a]]
    ok = True
    for p in word_pairs:
        M = mutate(mutate(M, 2 * p, n), 2 * p + 1, n)
        ok &= (M[n] == [-x for x in M[n + 1]]) and any(M[n])
    return ok

if __name__ == "__main__":
    R = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    es = [int(x) for x in sys.argv[2].split(',')] if len(sys.argv) > 2 else [2, 3]
    for e in es:
        E = [[0, e], [-e, 0]]
        word = [0, 1] * 20
        print(f"4-cycle weight {e}: a,-a stay negatives along 40 pair moves:", negation_check(E, word, [1, 2]))
        size, seq, res = run(E, word, R)
        print(f"  BFS radius {R}: {size} seeds; walk {''.join(map(str, seq))}")
        print("  (step, exchange-graph distance):", res)
        bad = [k for k, d in res if d is not None and d < k]
        print("  monotone through step", R, ":", not bad, "" if not bad else f"first shortcut at step {bad[0]}")

def run_frozen(E, word_pairs, a_pairs, R):
    """BFS in the mutation graph of Q itself = P plus two frozen rows a, -a (Burcroff-Neville's eventual version)."""
    B = opp_pair_quiver(E); n = len(B)
    a = [x for x in a_pairs for _ in range(2)]
    Q = [row[:] for row in B] + [a[:], [-x for x in a]]
    dist = {key(Q): 0}; layer = [Q]
    for d in range(1, R + 1):
        nxt = []
        for M in layer:
            for k in range(n):
                N = mutate(M, k, n); kk = key(N)
                if kk not in dist: dist[kk] = d; nxt.append(N)
        layer = nxt
    walk = [Q]
    for p in word_pairs:
        for v in (2 * p, 2 * p + 1):
            if len(walk) > R: break
            walk.append(mutate(walk[-1], v, n))
    return len(dist), [(k, dist.get(key(walk[k]))) for k in range(len(walk))]
