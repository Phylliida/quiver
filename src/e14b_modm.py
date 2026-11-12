"""Frames mod m: is the congruence coset Aut(U1)*g0 met by the B_4^± orbit of the standard frame, modulo m?
usage: e14b_modm.py m [m ...]"""
import sys, re
sys.set_int_max_str_digits(100000)
def parse(s):
    return [[int(x) for x in r.split(',')] for r in s.strip().strip('[]').split(';')]
txt = open('out_e14_aut.txt').read()
D = {k: parse(v) for k, v in re.findall(r'(U1|U2|C1|g0|A\d+) = (\[.*?\])', txt, re.S)}
n = 4
def red(A, m): return tuple(tuple(x % m for x in r) for r in A)
def mul(A, B, m): return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(n)) % m for j in range(n)) for i in range(n))
def tr(A): return tuple(zip(*A))
def canon(g, m):
    cols = list(zip(*g))
    out = []
    for c in cols:
        d = tuple((-x) % m for x in c)
        out.append(min(c, d))
    return tuple(zip(*out))
def gram(g, U, m): return mul(mul(tr(g), U, m), g, m)
def sgncanon_gram(G, m):
    # canonical form of a Gram matrix under simultaneous sign changes
    best = None
    for s in range(8):
        d = [1, -1 if s & 1 else 1, -1 if s & 2 else 1, -1 if s & 4 else 1]
        H = tuple(tuple((d[i] * d[j] * G[i][j]) % m for j in range(n)) for i in range(n))
        if best is None or H < best: best = H
    return best
for m in map(int, sys.argv[1:]):
    U1 = red(D['U1'], m); U2 = red(D['U2'], m); C1 = red(D['C1'], m); A3 = red(D['A2'], m); g0 = red(D['g0'], m)
    I = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
    assert gram(g0, U1, m) == U2 and gram(C1, U1, m) == U1 and gram(A3, U1, m) == U1
    # coset
    coset = set(); Ck = I
    while True:
        Al = I
        while True:
            coset.add(canon(mul(mul(Ck, Al, m), g0, m), m))
            Al = mul(Al, A3, m)
            if Al == I: break
        Ck = mul(Ck, C1, m)
        if Ck == I: break
    # orbit
    start = canon(I, m); seen = {start}; st = [start]; hitU2 = 0; grams = set()
    while st:
        g = st.pop()
        G = gram(g, U1, m)
        for i in range(n - 1):
            u = G[i][i + 1]
            for inv in (0, 1):
                E = [list(r) for r in I]
                E[i][i] = 0; E[i + 1][i + 1] = 0; E[i][i + 1] = 1; E[i + 1][i] = 1
                if inv == 0: E[i][i] = (-u) % m
                else: E[i + 1][i + 1] = (-u) % m
                h = canon(mul(g, tuple(map(tuple, E)), m), m)
                if h not in seen: seen.add(h); st.append(h)
    U2c = sgncanon_gram(U2, m)
    withU2 = [g for g in seen if sgncanon_gram(gram(g, U1, m), m) == U2c]
    stab = [g for g in seen if sgncanon_gram(gram(g, U1, m), m) == sgncanon_gram(U1, m)]
    ng = len({sgncanon_gram(gram(g, U1, m), m) for g in seen})
    inter = coset & seen
    print(f"m={m}: orbit {len(seen)} frames, {ng} Gram classes; frames with Gram=U2: {len(withU2)}; with Gram=U1: {len(stab)}; "
          f"coset size {len(coset)}; coset ∩ orbit: {len(inter)}  {'<== U2 NOT in braid orbit (proof)' if not inter else ''}", flush=True)
