"""Isolated semidefinite block G (k x k unitriangular, A_G PSD corank >= 2): first-found on the block
alone with psi = chi(delta, .), delta a random real vector of rad(A_G) (so psi kills P = Im(1-c_G),
which is what V does in a planted U).  Ladder 60/120/240; report precision dependence and detector."""
import sys, random, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
import core, sympy
from mpmath import mp, mpf, sqrt

def block_from(vals, k):
    G = [[int(i == j) for j in range(k)] for i in range(k)]
    t = 0
    for i in range(k):
        for j in range(i + 1, k): G[i][j] = vals[t]; t += 1
    return G

def radical(G):
    k = len(G); Gm = sympy.Matrix(G); A = Gm + Gm.T
    R = A.nullspace()
    out = []
    for v in R:
        l = sympy.lcm([x.q for x in v]); out.append([int(x * l) for x in v])
    return out

def psi_delta(G, coeffs, D):
    k = len(G); R = radical(G)
    mp.dps = D + 40
    delta = [sum(coeffs[i] * R[i][j] for i in range(len(R))) for j in range(k)]
    psi = [sum(delta[i] * G[i][j] for i in range(k)) for j in range(k)]
    sc = mpf(10) ** D
    return [int(mp.nint(x * sc)) for x in psi]

if __name__ == '__main__':
    k = int(sys.argv[1]); vals = eval(sys.argv[2]); ntr = int(sys.argv[3]); seed = int(sys.argv[4])
    cap = int(sys.argv[5]) if len(sys.argv) > 5 else 3000
    rng = random.Random(seed); G = block_from(vals, k); R = radical(G)
    tally = {}
    for tr in range(ntr):
        # random irrational coefficients: c_i = sqrt(prime_i) * random rational sign
        ps = [2, 3, 5, 7, 11, 13, 17]
        cf_spec = [(rng.choice([-1, 1]) * rng.randint(1, 9), rng.choice(ps), rng.randint(1, 9)) for _ in R]
        res = []
        for D in (60, 120, 240):
            mp.dps = D + 40
            coeffs = [a * sqrt(mpf(p)) / b if i else mpf(a) / b for i, (a, p, b) in enumerate(cf_spec)]
            psi = psi_delta(G, coeffs, D)
            if min(abs(x) for x in psi) < 10 ** (D // 2): res = None; break
            res.append((D, core.run(G, psi, D, cap=cap, tail=12)))
        if res is None: tally['zero-psi'] = tally.get('zero-psi', 0) + 1; continue
        st = [(i['status'], i['steps']) for _, i in res]
        v = 'halt' if all(x == st[0] for x in st) and st[0][0] != 'cap' else ('CAP' if all(x[0] == 'cap' for x in st) else 'DIFF')
        trip = [i['triple'][0] if i['triple'] else None for _, i in res]
        key = v + ('/tri' if any(t is not None for t in trip) else '/notri')
        tally[key] = tally.get(key, 0) + 1
        if v != 'halt':
            print(vals, cf_spec, core.summarize(res, v), 'lastmoves', res[-1][1]['moves'][-6:], flush=True)
    print('SUMMARY', vals, tally, flush=True)
