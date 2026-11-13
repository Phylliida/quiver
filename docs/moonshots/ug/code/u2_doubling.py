"""u2: rank-3 reverse (growth) numbers games from dominant positions, adversarially slow (fire the negative
node whose firing increases ||p||_1 least, or random). Measures, after compressing maximal alternating runs on
pairs with entry 2 (A~1) into one macro-step, the longest stretch of macro-steps during which max|p| does not
double ('doubling time'). Exact integers. usage: u2_doubling.py OUT"""
import sys, json, itertools, random, math

def fire(p, i, A):
    v = p[i]; return [p[k] - v * A[i][k] for k in range(len(p))]

def gcm3(a, b, c): return [[2, -a, -b], [-a, 2, -c], [-b, -c, 2]]

def lorentz(a, b, c): return a * a + b * b + c * c + a * b * c > 4

def compress(seq, A):
    """macro-steps: maximal runs alternating on a pair {i,j} with A_ij = -2 count as one."""
    macros = []; t = 0
    while t < len(seq):
        if t + 1 < len(seq) and A[seq[t]][seq[t + 1]] == -2:
            pair = {seq[t], seq[t + 1]}; u = t + 2
            while u < len(seq) and seq[u] in pair and seq[u] != seq[u - 1]: u += 1
            macros.append(u - 1); t = u
        else:
            macros.append(t); t += 1
    return macros   # index of last firing of each macro

def run(A, p0, L, strat, rng):
    p = list(p0); seq = []; mx = [max(abs(x) for x in p)]
    for _ in range(L):
        neg = [i for i in range(3) if p[i] < 0]
        if not neg: break
        if strat == 'slow': i = min(neg, key=lambda k: sum(abs(x) for x in fire(p, k, A)))
        else: i = rng.choice(neg)
        p = fire(p, i, A); seq.append(i); mx.append(max(abs(x) for x in p))
        if mx[-1] > 1 << 400: break
    mac = compress(seq, A)
    # doubling time over macro-steps: max over s of #macros m>s with mx at macro m < 2*mx at macro s
    M = [mx[0]] + [mx[t + 1] for t in mac]
    worst = 0
    for s in range(len(M)):
        k = s
        while k + 1 < len(M) and M[k + 1] < 2 * M[s]: k += 1
        if k + 1 < len(M): worst = max(worst, k - s)
    return len(seq), len(mac), worst, math.log2(1 + M[-1])

if __name__ == '__main__':
    out = open(sys.argv[1], 'w'); rng = random.Random(7); summary = {}
    for a, b, c in itertools.product(range(6), repeat=3):
        if not (a <= b <= c) or not lorentz(a, b, c): continue
        if (a == 0 and b == 0): continue   # disconnected
        A = gcm3(a, b, c); W = 0; Mm = 0
        for trial in range(200):
            p0 = [-rng.randint(0, 4) for _ in range(3)]
            if not any(p0): p0[rng.randrange(3)] = -1
            strat = rng.choice(['slow', 'random'])
            n, nm, worst, lg = run(A, p0, rng.choice([30, 100, 400]), strat, rng)
            W = max(W, worst); Mm = max(Mm, nm / (lg + 1))
            out.write(json.dumps(dict(ent=(a, b, c), p0=p0, strat=strat, n=n, macros=nm, worst=worst,
                                      log2max=round(lg, 1))) + '\n')
        summary[(a, b, c)] = (W, round(Mm, 2))
        print((a, b, c), 'max doubling time (macros):', W, ' max macros/(log2max+1):', round(Mm, 2), flush=True)
