# Exact check of the P7 prover answer (prover-output-1.txt): Algorithm D' (no interruptions).
#  (U1) on every input the number of sweeps (incl. a failing one) is <= (1+C(n,2))(1+sum(bl|w|-1));
#       Phi = sum(bl(h)-1) never increases;
#  (U2) on inputs satisfying (H): D' never fails, invariant (6) holds before every move, output obtuse.
# Independent implementation from the definitions in P7-UNINTERRUPTED-DESCENT.md. Integers only.
# Usage: python3 -I p7_check.py SEED SECONDS
import sys, random, time
from math import comb

def bl(h): return h.bit_length()

class Fail(Exception): pass

def form(U, x, y):
    n = len(U)
    return sum(x[i] * U[i][j] * y[j] for i in range(n) for j in range(n) if U[i][j])

def descent(U, w, check6=False):
    """Algorithm D'. Returns (W, sweeps) or raises Fail(sweeps). check6: assert invariant (6)."""
    n = len(U)
    vec = [[(1 if w[l] > 0 else -1) if k == l else 0 for k in range(n)] for l in range(n)]
    slot_of = list(range(n)); at = list(range(n))       # label -> slot, slot -> label
    h = lambda l: sum(w[k] * vec[l][k] for k in range(n))
    c = lambda a, b: form(U, vec[a], vec[b]) + form(U, vec[b], vec[a])
    pri = lambda l: (bl(h(l)), l)
    Phi = lambda: sum(bl(h(l)) - 1 for l in range(n))
    sweeps = 0
    while True:
        # choose a pair
        best = None
        for y in sorted(range(n), key=pri):
            parts = [x for x in range(n) if x != y and pri(x) < pri(y) and c(x, y) > 0]
            if parts:
                x = min(parts, key=lambda x: (abs(slot_of[x] - slot_of[y]), pri(x)))
                best = (x, y); break
        if best is None:
            return [vec[at[s]] for s in range(n)], sweeps
        sweeps += 1
        x, y = best
        if h(x) == h(y): raise Fail(sweeps)
        t, g = (x, y) if h(x) < h(y) else (y, x)
        target = slot_of[g]
        step = 1 if target > slot_of[t] else -1
        while slot_of[t] != target:
            if check6:
                T = t
                s = slot_of[t] + step
                while True:
                    Q = at[s]
                    cq = c(T, Q)
                    assert cq >= 0, ('inv6 nonneg', cq)
                    if h(Q) < h(T): assert cq <= 2, ('inv6 le2', cq)
                    if s == target: break
                    s += step
            z = at[slot_of[t] + step]
            cz = c(t, z)
            phi0 = Phi()
            if cz < 0: raise Fail(sweeps)
            # interchange slots
            st, sz = slot_of[t], slot_of[z]
            slot_of[t], slot_of[z] = sz, st; at[st], at[sz] = z, t
            if cz > 0:
                u, v = (t, z) if h(t) < h(z) else (z, t)
                a, b = h(u), h(v)
                if not (a < b and a * a + b * b > cz * a * b): raise Fail(sweeps)
                if cz == 2 and b < 2 * a:
                    k = a // (b - a)
                    vu, vv = vec[u], vec[v]
                    vec[u] = [(k + 1) * p - k * q for p, q in zip(vu, vv)]
                    vec[v] = [(k + 1) * q - (k + 2) * p for p, q in zip(vu, vv)]
                else:
                    eta = 1 if b > cz * a else -1
                    vec[v] = [eta * (q - cz * p) for p, q in zip(vec[u], vec[v])]
                if h(u) <= 0 or h(v) <= 0: raise Fail(sweeps)
            assert Phi() <= phi0, 'Phi increased'

def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]

def H_input(rng, n):
    """Wild connected acyclic E (Euler), random signed exchanges V of the simple basis: U = V^T E V, w = psi V."""
    while True:
        E = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.6: E[i][j] = -rng.randint(1, 3)
        # connected?
        seen = {0}; stack = [0]
        while stack:
            i = stack.pop()
            for j in range(n):
                if j not in seen and (E[i][j] or E[j][i]): seen.add(j); stack.append(j)
        if len(seen) < n: continue
        # indefinite: some small integer vector with q(x) < 0 (cheap test on random vectors)
        Ssym = [[E[i][j] + E[j][i] for j in range(n)] for i in range(n)]
        indef = any(sum(x[i] * Ssym[i][j] * x[j] for i in range(n) for j in range(n)) < 0
                    for x in ([rng.randint(0, 4) for _ in range(n)] for _ in range(400)))
        if indef: break
    vs = [[1 if k == l else 0 for k in range(n)] for l in range(n)]
    sym = lambda p, q: form(E, p, q) + form(E, q, p)
    for _ in range(rng.randint(2, 4 * n)):
        i = rng.randrange(n - 1)
        p, q = vs[i], vs[i + 1]
        if rng.random() < 0.5:   # (p, q) -> (s_p(q), p)
            vs[i], vs[i + 1] = [b - sym(q, p) * a for a, b in zip(p, q)], p
        else:                    # (p, q) -> (q, s_q(p))
            vs[i], vs[i + 1] = q, [a - sym(p, q) * b for a, b in zip(p, q)]
        if rng.random() < 0.3:
            j = rng.randrange(n); vs[j] = [-a for a in vs[j]]
    V = [[vs[j][i] for j in range(n)] for i in range(n)]          # columns = vs
    U = mul(mul([list(r) for r in zip(*V)], E), V)
    for i in range(n):
        assert U[i][i] == 1 and all(U[i][j] == 0 for j in range(i))
    psi = [rng.randint(1, 50) for _ in range(n)]
    w = [sum(psi[i] * V[i][j] for i in range(n)) for j in range(n)]
    assert all(w)
    return U, w

def main():
    seed, secs = int(sys.argv[1]), float(sys.argv[2])
    rng = random.Random(seed); t0 = time.time()
    st = dict(arb=0, arb_out=0, arb_fail=0, arb_ratio=0.0, H=0, H_ok=0, H_fail=0, maxsweeps=0, maxentry=0)
    while time.time() - t0 < secs:
        n = rng.randint(3, 6)
        # arbitrary input
        U = [[1 if i == j else (rng.randint(-6, 6) if j > i else 0) for j in range(n)] for i in range(n)]
        w = [rng.choice([-1, 1]) * rng.randint(1, 10 ** 6) for _ in range(n)]
        bound = (1 + comb(n, 2)) * (1 + sum(bl(abs(x)) - 1 for x in w))
        st['arb'] += 1
        try:
            W, sw = descent(U, w); st['arb_out'] += 1
        except Fail as e:
            sw = e.args[0]; st['arb_fail'] += 1
        assert sw <= bound, ('U1 violated', U, w, sw, bound)
        st['arb_ratio'] = max(st['arb_ratio'], sw / bound)
        # (H) input
        U, w = H_input(rng, n)
        bound = (1 + comb(n, 2)) * (1 + sum(bl(abs(x)) - 1 for x in w))
        st['H'] += 1
        try:
            W, sw = descent(U, w, check6=True)
        except Fail as e:
            st['H_fail'] += 1
            print('U2 FAIL', U, w, e.args); continue
        assert sw <= bound, ('U1 violated (H)', U, w, sw, bound)
        WT = W  # rows of W are the basis vectors
        Wm = [list(c) for c in zip(*WT)]
        V = mul(mul(WT, U), Wm)
        assert all(V[i][j] <= 0 for i in range(n) for j in range(i + 1, n)), ('not obtuse', U, w)
        st['H_ok'] += 1; st['maxsweeps'] = max(st['maxsweeps'], sw)
        st['maxentry'] = max(st['maxentry'], max(abs(x) for r in U for x in r))
    print(seed, st)

main()
