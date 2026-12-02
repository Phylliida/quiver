"""Exact checks for improved-gadget-3.txt lines 24386-27407 and collatz quiver.txt lines 19989-22101 (2026-12-01)."""
from itertools import product
def P(cycles, n=4):
    p = list(range(n + 1))
    for c in cycles:
        for i, x in enumerate(c): p[x] = c[(i + 1) % len(c)]
    return tuple(p)
def cyc(p):
    seen, out = set(), []
    for i in range(1, len(p)):
        if i in seen or p[i] == i: continue
        c, j = [], i
        while j not in seen: seen.add(j); c.append(j); j = p[j]
        out.append(tuple(c))
    return out
for conv in ("right", "left"):
    mul = (lambda p, q: tuple(p[q[i]] for i in range(len(p)))) if conv == "right" else (lambda p, q: tuple(q[p[i]] for i in range(len(p))))
    inv = lambda p: tuple(sorted(range(len(p)), key=lambda i: p[i]))
    W = lambda *xs: __import__('functools').reduce(mul, xs)
    comm = lambda x, y: W(x, y, inv(x), inv(y))
    # spare-root S4 counterexample: theta on F(c,d): c -> d^-1, d -> c^-1 (reverses words)
    c, d = P([(3, 4)]), P([(1, 2, 3)])
    U, V = W(c, d), W(d, c)
    thU, thV = W(inv(d), inv(c)), W(inv(c), inv(d))   # theta(cd) = d^-1 c^-1 ; theta(dc) = c^-1 d^-1
    k = comm(U, V); thk = comm(thU, thV)
    w = W(U, k, inv(U)); thw = W(thU, thk, inv(thU))
    s = W(w, inv(thw)); ths = W(thw, inv(w))
    tau = lambda x_cd: None
    # tau = swap c<->d: tau(s) computed by substituting c<->d in the word s = w theta(w)^-1
    Ut, Vt = V, U; thUt, thVt = thV, thU
    kt = comm(Ut, Vt); thkt = comm(thUt, thVt)
    wt = W(Ut, kt, inv(Ut)); thwt = W(thUt, thkt, inv(thUt)); st = W(wt, inv(thwt))
    print(conv, "| s =", cyc(s), "theta(s)=s^-1:", ths == inv(s), "| c s c^-1 =", cyc(W(c, s, inv(c))), "tau(s) =", cyc(st),
          "| [s,U] =", cyc(comm(s, U)))
    # square counterexample
    Vq, Wq = P([(1, 2)]), P([(1, 2, 3, 4)]); q = W(Wq, Wq)
    e = tuple(range(5))
    print(conv, "| q =", cyc(q), "q^2=1:", W(q, q) == e, "[q,W]=1:", comm(q, Wq) == e, "[V,[V,q]]=1:", comm(Vq, comm(Vq, q)) == e)
# Phi (pure Python)
def mm(A, B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def det(M):
    if len(M) == 1: return M[0][0]
    return sum((-1)**j * M[0][j] * det([r[:j] + r[j+1:] for r in M[1:]]) for j in range(len(M)))
Phi = [[2,-1,0,0],[1,0,0,0],[1,-1,1,0],[-1,1,0,1]]
N = [[Phi[i][j] - (i == j) for j in range(4)] for i in range(4)]
print("det Phi =", det(Phi), " (Phi-I)^2 == 0:", all(x == 0 for r in mm(N, N) for x in r))
u, v = (1,-1,0), (1,1,-1)
dot = lambda a, b: sum(x*y for x, y in zip(a, b))
cross = (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])
print("u.v", dot(u, v), "|u|^2", dot(u, u), "|v|^2", dot(v, v), "u x v", cross)
# even-norm obstruction over F2^3
ev = [x for x in product((0,1), repeat=3) if sum(x) % 2 == 0 and any(x)]
print("orthogonal pairs of distinct nonzero even vectors mod 2:", [(a, b) for a in ev for b in ev if a < b and sum(i*j for i, j in zip(a, b)) % 2 == 0])
# transducer table d + 2c' = 3b + c
tab = {(0,0):(0,0),(0,1):(1,1),(1,0):(1,0),(1,1):(0,2),(2,0):(0,1),(2,1):(1,2)}
print("transducer table consistent:", all(dd + 2*cc == 3*b + c for (c, b), (dd, cc) in tab.items()))
def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def odd_step_bits(n):  # simulate: remove LSB 1, process m = n >> 1 with carry 2, flush carry
    m, c, out = n >> 1, 2, []
    while m: b = m & 1; m >>= 1; dd, c = tab[(c, b)]; out.append(dd)
    h = len(bin(c)) - 2 if c else 0
    val = sum(bit << i for i, bit in enumerate(out)) + (c << len(out))
    return val, h
ok = True
for n in range(3, 20000, 2):
    val, h = odd_step_bits(n); ok &= (val == T(n)) and h in (1, 2)
print("transducer computes (3n+1)/2 for odd n < 20000 with final carry of 1-2 bits:", ok)
def count(n):
    steps = instr = 0; peak = n.bit_length()
    while n != 1:
        if n % 2 == 0: instr += 2
        else:
            k = n.bit_length(); _, h = odd_step_bits(n); instr += 4 * k + 3 * h - 1
        n = T(n); steps += 1; peak = max(peak, n.bit_length())
    return steps, instr + 2, peak
for n, exp in [(1,(0,2,1)),(3,(5,38,4)),(7,(11,112,5)),(27,(70,1569,13)),(97,(75,1654,13)),(871,(113,3009,17)),(6171,(165,4995,19))]:
    print(n, "computed (steps, instr incl. final 2, peak bits):", count(n), "claimed:", exp)
