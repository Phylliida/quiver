"""Exact checks of two finite certificates in improved-gadget-3.txt (lines ~19200 and ~22600)."""
def perm(cycles, n):
    p = list(range(n + 1))
    for cyc in cycles:
        for i, x in enumerate(cyc): p[x] = cyc[(i + 1) % len(cyc)]
    return tuple(p)
def mul(p, q):  # p∘q (apply q first) -- we use left-to-right group words: (p*q)(x)=p(q(x))
    return tuple(p[q[i]] for i in range(len(p)))
def inv(p):
    r = [0] * len(p)
    for i, x in enumerate(p): r[x] = i
    return tuple(r)
def comm(x, y): return mul(mul(x, y), mul(inv(x), inv(y)))
def cyc(p):
    seen, out = set(), []
    for i in range(1, len(p)):
        if i in seen or p[i] == i: continue
        c, j = [], i
        while j not in seen: seen.add(j); c.append(j); j = p[j]
        out.append(tuple(c))
    return out
# (1) eight-point model: T -> (7 8), G -> (1 2 3 7)(4 5 6 8)
n = 8; t = perm([(7, 8)], n); g = perm([(1, 2, 3, 7), (4, 5, 6, 8)], n); e = tuple(range(n + 1))
g1 = mul(mul(t, g), inv(t))
c = comm(g, g1); d = comm(g1, c)
print("g1 =", cyc(g1), " c=[g,g1] =", cyc(c), " d=[g1,c] =", cyc(d))
K = {e, c, d, mul(c, d)}
print("K is a Klein four-group:", all(mul(x, y) in K for x in K for y in K) and all(mul(x, x) == e for x in K))
print("conj by t fixes K pointwise:", all(mul(mul(t, x), inv(t)) == x for x in K))
print("conj by g: fixes d, swaps c and cd:", mul(mul(g, d), inv(g)) == d and mul(mul(g, c), inv(g)) == mul(c, d))
s = perm([(1, 3), (4, 6)], n)
print("s=(1 3)(4 6) fixes t, inverts g, fixes K:", mul(mul(s, t), inv(s)) == t and mul(mul(s, g), inv(s)) == inv(g) and all(mul(mul(s, x), inv(s)) == x for x in K))
# image of H_inf = <g_i>: g_i = t^i g t^-i only takes two values (g, g1) since t^2=1; their commutator in K, K normal
print("[g,g1] in K:", c in K, "| K normal in <t,g>:", all(mul(mul(z, x), inv(z)) in K for x in K for z in (t, g)))
# (2) four-point certificate: T -> (1 2 3 4), G -> (1 2 4 3)
n = 4; T = perm([(1, 2, 3, 4)], n); G = perm([(1, 2, 4, 3)], n); e = tuple(range(n + 1))
Gi = lambda i: mul(mul(pw(T, i), G), inv(pw(T, i)))
def pw(x, k):
    r = e
    for _ in range(k % 4 if True else k): r = mul(r, x)
    return r
a, cc, b, dd = Gi(0), Gi(1), Gi(2), Gi(3)
print("\na,c,b,d =", cyc(a), cyc(cc), cyc(b), cyc(dd))
ok = all(mul(Gi(i + 1), Gi(i - 1)) == e and mul(mul(Gi(i + 1), Gi(i + 1)), mul(Gi(i - 1), Gi(i - 1))) == e for i in range(4))
print("G_{i+1}G_{i-1} = 1 and G_{i+1}^2 G_{i-1}^2 = 1 for all i:", ok)
# theta: T->T^-1, G->G^-1 ; alpha: T->GT, G->G^-1.  Evaluate words as permutations via substitution.
def ev(word, Tv, Gv):
    r = e
    for (x, s_) in word:
        v = Tv if x == 'T' else Gv
        r = mul(r, v if s_ > 0 else inv(v))
    return r
# w = [ alpha([T^4,G]), T G T^-1 ]  with [x,y] = x y x^-1 y^-1
alphaT = mul(G, T); alphaG = inv(G)
comm4 = comm(pw(alphaT, 4) if False else mul(mul(mul(alphaT, alphaT), alphaT), alphaT), alphaG)  # alpha([T^4,G]) = [(GT)^4, G^-1]
w = comm(comm4, mul(mul(T, G), inv(T)))
# theta(w): replace T->T^-1, G->G^-1 in the word; theta(alpha([T^4,G])) = [ (G^-1 T^-1)^4 , G ]
thT = inv(T); thG = inv(G)
th_comm4 = comm(mul(mul(mul(mul(thG, thT), mul(thG, thT)), mul(thG, thT)), mul(thG, thT)), inv(thG))
th_w = comm(th_comm4, mul(mul(thT, thG), inv(thT)))
r = mul(w, inv(th_w))
root = mul(mul(inv(G), mul(th_w, inv(w))), mul(G, r))  # theta(Gr) G r with theta(r) = theta(w) w^-1
print("w ->", cyc(w), " theta(w) ->", cyc(th_w), " r ->", cyc(r), " theta(Gr)Gr ->", cyc(root))
