"""Exact checks of the permutation certificates in improved-gadget-3.txt lines ~23990-24250 (five-norm problem)."""
def P(cycles, n=5):
    p = list(range(n + 1))
    for c in cycles:
        for i, x in enumerate(c): p[x] = c[(i + 1) % len(c)]
    return tuple(p)
def check(conv):
    if conv == "right":   # (p*q)(x) = p(q(x))
        mul = lambda p, q: tuple(p[q[i]] for i in range(len(p)))
    else:                 # left-to-right: apply p first
        mul = lambda p, q: tuple(q[p[i]] for i in range(len(p)))
    inv = lambda p: tuple(sorted(range(len(p)), key=lambda i: p[i]))
    def word(*xs):
        r = tuple(range(len(xs[0])))
        for x in xs: r = mul(r, x)
        return r
    comm = lambda x, y: word(x, y, inv(x), inv(y))
    def cyc(p):
        seen, out = set(), []
        for i in range(1, len(p)):
            if i in seen or p[i] == i: continue
            c, j = [], i
            while j not in seen: seen.add(j); c.append(j); j = p[j]
            out.append(tuple(c))
        return out
    def gens(T, G):
        a = G; b = word(T, T, G, inv(T), inv(T)); c = word(T, G, inv(T)); d = word(inv(T), G, T)
        return a, b, c, d
    e = lambda n: tuple(range(n + 1))
    res = []
    for name, T, G, n in [("del periodicity", P([(1, 2), (3, 4, 5)]), P([(2, 3)]), 5),
                          ("del [a,cd]", P([(1, 2, 3, 4)], 4), P([(2, 3, 4)], 4), 4),
                          ("del [a,dc]", P([(1, 2, 3, 4)], 4), P([(2, 4, 3)], 4), 4)]:
        a, b, c, d = gens(T, G)
        T4 = word(T, T, T, T)
        rel = {"[T^4,G]": comm(T4, G) == e(n), "[a,cd]": comm(a, word(c, d)) == e(n), "[a,dc]": comm(a, word(d, c)) == e(n)}
        res.append((name, rel, cyc(comm(word(c, d), word(a, b)))))
    T, G = P([(1, 2, 3, 4)], 4), P([(2, 4, 3)], 4)
    a, b, c, d = gens(T, G)
    w = comm(c, comm(d, a))
    thw = comm(inv(d), comm(inv(c), inv(a)))   # theta: T->T^-1, G->G^-1 gives a->a^-1, c->d^-1, d->c^-1
    res.append(("cubic w=[c,[d,a]]", {"w": cyc(w), "theta(w)": cyc(thw), "theta(w)w=1": word(thw, w) == e(4)},
                cyc(comm(a, comm(c, d)))))
    return res
for conv in ("right", "left"):
    print("== convention:", conv)
    for r in check(conv): print("  ", r)
