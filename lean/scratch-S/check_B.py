# Sanity check of the words of reduction (B): in the HNN extension K of P * F(a,b) with stable letter t,
# t a t^-1 = b and t (b^-i a b^i) t^-1 = g_i a^-i b a^i (i = 1..k), so g_i = t b^-i a b^i t^-1 a^-i b^-1 a^i.
# Substituting b = t a t^-1 and freely reducing gives the word w_i in {a, t}; check its form and length.
def red(w):
    out = []
    for x in w:
        if out and out[-1] == (x[0], -x[1]): out.pop()
        else: out.append(x)
    return out
inv = lambda w: [(c, -e) for (c, e) in reversed(w)]
pw = lambda w, n: (w * n) if n >= 0 else (inv(w) * (-n))
a, t = [('a', 1)], [('t', 1)]
b = t + a + inv(t)
for i in range(1, 8):
    g = red(t + pw(b, -i) + a + pw(b, i) + inv(t) + pw(a, -i) + inv(b) + pw(a, i))
    expect = red(t + t + pw(a, -i) + inv(t) + a + t + pw(a, i) + inv(t) + inv(t) + pw(a, -i) + t + inv(a) + inv(t) + pw(a, i))
    assert g == expect and len(g) == 4 * i + 10, (i, len(g))
print("w_i = t^2 a^-i t^-1 a t a^i t^-2 a^-i t a^-1 t^-1 a^i, |w_i| = 4i + 10: OK for i = 1..7")
