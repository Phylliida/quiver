"""Coordinator check of P6 Lemmas 1, 2, 5 beyond the compiled run: for random valid lifted configurations z of the
P6(vi) machine, every branch r (applicable, reverse-applicable or not applicable) and both orders ABAB / BABA,
the four-gate mutation word (each gate: positive copy then negative copy) maps B(z) exactly to B(F_r(z)) with
the identity permutation.  Uses the prover's builder only for the matrix B(z); the mutation replay and F_r are
independent.  Usage: python3 -I p6_lemma5.py <builder dir> <trials> <seed>"""
import sys, random, importlib.util
import numpy as np
spec = importlib.util.spec_from_file_location("p6build", sys.argv[1] + "/build.py")
b = importlib.util.module_from_spec(spec); spec.loader.exec_module(b)
trials, seed = int(sys.argv[2]), int(sys.argv[3]); rnd = random.Random(seed)
principal = np.kron(b.site_matrix(), [[1, -1], [-1, 1]])
def F(r, z):
    d, tests, coeff = b.RULES[r]
    t = sum(c * int(np.sign(test @ z)) for test, c in zip(tests, coeff))
    return z + t * d, t
def mutate(M, k):
    c = M[:, k].copy(); r = M[k, :].copy()
    m = int(np.abs(c).max()); assert m * m + int(np.abs(M).max()) < 2**62
    M += np.outer(np.maximum(c, 0), np.maximum(r, 0)) - np.outer(np.maximum(-c, 0), np.maximum(-r, 0))
    M[k, :] = -r; M[:, k] = -c
def word(r, order):
    gates = (2 * r, 2 * r + 1) * 2 if order == "ABAB" else (2 * r + 1, 2 * r) * 2
    for g in gates:
        for off in (0, 2 * b.SITES):
            s = off + 2 * b.WIDTH * g
            yield from range(s, s + 2 * b.WIDTH)
states = [b.q0, b.q1, b.q20, b.q21, b.q3]
stats = {1: 0, -1: 0, 0: 0}; ok = 0
def cases():
    if trials > 0:
        for _ in range(trials):
            z = rnd.choice(states) + rnd.randint(0, 3) * b.r1 + rnd.randint(0, 3) * b.r2
            yield z, rnd.randrange(len(b.RULES)), rnd.choice(["ABAB", "BABA"])
    else:  # targeted: for every branch and order, a z in the domain (t=1) and one in the image (t=-1)
        for r in range(len(b.RULES)):
            for order in ("ABAB", "BABA"):
                for want in (1, -1):
                    while True:
                        z = rnd.choice(states) + rnd.randint(0, 3) * b.r1 + rnd.randint(0, 3) * b.r2
                        if F(r, z)[1] == want: break
                    yield z, r, order
for trial, (z, r, order) in enumerate(cases()):
    z2, t = F(r, z); stats[t] += 1
    assert all(v >= 0 for v in z2) and z2[2:].sum() == 1, "F_r left valid configurations"
    M = b.matrix(z, principal)
    for k in word(r, order): mutate(M, k)
    good = np.array_equal(M, b.matrix(z2, principal))
    ok += good
    print(trial, "z", z.tolist(), "r", r, order, "t", t, "OK" if good else "MISMATCH", flush=True)
print("passed", ok, "/", trial + 1, "t-counts", stats)
