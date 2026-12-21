# Coordinator check (2026-12-21) of the prover's fixed-exterior cyclic test, cyclic_fixed_exterior(n, arrows, G, u)
# in p11_cyclic.py: is there an exceptional K with K_u >= 1 and G(K) < 0?
# Random collapsed quivers: vertex u = 0 (the mark), the rest acyclic, arbitrary arrows to and from u (cycles only
# through u), planted bidirectional neighbours of u. G is "inherited" in the class the prover names: G(u) in
# {-1, 0, 1, 2}, other entries in {-2..2}, and m_ij >= [-G_i]_+ [G_j]_+ for every ordered pair (arrows added to enforce
# it; the non-u vertices are ordered so that G-negative vertices precede G-positive ones, keeping them acyclic).
# Brute force: all K with entries <= B, K_u >= 1, G(K) < 0, q(K) = 1, generic End = 1 over GF(p).
#   * algorithm NO  and brute force finds a witness  -> refutation (printed, assertion fails);
#   * algorithm YES -> the returned witness must be exceptional with K_u >= 1 and G(K) < 0.
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end


def qform(x, arrows):
    return sum(v * v for v in x) - sum(x[s] * x[h] for s, h in arrows)


def exceptional(x, arrows, rng):
    return qform(x, arrows) == 1 and dim_end(x, arrows, rng) == 1


def instance(rng):
    n = rng.choice([3, 4, 4, 5])
    u = 0
    G = [rng.choice([-1, 0, 1, 2])] + [rng.choice([-2, -1, -1, 0, 0, 1, 1, 2]) for _ in range(n - 1)]
    others = list(range(1, n))
    rng.shuffle(others)
    others.sort(key=lambda v: 0 if G[v] < 0 else (2 if G[v] > 0 else 1))   # negatives first, positives last
    pos = {v: k for k, v in enumerate(others)}
    m = {}
    for a in others:
        for b in others:
            if pos[a] < pos[b] and rng.random() < 0.45:
                m[(a, b)] = rng.choice([1, 1, 2])
    for b in others:
        if rng.random() < 0.5:
            m[(u, b)] = rng.choice([1, 1, 2])
        if rng.random() < 0.5:
            m[(b, u)] = rng.choice([1, 1, 2])
    if rng.random() < 0.3:                      # planted bidirectional neighbour
        b = rng.choice(others)
        m[(u, b)] = max(m.get((u, b), 0), 1)
        m[(b, u)] = max(m.get((b, u), 0), 1)
    for i in range(n):                          # condition m_ij >= [-G_i]_+ [G_j]_+
        for j in range(n):
            if i != j and G[i] < 0 < G[j]:
                m[(i, j)] = max(m.get((i, j), 0), (-G[i]) * G[j])
    arrows = [e for e, k in m.items() for _ in range(k)]
    return n, arrows, G, u


def brute(n, arrows, G, u, B, rng):
    out = []
    for x in product(*[range(1, B + 1) if v == u else range(B + 1) for v in range(n)]):
        if sum(g * c for g, c in zip(G, x)) < 0 and exceptional(x, arrows, rng):
            out.append(x)
    return out


def main(trials=400, seed=53):
    try:
        from p11_cyclic import cyclic_fixed_exterior
    except ImportError as e:
        print('p11_cyclic.cyclic_fixed_exterior not available:', e)
        return
    rng = random.Random(seed)
    stats = dict(total=0, yes=0, no=0, yes_outside_bound=0)
    for _ in range(trials):
        n, arrows, G, u = instance(rng)
        B = 5 if n <= 4 else 4
        res, wit = cyclic_fixed_exterior(n, list(arrows), list(G), u)
        W = brute(n, arrows, G, u, B, rng)
        stats['total'] += 1
        if res:
            stats['yes'] += 1
            assert wit is not None and len(wit) == n, ('YES without a witness', n, arrows, G, wit)
            assert wit[u] >= 1 and sum(g * c for g, c in zip(G, wit)) < 0, ('bad witness signs', n, arrows, G, wit)
            assert exceptional(tuple(wit), arrows, rng), ('witness not exceptional', n, arrows, G, wit)
            if not W:
                stats['yes_outside_bound'] += 1
        else:
            stats['no'] += 1
            if W:
                print('REFUTATION: algorithm says NO, brute-force witness', min(W, key=sum))
                print('  n', n, 'u', u, 'G', G, 'arrows', sorted(arrows))
            assert not W
    print('cyclic_fixed_exterior vs brute force:', stats, 'OK')


if __name__ == '__main__':
    main()
