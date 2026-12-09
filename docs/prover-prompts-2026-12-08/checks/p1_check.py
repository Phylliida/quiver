"""Coordinator check (NOT a proof) of astraprover's proof of Theorem S (P1):
(a) fence quiver F_{a,b} matches the §2 description; (b) source/sink flips (two batches) transform the horizontal
orientation as claimed, ending at orientation odd->even; (c) the parity mutation gives the square grid B0 with cyclic
squares; (d) tropical maps: M_{0,a} = -R_i on P, f = R_i M_{0,a} = -I on P, and the order of f modulo identity-on-P
equals 2(a+b)/g (b>=3) or a+2 (b=2)."""
import sys, itertools
from math import gcd

def fence(a, b):
    # word (P0 P1)^a, P0 = even levels, P1 = odd levels, levels 1..b-1
    w = []
    for _ in range(a):
        w += [l for l in range(1, b) if l % 2 == 0] + [l for l in range(1, b) if l % 2 == 1]
    prv = {}; last = {}
    for x, l in enumerate(w):
        if l in last: prv[x] = last[l]
        last[l] = x
    V = sorted(prv)
    # label (i,j): i-th face on level j
    cnt = {}; lab = {}
    for f in V:
        l = w[f]; cnt[l] = cnt.get(l, 0) + 1; lab[f] = (cnt[l], l)
    B = {}
    def add(u, v):
        B[(u, v)] = B.get((u, v), 0) + 1; B[(v, u)] = B.get((v, u), 0) - 1
    for e in V:
        for f in V:
            if e == f: continue
            le, lf = w[e], w[f]
            if le == lf and prv[f] == e: add(lab[e], lab[f])
            if lf == le + 1:
                if prv[f] < prv[e] < f < e: add(lab[e], lab[f])
                if prv[e] < prv[f] < e < f: add(lab[f], lab[e])
    verts = sorted(lab.values())
    return verts, B

def rule_quiver(a, b, orient):
    """orient[x] for x=1..a-2: +1 if x -> x+1, -1 if x+1 -> x. Vertical s->t odd to even."""
    verts = [(i, j) for i in range(1, a) for j in range(1, b)]
    B = {}
    def add(u, v):
        B[(u, v)] = B.get((u, v), 0) + 1; B[(v, u)] = B.get((v, u), 0) - 1
    hor = []
    for x in range(1, a - 1):
        hor.append((x, x + 1) if orient[x] > 0 else (x + 1, x))
    ver = []
    for j in range(1, b - 1):
        s, t = (j, j + 1) if j % 2 == 1 else (j + 1, j)
        ver.append((s, t))
    for (x, y) in hor:
        for j in range(1, b): add((x, j), (y, j))
    for (s, t) in ver:
        for i in range(1, a): add((i, s), (i, t))
    for (x, y) in hor:
        for (s, t) in ver: add((y, t), (x, s))
    return verts, B

def clean(B):
    return {k: v for k, v in B.items() if v}

def mutate(verts, B, k):
    nb = {}
    for i in verts:
        for j in verts:
            bij = B.get((i, j), 0)
            if i == k or j == k: nb[(i, j)] = -bij
            else:
                bik, bkj = B.get((i, k), 0), B.get((k, j), 0)
                nb[(i, j)] = bij + max(bik, 0) * max(bkj, 0) - max(-bik, 0) * max(-bkj, 0)
    return clean(nb)

def source_flip(a, b, verts, B, x):
    for t in range(2, b, 2): B = mutate(verts, B, (x, t))
    for s in range(1, b, 2): B = mutate(verts, B, (x, s))
    return B

def sink_flip(a, b, verts, B, x):
    for s in range(1, b, 2): B = mutate(verts, B, (x, s))
    for t in range(2, b, 2): B = mutate(verts, B, (x, t))
    return B

def check(a, b):
    verts, F = fence(a, b)
    o1 = {x: 1 for x in range(1, a - 1)}
    v2, R1 = rule_quiver(a, b, o1)
    ok_fence = clean(F) == clean(R1)
    # BFS-free: go from all-forward to odd->even via flips; orientation odd->even: x odd: x->x+1 (+1), x even: x+1->x (-1)
    target = {x: (1 if x % 2 == 1 else -1) for x in range(1, a - 1)}
    B = clean(R1); orient = dict(o1); ok_flips = True
    # simple greedy: repeatedly flip a source/sink vertex whose flip moves orientation toward target
    def is_source(x, o):  # x in 1..a-1 on path
        return all((o[x - 1] < 0) if x - 1 >= 1 else True for _ in [0]) and ((o[x] > 0) if x <= a - 2 else True) and ((o[x - 1] < 0) if x >= 2 else True)
    def is_sink(x, o):
        return ((o[x] < 0) if x <= a - 2 else True) and ((o[x - 1] > 0) if x >= 2 else True)
    # BFS over orientations using source/sink flips
    from collections import deque
    key = lambda o: tuple(o[x] for x in range(1, a - 1))
    prev = {key(orient): None}; dq = deque([orient])
    while dq:
        o = dq.popleft()
        if o == target: break
        for x in range(1, a):
            for kind in ('src', 'snk'):
                if (kind == 'src' and is_source(x, o)) or (kind == 'snk' and is_sink(x, o)):
                    new = dict(o)
                    if x <= a - 2: new[x] = -new[x]
                    if x >= 2: new[x - 1] = -new[x - 1]
                    if key(new) not in prev:
                        prev[key(new)] = (key(o), x, kind); dq.append(new)
    path = []; cur = key(target)
    while prev.get(cur) is not None:
        pk, x, kind = prev[cur]; path.append((x, kind)); cur = pk
    path.reverse()
    for (x, kind) in path:
        B = source_flip(a, b, verts, B, x) if kind == 'src' else sink_flip(a, b, verts, B, x)
        if kind == 'src' or True:
            pass
    # recompute orientation along path and compare at the end
    orient = dict(target) if (key(target) in prev) else orient
    if clean(B) != clean(rule_quiver(a, b, orient)[1]): ok_flips = False
    reached = orient == target
    # parity mutation (i odd, j even)
    for i in range(1, a, 2):
        for j in range(2, b, 2):
            B = mutate(verts, B, (i, j))
    # square grid check: only horizontal/vertical edges, i+j even: horizontal source & vertical sink
    ok_grid = True
    for (u, v), val in B.items():
        if val > 0:
            (i1, j1), (i2, j2) = u, v
            if abs(i1 - i2) + abs(j1 - j2) != 1 or val != 1: ok_grid = False; continue
            if i1 != i2:   # horizontal: from parity-even vertex
                if (i1 + j1) % 2 != 0: ok_grid = False
            else:          # vertical: into parity-even vertex
                if (i2 + j2) % 2 != 0: ok_grid = False
    return ok_fence, ok_flips and reached, ok_grid, B, verts

def tropical_order(a, b, B0, verts):
    idx = {v: n for n, v in enumerate(verts)}; N = len(verts)
    import numpy as np
    def step_C(B, C, k):
        # C columns = c-vectors (principal coefficients), seed mutation rule
        kk = idx[k]; Cn = C.copy()
        for jv in verts:
            j = idx[jv]
            if jv == k: Cn[:, j] = -C[:, j]
            else:
                bkj = B.get((k, jv), 0)
                Cn[:, j] = C[:, j] + np.maximum(C[:, kk], 0) * max(bkj, 0) - np.maximum(-C[:, kk], 0) * max(-bkj, 0)
        return Cn
    par = lambda t: [v for v in verts if (v[0] + v[1]) % 2 == t % 2]
    # stage t -> t+1 mutates parity t (with B_t = (-1)^t B0)
    C = np.eye(N, dtype=object); B = dict(B0)
    def Rmat(perm):
        M = np.zeros((N, N), dtype=object)
        for v in verts: M[idx[perm(v)], idx[v]] = 1
        return M
    Ri = Rmat(lambda v: (a - v[0], v[1])); Rj = Rmat(lambda v: (v[0], b - v[1]))
    # tropical map matrix on P: rows = c-vectors, i.e. M = C^T
    Ms = []
    t = 0; maxk = 4 * (a + b) + 4
    results = {}
    for stage in range(maxk * a + 1):
        if stage == a:
            M0a = C.T.copy()
            results['M0a=-Ri'] = bool((M0a == -Ri).all() or (M0a == -Ri.T).all())
        # f^k = Ri^k M_{0,ka}: check identity
        if stage > 0 and stage % a == 0:
            k = stage // a
            Fk = (Ri if k % 2 else np.eye(N, dtype=object)).dot(C.T)
            if (Fk == np.eye(N, dtype=object)).all():
                results['order'] = k; break
        for v in par(t):
            C = step_C(B, C, v); B = mutate(verts, B, v)
        t += 1
    return results

if __name__ == '__main__':
    for a in range(2, int(sys.argv[1]) if len(sys.argv) > 1 else 9):
        for b in range(2, a + 1):
            if (a - 1) * (b - 1) < 2: continue
            okf, okfl, okg, B0, verts = check(a, b)
            g = gcd(a, b); pred = 2 * (a + b) // g if b >= 3 else a + 2
            res = tropical_order(a, b, B0, verts)
            print(f'(a,b)=({a},{b}) fence={okf} flips={okfl} grid={okg} M0a=-Ri:{res.get("M0a=-Ri")} order={res.get("order")} predicted={pred}', flush=True)
