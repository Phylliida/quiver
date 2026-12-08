#!/usr/bin/env python3
"""Casals' plabic fences (arXiv:2608.12484, Def 4.6 = def:quiver_plabicfence, after Casals-Gao) from positive braid
words, their descent grading d_G (§4.6, eq. fence-descent-grading), and graded quiver mutation (Casals Def 2.13,
eqs. (2.2)-(2.4); FPA's EULER-NOTE Lemma 2.2(6)) with balanced 2-cycle cancellation.

A braid word is a list of levels k in 1..m-1 (sigma_k).  Vertical edge e_x at position x (0-based) and level k.
F_e exists iff there is an earlier edge d at the same level (F_e is bounded by d on the left and e on the right).
When F_e is created (scanning left to right):
  (a) if F_d exists: arrow F_d -> F_e;
  (b) d_up = first edge at level k+1 to the right of d; if it lies left of e and F_{d_up} exists: F_e -> F_{d_up};
  (c) d_dn = first edge at level k-1 to the right of d; if it lies left of e and F_{d_dn} exists: F_e -> F_{d_dn}.
Face order: (level, x of the right edge), lexicographic; d_G(a) = 0 if a goes up in this order, 1 otherwise.
"""
import random


def fence_quiver(word):
    L = len(word)
    faces = []                      # (level, x_right, x_left)
    face_at = {}                    # edge position -> face index (face whose right edge it is)
    arrows = []                     # (src face, dst face)
    last = {}
    for x, k in enumerate(word):
        d = last.get(k)
        last[k] = x
        if d is None:
            continue
        fe = len(faces); faces.append((k, x, d)); face_at[x] = fe
        if d in face_at:
            arrows.append((face_at[d], fe))
        for kk in (k + 1, k - 1):
            nxt = next((y for y in range(d + 1, L) if word[y] == kk), None)
            if nxt is not None and nxt < x and nxt in face_at:
                arrows.append((fe, face_at[nxt]))
    n = len(faces)
    order = sorted(range(n), key=lambda f: (faces[f][0], faces[f][1]))
    B = [[0] * n for _ in range(n)]
    for a, b in arrows:
        B[a][b] += 1; B[b][a] -= 1
    return B, faces, order, arrows


def fence_graded(word):
    B, faces, order, arrows = fence_quiver(word)
    pos = {f: i for i, f in enumerate(order)}
    G = {}
    for a, b in arrows:
        G.setdefault((a, b), []).append(0 if pos[a] < pos[b] else 1)
    return B, G


def torus_word(p, q):
    """(sigma_1 ... sigma_{p-1})^q on p strands: closure = T(p, q), link of x^p + y^q."""
    return [k for _ in range(q) for k in range(1, p)]


# ---------------- graded mutation ----------------------------------------------------------------------------------

def graded_mutate(G, n, k, side='L'):
    """Left (or right) graded pre-mutation at k followed by cancellation of 2-cycles in pairs of degree sum 1.
    Returns (G', ok) where ok is False if some 2-cycle could not be cancelled in balanced pairs (then G' keeps the
    leftover opposite arrows, so B(G') != mu_k(B))."""
    for (i, j) in G:
        if (i == k and j == k):
            raise ValueError('loop at k')
    H = {}
    def add(i, j, d):
        H.setdefault((i, j), []).append(d)
    ins = [(i, d) for (i, j), ds in G.items() if j == k for d in ds]
    outs = [(j, d) for (i, j), ds in G.items() if i == k for d in ds]
    for (i, j), ds in G.items():
        if i != k and j != k:
            for d in ds:
                add(i, j, d)
    for (i, da) in ins:
        for (j, db) in outs:
            add(i, j, da + db)
    for (i, da) in ins:                       # a : i -> k  becomes a* : k -> i
        add(k, i, (1 - da) if side == 'L' else -da)
    for (j, db) in outs:                      # b : k -> j  becomes b* : j -> k
        add(j, k, -db if side == 'L' else (1 - db))
    # cancel 2-cycles in balanced pairs
    ok = True
    keys = set(H)
    for (i, j) in list(keys):
        if i >= j or (j, i) not in H:
            continue
        A = sorted(H[(i, j)]); Bd = sorted(H[(j, i)])
        from collections import Counter
        ca, cb = Counter(A), Counter(Bd)
        for v in list(ca):
            m = min(ca[v], cb.get(1 - v, 0))
            ca[v] -= m; cb[1 - v] -= m
        A2 = list((+ca).elements()); B2 = list((+cb).elements())
        if A2 and B2:
            ok = False
        H[(i, j)] = A2; H[(j, i)] = B2
    H = {key: v for key, v in H.items() if v}
    return H, ok


def random_graded_walk(G, n, steps, rng):
    seq = []; oks = []
    for _ in range(steps):
        k = rng.randrange(n)
        G, ok = graded_mutate(G, n, k)
        seq.append(k); oks.append(ok)
    return G, seq, oks
