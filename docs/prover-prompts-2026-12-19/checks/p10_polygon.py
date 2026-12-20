"""Polynomial TLP recognition on a connected quiver of type A.

`triangulation(B)` reconstructs a polygon with one labelled diagonal per
vertex. `tlp_type_a(B, order)` tests the order by comparing lifted endpoints.
Both raise ValueError outside the family. Vertices and labels start at zero.
"""

from itertools import combinations


def triangulation(B):
    """Return diagonals by label, each as a sorted pair in range(len(B)+3)."""
    n = len(B)
    if not n or any(len(row) != n for row in B):
        raise ValueError("expected a nonempty square matrix")
    labels = range(n)
    for i in labels:
        for j in labels:
            if B[i][j] != -B[j][i] or B[i][j] not in (-1, 0, 1):
                raise ValueError("expected a skew-symmetric matrix with unit arrows")

    # The cyclic order of the sides on a face is opposite its arrow cycle.
    # None denotes a boundary side. An internal side occurs on two faces.
    faces = []
    unused = {(i, j) for i, j in combinations(labels, 2) if B[i][j]}
    for i, j, k in combinations(labels, 3):
        if not (B[i][j] and B[j][k] and B[k][i]):
            continue
        if B[i][j] != B[j][k] or B[i][j] != B[k][i]:
            raise ValueError("a support triangle must be cyclic")
        for edge in ((i, j), (j, k), (i, k)):
            if edge not in unused:
                raise ValueError("two triangles contain a common arrow")
            unused.remove(edge)
        faces.append((i, k, j) if B[i][j] > 0 else (i, j, k))
    for i, j in sorted(unused):
        faces.append((i, None, j) if B[i][j] > 0 else (j, None, i))

    incident = [[] for _ in labels]
    for face_id, face in enumerate(faces):
        for side in face:
            if side is not None:
                incident[side].append(face_id)
    for i in labels:
        if len(incident[i]) > 2:
            raise ValueError("a side belongs to at most two faces")
        while len(incident[i]) < 2:
            incident[i].append(len(faces))
            faces.append((i, None, None))
    if len(faces) != n + 1:
        raise ValueError("the dual graph must be a tree")

    # Walk around the polygon. Each diagonal bounds one consecutive interval
    # of exterior sides on the side of the tree away from the root face.
    seen = {0}
    diagonals = [None] * n
    boundary = 0
    stack = [(0, side, None) for side in reversed(faces[0])]
    while stack:
        parent, side, start = stack.pop()
        if side is None:
            boundary += 1
        elif start is not None:
            diagonals[side] = tuple(sorted((start, boundary % (n + 3))))
        else:
            left, right = incident[side]
            child = right if left == parent else left
            if child in seen:
                raise ValueError("the dual graph contains a cycle")
            seen.add(child)
            face = faces[child]
            i = face.index(side)
            stack.append((parent, side, boundary))
            stack.append((child, face[(i + 2) % 3], None))
            stack.append((child, face[(i + 1) % 3], None))
    if len(seen) != n + 1:
        raise ValueError("the dual graph must be connected")
    return diagonals


def tlp_type_a(B, order):
    """Decide literal TLP and, equivalently here, online TLP."""
    diagonals = triangulation(B)
    n = len(B)
    if sorted(order) != list(range(n)):
        raise ValueError("expected a permutation of the vertex labels")
    pos = [0] * n
    for rank, i in enumerate(order):
        pos[i] = rank

    height = [None] * n
    height[0] = 0
    pending = [0]
    while pending:
        i = pending.pop()
        for j, entry in enumerate(B[i]):
            if not entry:
                continue
            diff = int(pos[i] > pos[j]) - int(diagonals[i] > diagonals[j])
            proposed = height[i] + diff
            if height[j] is None:
                height[j] = proposed
                pending.append(j)
            elif height[j] != proposed:
                return False

    # h(x) <= h(y) + r when x <= T^r y, with T(a,b) = (b,a+N).
    N = n + 3
    for i, (a, b) in enumerate(diagonals):
        for j, (c, d) in enumerate(diagonals):
            for r, lo, hi in ((-1, d-N, c), (0, c, d), (1, d, c+N), (2, c+N, d+N)):
                if a <= lo and b <= hi:
                    if height[i] > height[j] + r:
                        return False
                    break
    return True
