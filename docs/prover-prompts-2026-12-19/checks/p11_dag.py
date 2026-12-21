"""Exact lift sets and reachability in the wild DAG examples of P11-REGULAR."""

from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_prefix import lp, run
from p11_transjective import comparisons
from tlp_orders import mut, orient, tup


def build(m, edges):
    a, h, H, Z, K, r, s = range(3 * m, 3 * m + 7)
    root = [[0] * (s + 1) for _ in range(s + 1)]
    arrows = [(r, a), (a, H), (H, s), (h, Z), (Z, K), (K, s)]
    for i in range(m):
        b, c, d = range(3 * i, 3 * i + 3)
        arrows.extend([(a, b), (b, c), (c, d), (d, h)])
    arrows.extend((3 * i + 2, 3 * j) for i, j in edges)
    for u, v in arrows:
        root[u][v], root[v][u] = 1, -1
    root[r][s], root[s][r] = 3, -3
    matrix = root
    for k in (a, *range(3 * m), h, H, Z, K, Z):
        matrix = mut(matrix, k)
    order = (H, r, s, a, *range(3 * m), h, K, Z)
    report = comparisons(matrix, order)
    assert report['transjective'] == {r, s}
    assert report['regular'] == set(range(r))
    assert report['verdict'] is None
    assert {i for i, p in enumerate(report['heights']) if p} == {H, r, s}
    assert orient(matrix, report['reference']) == orient(
        matrix, (a, *range(3 * m), h, H, K, Z, r, s))
    return tup(matrix), orient(matrix, order)


def setup_bits(edges, m):
    # x_i is the cut degree on d_i -> c_i.
    return tuple(int((3 * i + 1, 3 * i + 2) in edges) for i in range(m))


def prefix(m, edges, selected):
    word = list(range(1, 3 * m, 3))
    for i, j in edges:
        d, b = 3 * i + 2, 3 * j
        word.extend((d, b, b, d) if (i, j) in selected else (d,) * 4)
    return word


def query(m, i, j):
    a, h = 3 * m, 3 * m + 1
    b, d = 3 * i, 3 * j + 2
    return a, b, b, a, d, h, h, d


def check(m):
    vertices = range(m)
    edges = tuple(combinations(vertices, 2))
    initial = build(m, edges)
    common = set()
    signatures = set()
    queries = failures = 0
    for bits in product(range(2), repeat=len(edges)):
        selected = {edge for edge, bit in zip(edges, bits) if bit}
        reachable = selected | {(i, i) for i in vertices}
        for k in vertices:
            reachable.update({(i, j) for i, j in product(vertices, repeat=2)
                              if (i, k) in reachable and (k, j) in reachable})
        states = run({initial}, prefix(m, edges, selected))
        assert states and all(map(lp, states))
        common.update(matrix for matrix, _ in states)
        expected = {x for x in product(range(2), repeat=m)
                    if all(x[i] <= x[j] for i, j in selected)}
        assert {setup_bits(o, m) for _, o in states} == expected
        assert len(expected) == len(states)
        stalls = set()
        for i, j in product(vertices, repeat=2):
            end = run(states, query(m, i, j))
            if not end:
                stalls.add((i, j))
            else:
                assert any(map(lp, end))
            queries += 1
        assert stalls == reachable
        signatures.add(frozenset(stalls))
        failures += len(stalls)
    assert len(common) == 1
    print(f'm={m} n={3*m+7} regular={3*m+5} prefixes={2**len(edges)} matrices=1 '
          f'signatures={len(signatures)} queries={queries} stalls={failures} OK')


if __name__ == '__main__':
    check(2)
    check(3)
