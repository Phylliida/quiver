#!/usr/bin/env python3
"""Check the free generators, pairing hypotheses and weight bounds of the cyclic-shift pair."""

from itertools import combinations, permutations
from math import gcd

from cyclic_shift_quivers import (
    IDENTITY, LEFT_COLUMNS, LETTER_WORDS, PARENT_LETTERS, RIGHT_ROW,
    bil, build_frame, data_vectors, evaluate, export, reduce_word,
)


def folded_rank(words):
    """Fold a bouquet of word loops in the labelled graph of a free subgroup."""
    edges = set()
    fresh_vertex = 1
    for word in words:
        current = 0
        for index, letter in enumerate(word):
            if index == len(word) - 1:
                following = 0
            else:
                following = fresh_vertex
                fresh_vertex += 1
            if letter > 0:
                edges.add((current, letter, following))
            else:
                edges.add((following, -letter, current))
            current = following

    while True:
        outgoing = {}
        incoming = {}
        for source, label, target in sorted(edges):
            other_target = outgoing.setdefault((source, label), target)
            if target != other_target:
                keep, remove = other_target, target
                break
            other_source = incoming.setdefault((target, label), source)
            if source != other_source:
                keep, remove = other_source, source
                break
        else:
            vertices = {0}
            for source, _, target in edges:
                vertices.update((source, target))
            return len(edges) - len(vertices) + 1
        if remove == 0:
            keep, remove = remove, keep
        edges = {
            (keep if source == remove else source, label, keep if target == remove else target)
            for source, label, target in edges
        }


def determinant4(rows):
    determinant = 0
    for order in permutations(range(4)):
        inversions = sum(order[i] > order[j] for i in range(4) for j in range(i + 1, 4))
        term = (-1)**inversions
        for i, j in enumerate(order):
            term *= rows[i][j]
        determinant += term
    return determinant


def main():
    assert folded_rank([reduce_word(word) for word in LETTER_WORDS]) == 5
    normals, detector = build_frame()
    assert len(normals) == 47
    assert all(a*d - b*c == 1 and a % 4 == d % 4 == 1 and c % 4 == 0
               for a, b, c, d in [*normals, detector])
    assert all(bil(a, b) % 4 == 2 for a, b in combinations(normals, 2))
    assert determinant4(normals[:4]) != 0
    assert all(bil(a, b) > 0 for a, b in combinations(normals[:3], 2))
    assert evaluate(PARENT_LETTERS, (1, -2))[:2] == RIGHT_ROW
    first, second = LEFT_COLUMNS
    assert first[0] * second[1] != first[1] * second[0]
    for vector in data_vectors(IDENTITY):
        assert gcd(*(bil(vector, normal) for normal in normals)) == 1
    source, target = export(False), export(True)
    for role, matrix in (("source", source), ("target", target)):
        assert len(matrix) == 190 and all(len(row) == 190 for row in matrix)
        assert all(matrix[i][j] == -matrix[j][i] for i in range(190) for j in range(i + 1))
        peak = max(abs(value) for row in matrix for value in row)
        assert peak == 678_874_280_250_001_010_052_936
        assert max(abs(value) for row in matrix[-2:] for value in row) < 10**20
        print(f"{role}: {len(matrix)} vertices, maximum weight {peak:,}, data rows under 10^20")
    assert source != target
    assert all(source[i][:188] == target[i][:188] for i in range(188))


if __name__ == "__main__":
    main()
