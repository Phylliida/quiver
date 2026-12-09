#!/usr/bin/env python3
"""Check the finite certificates for the 198-vertex Collatz-cycle pair."""

from itertools import combinations
import json
from math import gcd
from pathlib import Path

from check_cyclic_shift import determinant4, folded_rank
from short_norm_quivers import IDENTITY, bil, evaluate, inverse_word, multiply
from twenty_digit_quivers import (
    LEFT_COLUMNS, PARENT_LETTERS, PARENT_WORDS, RELATOR_NORMAL_WORDS, RELATOR_ROTATIONS,
    RIGHT_ROW, SCALES, SWAP, build_frame, cyclic_reduce, data_vectors, encoding, export,
    graph_relators, substitute,
)


def schreier_word(word, sheet):
    """Rewrite a loop with J as the second coset representative."""
    rewritten = []
    for letter in word:
        if abs(letter) == 2:
            sheet = 1 - sheet
        else:
            rewritten.append(letter * (1 + sheet))
    return rewritten


def canonical_conjugacy(word):
    word = cyclic_reduce(word)
    if not word:
        return ()
    return min(tuple(oriented[i:] + oriented[:i])
               for oriented in (word, inverse_word(word)) for i in range(len(oriented)))


def norm(word):
    return [-x for x in word] + word


def mod_rank(matrix, prime):
    rows = [[x % prime for x in row] for row in matrix]
    rank = 0
    for column in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][column]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inverse = pow(rows[rank][column], -1, prime)
        for i in range(rank + 1, len(rows)):
            multiplier = rows[i][column] * inverse % prime
            rows[i] = [(x - multiplier*y) % prime for x, y in zip(rows[i], rows[rank], strict=True)]
        rank += 1
    return rank


def main():
    words = [schreier_word(word, sheet) for word in PARENT_WORDS[:-1] for sheet in (0, 1)]
    assert folded_rank(words) == 12
    assert PARENT_WORDS[-1] == (2,)
    assert multiply(PARENT_LETTERS[1], PARENT_LETTERS[1]) == (-1, 0, 0, -1)
    for relator, rotation, chosen in zip(graph_relators(), RELATOR_ROTATIONS, RELATOR_NORMAL_WORDS, strict=True):
        base = cyclic_reduce(substitute(relator, encoding()))
        if rotation < 0:
            base = inverse_word(base)
        index = abs(rotation) - 1
        assert index < len(base)
        expected = [SWAP, *base[index:], *base[:index]]
        assert canonical_conjugacy(norm(expected)) == canonical_conjugacy(norm(list(chosen)))

    normals, detector = build_frame()
    assert len(normals) == 49
    assert all(a*d - b*c == 1 and c % 2 == 0 for a, b, c, d in [*normals, detector])
    assert all(bil(a, b) % 2 == 0 for a, b in combinations(normals, 2))
    assert any(determinant4(frame) for frame in combinations(normals[:8], 4))
    # Block 2 determines the flip of every other block via a nonzero Gram entry.
    assert all(bil(normals[2], normal) != 0 for i, normal in enumerate(normals) if i != 2)
    assert evaluate(PARENT_LETTERS, (1, 1))[:2] == RIGHT_ROW
    (x, y), (z, w) = LEFT_COLUMNS
    assert x*w != y*z
    assert all(gcd(*(bil(vector, normal) for normal in normals)) == 1
               for vector in data_vectors(IDENTITY))
    assert min(SCALES) * 4 > 100 and gcd(*SCALES) == 1 and min(SCALES) > 1

    source, target = export(False), export(True)
    pairing_indices = range(0, 196, 2)
    pairing = [[source[i][j] for j in pairing_indices] for i in pairing_indices]
    assert mod_rank(pairing, 5) == 98
    for role, matrix in (("source", source), ("target", target)):
        assert len(matrix) == 198 and all(len(row) == 198 for row in matrix)
        assert all(matrix[i][j] == -matrix[j][i] for i in range(198) for j in range(i + 1))
        assert all(min(abs(matrix[i][j]) for j in range(196) if matrix[i][j]) <= 100 for i in range(196))
        peak = max(abs(value) for row in matrix for value in row)
        assert peak == 97_687_749_488_984_708_918 < 10**20
        example = Path(__file__).with_name("examples") / f"cycle_198_{role}.json"
        assert json.loads(example.read_text()) == matrix
        print(f"{role} has 198 vertices and maximum weight {peak:,}")
    assert source != target
    assert all(source[i][:196] == target[i][:196] for i in range(196))


if __name__ == "__main__":
    main()
