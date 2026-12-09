#!/usr/bin/env python3
"""Export the 190-vertex cyclic-shift Collatz pair described in CYCLIC-SHIFT.md."""

import argparse
from itertools import combinations_with_replacement
import json
from math import gcd
import sys

from short_norm_quivers import (
    IDENTITY, LOWER_SHEAR, bil, commutator, conjugate, conjugation,
    evaluate, inverse_word, multiply, power, translation, two_row_matrix,
)

PARENT_LETTERS = ((1, 1, 0, 1), LOWER_SHEAR)
# Words for S, R, D, X, T, respectively, over the two parent shears.
LETTER_WORDS = (
    (1, -2, 1, -2, 1, -2),
    (1, 2, -1),
    (2, 2, 2),
    (2, -1, -2),
    (-1, 2, -1, 2, -1, 2, -1, 2),
)

AXIS_POSITIONS = (3, 1, 2)
RULE_POSITIONS = (3, -3, 1, -2, 2, -1)
RULE_SIGNS = (1, 1, -1, -1, -1, -1)
LABEL_POSITIONS = (1, 5, -2, 3, 4)
GOAL_POSITION = 10

# One rotation of a cyclically reduced spelling for each relator.
ROTATIONS = (
    -11, -8, 8, -20, 20, -20, 24, -17, 13, 16, 20, -19, -13,
    -15, 18, 22, -17, -20, 18, 32, -40, 16, -4, -4, 21, -19,
)

CROSS_SIGNS = (
    (1, -1, -1), (1, -1, -1), (-1, -1, 1), (1, -1, -1), (1, -1, -1),
    (-1, -1, 1), (1, -1, -1), (1, 1, -1), (1, 1, -1), (1, -1, -1),
)

RIGHT_ROW = (-3, 1)
LEFT_COLUMNS = ((-29606, 52251), (-87457, 154351))


def reduce_word(letters):
    reduced = []
    for letter in letters:
        if reduced and reduced[-1] == -letter:
            reduced.pop()
        else:
            reduced.append(letter)
    return reduced


def address(shift, index, content):
    path = [shift if index > 0 else -shift] * abs(index)
    return path + [content] + inverse_word(path)


def graph_relators():
    # The third coordinate below is the clock minus one. The first two
    # coordinates are m - 3 and x - m. Name four labels and the goal.
    candidate = (1, 0, 0)
    even_source = (0, 1, 1)
    even_target = (0, -1, 0)
    odd_target = (0, 2, 1)
    zero_clock = (0, 0, -1)
    goal = (0, 0, 1)

    def label(point):
        displacement = translation(point)
        return inverse_word(displacement) + [4] + displacement

    names = {candidate: 12, even_source: 13, odd_target: 14, zero_clock: 15, goal: 16}
    diagonal = (1, 0, 0)
    enumeration = ((diagonal, (2, 0, 0)),)
    rules = (
        (enumeration, [4], [4]),
        (enumeration, [4], [12]),
        ((((1, -1, 0), (1, -1, 0)), ((0, 2, 0), (0, 1, 0)), ((0, 0, 2), (0, 0, 1))),
         [13], label(even_target)),
        ((((1, -1, 0), (1, -1, 0)), ((0, 2, 0), (0, 3, 0)), ((0, 0, 1), (0, 0, 2))),
         [4], [14]),
        (((diagonal, diagonal), ((0, 0, 2), (0, 0, 4))), [15], [15]),
        (((diagonal, diagonal),), [16], [-1, 16, 1]),
    )
    relators = [conjugation(i, [j], [j]) for i, j in ((1, 2), (1, 3), (2, 3))]
    for letter, (basis, source, target) in enumerate(rules, 5):
        for source_vector, target_vector in basis:
            relators.append(conjugation(letter, translation(source_vector), translation(target_vector)))
        relators.append(conjugation(letter, source, target))
    relators.append(conjugation(11, [16], [16]))
    for point, letter in names.items():
        relators.append([letter] + inverse_word(label(point)))
    return relators


def build_frame():
    letters = [evaluate(PARENT_LETTERS, word) for word in LETTER_WORDS]
    shift, rule, _, spare, swap = letters
    encoding = [address(3, index, 4) for index in AXIS_POSITIONS]
    encoding.append(address(2, LABEL_POSITIONS[0], 4))
    for position, sign in zip(RULE_POSITIONS, RULE_SIGNS, strict=True):
        encoding.append(address(1, position, 2 * sign))
    encoding.append([1] * 7)
    encoding.extend(address(2, index, 4) for index in LABEL_POSITIONS[1:])
    encoding.append(address(3, GOAL_POSITION, 4))

    # Reorder I, R, D to expose a positive triangle for the pairing theorem.
    normals = [IDENTITY, letters[1], letters[2], letters[4], letters[0], letters[3]]
    normals.extend(multiply(power(swap, 2), letter) for letter in letters[:-1])
    clock = power(shift, 7)
    normals.append(multiply(swap, commutator(clock, rule)))
    for (left, right), (a, b, c) in zip(combinations_with_replacement(letters[:-1], 2), CROSS_SIGNS, strict=True):
        normals.append(multiply(power(left, a), conjugate(power(swap, c), power(right, b))))
    for relator, rotation in zip(graph_relators(), ROTATIONS, strict=True):
        expanded = []
        for letter in relator:
            word = encoding[abs(letter) - 1]
            expanded.extend(word if letter > 0 else inverse_word(word))
        reduced = reduce_word(expanded)
        while reduced and reduced[0] == -reduced[-1]:
            reduced = reduced[1:-1]
        if rotation < 0:
            reduced = inverse_word(reduced)
        index = abs(rotation) - 1
        assert index < len(reduced)
        reduced = reduced[index:] + reduced[:index]
        normals.append(multiply(swap, evaluate(letters, reduced)))
    assert len(normals) == 47
    detector = conjugate(swap, commutator(spare, commutator(clock, spare)))
    return normals, detector


def data_vectors(detector):
    u, v = RIGHT_ROW
    a, b, c, d = detector
    vectors = []
    for x, y in LEFT_COLUMNS:
        first = a * x + b * y
        second = c * x + d * y
        vectors.append((first * u, first * v, second * u, second * v))
    return vectors


def export(target):
    normals, detector = build_frame()
    transform = detector if target else IDENTITY
    vectors = data_vectors(transform)
    if not target:
        for vector in vectors:
            assert gcd(*(bil(vector, normal) for normal in normals)) == 1
    return two_row_matrix(normals, transform, data_vectors=vectors)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=("source", "target"))
    opts = parser.parse_args()
    json.dump(export(opts.kind == "target"), sys.stdout, separators=(",", ":"))
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
