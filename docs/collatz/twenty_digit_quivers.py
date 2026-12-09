#!/usr/bin/env python3
"""Export the 198-vertex Collatz-cycle pair of TWENTY-DIGITS.md."""

import argparse
from itertools import combinations_with_replacement
import json
import sys

from cyclic_shift_quivers import address, reduce_word
from short_norm_quivers import (
    IDENTITY, conjugate, conjugation, evaluate, inverse_word, multiply, power, two_row_matrix,
)

# The parent group is generated projectively by the shear U and the involution J.
PARENT_LETTERS = ((1, 1, 0, 1), (-1, 1, -2, 1))
SWAP = 7
AXIS_POSITIONS = (3, -1, -2)
RULE_POSITIONS = (-6, -5, -1, -4, -3, -2)
RULE_SIGNS = (-1, 1, 1, 1, -1, -1)
SCALES = (27, 29)
RIGHT_ROW = (1, 2)
LEFT_COLUMNS = ((-93259, -187774), (-209907, -422641))


# Words for S, R, Y1, Y2, Y3, B, T over U and J.
PARENT_WORDS = (
    (1, 1, 1, 1, 1, 1),
    (-1, -1, -2, -1, 2, 1, 1),
    (-1, -2, -1, -1, 2, 1),
    (-1, -1, -2, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, -2, 1, 2, 1, 1),
    (-1, -2, -1, 2, -1, 2, -1, 2, 2, 1),
    (-1, -1, -1, -2, 1, 2, 1, 1, 1),
    (2,),
)

CROSS_SIGNS = (
    (-1, -1),
    (-1, 1),
    (-1, 1),
    (-1, 1),
    (-1, -1),
    (-1, -1),
    (1, 1),
    (1, 1),
    (1, 1),
    (1, -1),
    (1, -1),
    (1, -1),
    (1, -1),
    (1, 1),
    (1, 1),
    (1, 1),
    (1, -1),
    (1, -1),
    (-1, 1),
    (-1, 1),
    (-1, -1),
)

RELATOR_ROTATIONS = (2, 7, 1, 20, 26, 4, 7, 8, 11, 10, 6, 5, 13, 8, 12, 20, 7, 17, 1)

# Normals after cyclic rotation of the relators and twisted conjugation.
RELATOR_NORMAL_WORDS = (
    (-2, -3, -5, 3, 5, -7, -2),
    (1, 1, 1, 1, 1, 1, -5, -1, -1, -1, -1, -1, -1, 2, -7, -1, -1, -1, -1, -1, -1, -5, -5, 1, 1, 1, 1, 1, 1, 2),
    (1, 1, 1, 1, 1, 1, 2, 6, -2, -1, -1, -1, -1, -1, -1, 2, 1, 1, 1, 1, 1, 1, 2, -6, -2, -7, 1, 1, 1, 1, 1, 1, 2),
    (1, 1, 1, 1, 1, -5, -1, -1, -1, -1, -1, -2, 1, 1, 1, 1, 1, 5, 5, -1, -1, -1, -1, -7, 1, -2),
    (1, 1, 1, 1, 1, -5, 2, 6, -2, 5, -7, 1, 1, 1, 1, 1, -2, -1, -1, -1, -1, -1, -2, 6, 2, 1, 1, 1, 1, 1, 2),
    (1, 1, 1, -3, -3, -3, -5, -7, 1, 2, -1, -5, -3, -3, 1, -2, 1, 1),
    (-3, -3, 1, 2, -1, 3, 1, -2, 7, 1),
    (1, 3, -4, -4, -3, -7, 1, 2, -1, 3, -4, -3, 1, -2),
    (1, -3, 2, -6, -2, 3, -1, 2, 1, 3, 4, 2, 6, -2, -4, -3, -7, 1, 2),
    (1, 1, 1, 1, 3, -5, -7, 1, 1, 1, 1, 2, -1, -1, -1, -1, -5, 3, 3, 1, 1, 1, 1, -2),
    (1, 1, 1, 1, 3, 3, 3, -1, -1, -1, -1, 2, -7, -1, -1, -1, -1, 3, 3, 1, 1, 1, 1, 2),
    (1, 1, 1, 1, 3, 3, 4, 4, -3, -3, -1, -1, -1, -1, -7, -2, -1, -1, -1, -1, 4, 1, 1, 1, 1, 2),
    (1, 1, 1, 1, 3, 3, 4, 2, -6, -2, -4, -3, -3, -1, -1, -1, -1, 2, 1, 1, 1, 1, 2, 6, -2, -7, 1, 1, 1, 1, 2),
    (1, 1, 1, -5, -1, -1, -1, -2, 1, 1, 1, -7, -5, 1, 1, 1, -2),
    (1, 1, 1, -4, -4, -1, -1, -7, 1, -2, -1, -1, -1, -4, -4, -4, -4, 1, 1, 1, 2),
    (1, 1, 1, -4, 2, -6, -2, 4, -1, -1, -1, 2, 1, 1, 1, -4, 2, 6, -2, 4, -7, 1, 1, 1, 2),
    (-1, -1, -1, -1, -1, -2, 1, 1, 5, -7, 1, 1, -2, -1, -1, 5, -1, -1, -1),
    (1, 1, 4, 2, -6, -2, -4, -1, -1, 2, 1, 1, -5, 4, 2, 6, -2, -4, -7, -5, 1, 1, 2),
    (1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 2, 6, -2, -4, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 4, 2, -6, -2, -4, -7, -1, -1),
)

def commutator_word(left, right):
    return [*left, *right, *inverse_word(left), *inverse_word(right)]


def substitute(word, encoding):
    expanded = []
    for letter in word:
        spelling = encoding[abs(letter) - 1]
        expanded.extend(spelling if letter > 0 else inverse_word(spelling))
    return reduce_word(expanded)


def cyclic_reduce(word):
    reduced = reduce_word(word)
    while reduced and reduced[0] == -reduced[-1]:
        reduced = reduced[1:-1]
    return reduced


def encoding():
    diagonal, current, clock = [
        (abs(index) + 2) * (1 if index > 0 else -1) for index in AXIS_POSITIONS
    ]
    # Logical translations a, x, h, the zero label b, six rules, then c.
    names = [[diagonal, -current], [current], [clock], [2, 6, -2]]
    names.extend(address(1, pos, 2 * sign) for pos, sign in zip(RULE_POSITIONS, RULE_SIGNS, strict=True))
    names.append([1] * 13)
    return names


def graph_relators():
    # Write the label at (m,x,h) as b_w with w = H^(h-1) A^(m-3) X^(x-3).
    # Only A and X have a commutation relator.
    diagonal = [1, 2]

    def label(translation):
        return [*inverse_word(translation), 4, *translation]

    def conjugate_word(by, word):
        return [*by, *word, *inverse_word(by)]

    relators = [commutator_word([1], [2])]
    for letter, bit in ((5, 0), (6, 1)):
        relators.extend((
            conjugation(letter, diagonal, diagonal * 2),
            conjugation(letter, [4], label(diagonal * bit)),
        ))

    # (rule, x modulus, x multiplier, source offset, target offset,
    #  source clock multiplier, target clock multiplier, clock offsets,
    #  multiple of x used in the relation on the candidate translation).
    for rule, x_from, x_to, source_x, target_x, h_from, h_to, source_h, target_h, shear in (
        (7, 2, 1, 1, -1, 2, 1, 1, 0, -1),
        (8, 2, 3, 0, 2, 1, 2, 0, 1, 1),
    ):
        def x_power(exponent):
            return [2 if exponent >= 0 else -2] * abs(exponent)

        relators.extend((
            conjugation(rule, [1, *x_power(x_from * shear)], [1, *x_power(x_to * shear)]),
            conjugation(rule, x_power(x_from), x_power(x_to)),
            conjugation(rule, conjugate_word(x_power(-source_x), [3] * h_from),
                        conjugate_word(x_power(-target_x), [3] * h_to)),
            conjugation(rule, label([3] * source_h + x_power(source_x)),
                        label([3] * target_h + x_power(target_x))),
        ))

    relators.extend((
        conjugation(9, diagonal, diagonal),
        conjugation(9, [3, 3], [3, 3, 3, 3]),
        conjugation(9, label([-3]), label([-3])),
        conjugation(10, diagonal, diagonal),
        conjugation(10, label([3]), label([3, *diagonal])),
        conjugation(11, label([3]), label([3])),
    ))
    return relators


def detector_word():
    return [SWAP, *commutator_word([6], commutator_word([1] * 13, [6])), -SWAP]


def build_frame():
    letters = [evaluate(PARENT_LETTERS, word) for word in PARENT_WORDS]
    shift, rule = letters[:2]
    swap = letters[-1]
    normals = [IDENTITY, swap, *letters[:-1]]
    normals.append(multiply(swap, evaluate((power(shift, 13), rule), (1, 2, -1, -2))))
    for (left, right), (a, b) in zip(combinations_with_replacement(letters[:-1], 2), CROSS_SIGNS, strict=True):
        normals.append(multiply(power(left, a), conjugate(swap, power(right, b))))
    normals.extend(evaluate(letters, word) for word in RELATOR_NORMAL_WORDS)
    assert len(normals) == 49
    return normals, evaluate(letters, detector_word())


def data_vectors(transform):
    a, b, c, d = transform
    u, v = RIGHT_ROW
    columns = [(a * x + b * y, c * x + d * y) for x, y in LEFT_COLUMNS]
    return [(x * u, x * v, y * u, y * v) for x, y in columns]


def export(target):
    normals, detector = build_frame()
    transformation = detector if target else IDENTITY
    return two_row_matrix(normals, transformation, data_vectors=data_vectors(transformation), scales=SCALES)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=("source", "target"))
    args = parser.parse_args()
    matrix = export(args.kind == "target")
    sys.stdout.write("[\n")
    for i, row in enumerate(matrix):
        suffix = ",\n" if i + 1 < len(matrix) else "\n"
        sys.stdout.write(json.dumps(row, separators=(",", ":")) + suffix)
    sys.stdout.write("]\n")


if __name__ == "__main__":
    main()
