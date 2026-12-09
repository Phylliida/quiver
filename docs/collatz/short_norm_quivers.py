#!/usr/bin/env python3
"""Export the 190- and 726-vertex Collatz cycle pairs of SHORT-NORMS.md."""

import argparse
from itertools import combinations_with_replacement, product
import json
import sys

IDENTITY = (1, 0, 0, 1)
LOWER_SHEAR = (1, 0, 4, 1)


def inverse_word(word):
    return [-letter for letter in reversed(word)]


def conjugation(letter, source, target):
    return [letter, *source, -letter, *inverse_word(target)]


def translation(vector):
    return [i if n > 0 else -i for i, n in enumerate(vector, 1)
            for _ in range(abs(n))]


def label(vector):
    word = translation(vector)
    return [*inverse_word(word), 4, *word]


def centered_relators():
    """The affine basis images and offsets for CollatzCycle.Centered.presentation."""
    zero = (0, 0, 0)
    basis = (1, 0, 0)
    clock_zero = (0, 0, -1)
    candidate = ((basis, (2, 0, 0)),)
    rules = [
        (candidate, zero, zero),
        (candidate, zero, basis),
        ((((1, -1, 0), (1, -1, 0)), ((0, 2, 0), (0, 1, 0)),
          ((0, 0, 2), (0, 0, 1))), (0, 1, 1), (0, -1, 0)),
        ((((1, -1, 0), (1, -1, 0)), ((0, 2, 0), (0, 3, 0)),
          ((0, 0, 1), (0, 0, 2))), zero, (0, 2, 1)),
        (((basis, basis), ((0, 0, 2), (0, 0, 2))), clock_zero, (0, 0, 1)),
        (((basis, basis),), clock_zero, (1, 0, -1)),
    ]
    relators = [conjugation(i, [j], [j]) for i, j in ((1, 2), (1, 3), (2, 3))]
    for letter, (columns, source, target) in enumerate(rules, 5):
        for source_column, target_column in columns:
            relators.append(conjugation(letter, translation(source_column), translation(target_column)))
        relators.append(conjugation(letter, label(source), label(target)))
        relators.append(conjugation(11, [letter], [letter]))
    relators.append(conjugation(11, label(clock_zero), label(clock_zero)))
    return relators


def multiply(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return a*e + b*g, a*f + b*h, c*e + d*g, c*f + d*h


def inverse(matrix):
    a, b, c, d = matrix
    return d, -b, -c, a


def multiply_all(matrices):
    answer = IDENTITY
    for matrix in matrices:
        answer = multiply(answer, matrix)
    return answer


def power(matrix, exponent):
    if exponent < 0:
        return power(inverse(matrix), -exponent)
    return multiply_all([matrix] * exponent)


def commutator(left, right):
    return multiply_all((left, right, inverse(left), inverse(right)))


def bil(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return a*h - b*g - c*f + d*e


def evaluate(letters, word):
    return multiply_all(letters[i - 1] if i > 0 else inverse(letters[-i - 1]) for i in word)


def cusp(index, sign=1):
    """The conjugate U^index T^sign U^(-index) for the upper unit shear U."""
    return 1 + 4*index*sign, -4*index**2*sign, 4*sign, 1 - 4*index*sign


def conjugate(by, matrix):
    return multiply_all((by, matrix, inverse(by)))


def data_basis(query_matrix):
    a, b, c, d = query_matrix
    return (a, 0, c, 0), (a+b, 0, c+d, 0)


def data_weight(normal, data, normal_count, row):
    return 4 * (2 * normal_count**2 + 5 + 2 * row) * bil(data, normal)


def norm_frame(shift, raw_letters, relator_norms, query_matrix, direction=1):
    """The period-two norms and the two-row matrix of the query."""
    transport = power(shift, direction)
    frame = [IDENTITY, shift, *raw_letters]
    frame.extend(multiply_all((transport, transport, letter)) for letter in raw_letters)
    norm_count = len(frame) + len(relator_norms) + len(raw_letters) * (len(raw_letters) + 1) // 2
    if norm_count % 2 == 0:
        frame.append(IDENTITY)
        norm_count += 1
    basis = data_basis(query_matrix)

    def largest_pairing(normal):
        data = max(abs(data_weight(normal, vector, norm_count, row)) for row, vector in enumerate(basis))
        return max(data, max(abs(bil(normal, other)) for other in relator_norms))

    for left, right in combinations_with_replacement(raw_letters, 2):
        # The three signs all preserve the cross-commutation relation.
        candidates = (
            multiply(power(left, a), conjugate(power(transport, c), power(right, b)))
            for a, b, c in product((1, -1), repeat=3)
        )
        frame.append(min(candidates, key=largest_pairing))
    frame.extend(relator_norms)
    assert len(frame) == norm_count
    return frame, query_matrix


def frame_190(relators, query):
    shift = LOWER_SHEAR
    address = (1, -4, 0, 1)
    gate = conjugate(inverse(address), cusp(2, -1))
    table = cusp(-1)
    zero_label = cusp(1)
    addresses = (-5, -1, -2, 0, 8, -6, -9, 3, -10, -7, -4)
    code = []
    for i, offset in enumerate(addresses):
        item = conjugate(power(address, offset), table)
        if i in (0, 1, 2, 10):
            code.append(commutator(item, gate))
        elif i == 3:
            code.append(zero_label)
        else:
            code.append(item)
    relator_norms = [multiply(shift, evaluate(code, row)) for row in relators]
    detector = commutator(zero_label, evaluate(code, query))
    return norm_frame(shift, [address, gate, table, zero_label], relator_norms,
                      conjugate(shift, detector))


def frame_726(relators, query):
    shift = cusp(-2)
    transport = inverse(shift)
    controls = [LOWER_SHEAR, cusp(1), cusp(-3, -1)]
    parabolics = [cusp(index, sign) for index, sign in (
        (5, 1), (-6, -1), (2, 1), (-4, 1), (7, -1), (3, 1),
        (-7, -1), (-1, 1), (6, -1), (4, 1), (8, 1), (-5, 1),
    )]
    # A shared involution precedes its private letter when this entry is zero.
    order = (0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1)
    groups = (0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2)
    private_letters = []
    for group, side, parabolic in zip(groups, order, parabolics):
        control = inverse(controls[group])
        letter = multiply(parabolic, control) if side else multiply(control, parabolic)
        private_letters.append(letter)
    # Permute indices within each subgroup and invert three of the resulting words.
    index = (1, 2, 3, 4, 11, -5, -7, 8, -9, 6, 10, 12)
    code = []
    for i, g in enumerate(index):
        j = abs(g) - 1
        assert groups[i] == groups[j]
        control, letter = controls[groups[j]], private_letters[j]
        encoded = multiply(letter, control) if order[j] else multiply(control, letter)
        code.append(encoded if g > 0 else inverse(encoded))
    updated = [*relators, [12, *inverse_word(query)]]
    for i, offset, invert in ((12, 2, False), (21, 1, True), (24, 7, False)):
        word = inverse_word(updated[i]) if invert else updated[i]
        updated[i] = word[offset:] + word[:offset]
    relator_norms = [multiply(transport, evaluate(code, word)) for word in updated]
    detector = commutator(code[3], code[11])
    return norm_frame(shift, controls + private_letters, relator_norms,
                      conjugate(transport, detector), direction=-1)


def two_row_matrix(normals, query_matrix, *, data_vectors=None, scales=None):
    """The two-row matrix with the triangle sign pattern."""
    count = len(normals)
    size = 4*count + 2
    matrix = [[0] * size for _ in range(size)]
    for i, v in enumerate(normals):
        for j in range(i + 1, count):
            gram = bil(v, normals[j])
            offset = abs(gram) // 2 + 4 + 2 * (count*i + j)
            for b, d in product(range(2), repeat=2):
                weight = offset - gram // 2 if b == d else offset + gram // 2
                if j < 3 and b:
                    weight = -weight
                for a, c in product(range(2), repeat=2):
                    x, y = 4*i + 2*b + a, 4*j + 2*d + c
                    value = weight if a == c else -weight
                    matrix[x][y], matrix[y][x] = value, -value
    if data_vectors is None:
        data_vectors = data_basis(query_matrix)
    for row, vector in enumerate(data_vectors):
        data_index = 4*count + row
        for i, v in enumerate(normals):
            value = (data_weight(v, vector, count, row) if scales is None
                     else 4 * scales[row] * bil(vector, v))
            for b, a in product(range(2), repeat=2):
                index = 4*i + 2*b + a
                coefficient = -value if b else value
                matrix[data_index][index], matrix[index][data_index] = coefficient, -coefficient
    return matrix


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vertices", type=int, choices=(190, 726))
    parser.add_argument("kind", choices=("source", "target"))
    args = parser.parse_args()
    relators = centered_relators()
    query = [11, 4, -11, -4]
    build_frame = frame_190 if args.vertices == 190 else frame_726
    normals, query_matrix = build_frame(relators, query)
    matrix = two_row_matrix(normals, query_matrix if args.kind == "target" else IDENTITY)
    json.dump(matrix, sys.stdout, separators=(",", ":"))
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
