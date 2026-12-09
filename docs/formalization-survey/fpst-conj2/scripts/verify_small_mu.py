#!/usr/bin/env python3
"""Verify the positive-isotopy certificates through Milnor number six and for E7, E8, and X9."""

from collections import deque
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from pathlib import Path


def cyclic_word(word):
    if not word:
        return ()
    first_letter = min(word)
    return min(word[cut:] + word[:cut] for cut, letter in enumerate(word) if letter == first_letter)


def artin_moves(word, preserve_bottom_marker=False):
    for i in range(len(word) - 1):
        first, second = word[i:i + 2]
        if abs(first - second) > 1:
            yield word[:i] + (second, first) + word[i + 2:]
        if i + 2 == len(word) or word[i + 2] != first or abs(first - second) != 1:
            continue
        if preserve_bottom_marker and (first, second) == (1, 2):
            continue
        yield word[:i] + (second, first, second) + word[i + 3:]


def circular_moves(word, preserve_bottom_marker=False):
    for cut in range(len(word)):
        for neighbor in artin_moves(word[cut:] + word[:cut], preserve_bottom_marker):
            yield cyclic_word(neighbor)


def cyclic_class(word):
    seed = cyclic_word(word)
    visited = {seed}
    queue = deque([seed])
    while queue:
        for neighbor in circular_moves(queue.popleft()):
            if neighbor not in visited:
                visited.add(neighbor)
                queue.append(neighbor)
    return visited


def full_twist(rank):
    half_twist = tuple(letter for end in range(1, rank)
                       for letter in range(end, 0, -1))
    return half_twist * 2


@cache
def has_full_twist_at_a_cut(rank, word):
    twist = full_twist(rank)
    cuts = {word[cut:] + word[:cut] for cut in range(len(word))}
    visited = set(cuts)
    queue = deque(cuts)
    while queue:
        present = queue.popleft()
        if present[:len(twist)] == twist:
            return True
        for neighbor in artin_moves(present):
            if neighbor not in visited:
                visited.add(neighbor)
                queue.append(neighbor)
    return False


def determinant(entries):
    matrix = [[Fraction(value) for value in row] for row in entries]
    size = len(matrix)
    result = Fraction(1)
    for column in range(size):
        pivot = next((row for row in range(column, size) if matrix[row][column]), None)
        if pivot is None:
            return 0
        if pivot != column:
            matrix[pivot], matrix[column] = matrix[column], matrix[pivot]
            result = -result
        diagonal = matrix[column][column]
        result *= diagonal
        for row in range(column + 1, size):
            multiplier = matrix[row][column] / diagonal
            for j in range(column + 1, size):
                matrix[row][j] -= multiplier * matrix[column][j]
            matrix[row][column] = 0
    assert result.denominator == 1
    return result.numerator


def alexander_value(rank, word, t):
    matrix = [[int(i == j) for j in range(rank)] for i in range(rank)]
    for letter in word:
        i = letter - 1
        for row in matrix:
            first, second = row[i:i + 2]
            row[i] = (1 - t) * first + second
            row[i + 1] = t * first
    # Use the quotient of the unreduced representation by the all-ones line.
    entries = [[int(i == j) - matrix[i][j] + matrix[-1][j]
                for j in range(rank - 1)] for i in range(rank - 1)]
    value, remainder = divmod(determinant(entries), sum(t ** j for j in range(rank)))
    assert remainder == 0
    return abs(value)


def component_labels(rank, word):
    order = list(range(rank))
    for letter in word:
        i = letter - 1
        order[i], order[i + 1] = order[i + 1], order[i]
    labels = [-1] * rank
    count = 0
    for i in range(rank):
        if labels[i] != -1:
            continue
        while labels[i] == -1:
            labels[i] = count
            i = order[i]
        count += 1
    return count, labels


def components(rank, word):
    count, _ = component_labels(rank, word)
    return count


def all_pairs_link_once(labels, word):
    count = max(labels) + 1
    crossings = [[0] * count for _ in range(count)]
    strands = labels[:]
    for letter in word:
        i = letter - 1
        left, right = strands[i:i + 2]
        if left != right:
            a, b = sorted((left, right))
            crossings[a][b] += 1
            if crossings[a][b] > 2:
                return False
        strands[i], strands[i + 1] = right, left
    return all(crossings[a][b] == 2 for a in range(count) for b in range(a + 1, count))


def link_filter(rank, word):
    return components(rank, word), alexander_value(rank, word, 2), alexander_value(rank, word, 3)


def weak_compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in weak_compositions(total - first, parts - 1):
            yield (first,) + rest


def words_with_counts(counts):
    prefix = []
    counts = list(counts)
    length = sum(counts)

    def extend():
        if len(prefix) == length:
            yield tuple(prefix)
            return
        for index, remaining in enumerate(counts):
            if remaining:
                counts[index] -= 1
                prefix.append(index + 1)
                yield from extend()
                prefix.pop()
                counts[index] += 1

    yield from extend()


def scan_cores(mu, rank):
    alphabet = range(1, rank)
    caps = [cap for size in range(rank // 2 + 1) for cap in combinations(alphabet, size)
            if all(right - left > 1 for left, right in zip(cap, cap[1:]))]
    length = mu + rank - 1
    cores = set()
    for left, right in product(caps, repeat=2):
        bulk_length, remainder = divmod(length - len(left) - len(right), 2)
        if remainder:
            continue
        # A repeated generator appears in the bulk unless both caps already contain it.
        required = tuple(int(letter not in left or letter not in right) for letter in alphabet)
        spare = bulk_length - sum(required)
        if spare < 0:
            continue
        for extra in weak_compositions(spare, rank - 1):
            counts = [minimum + count for minimum, count in zip(required, extra)]
            for bulk in words_with_counts(counts):
                word = left + bulk + right + bulk[::-1]
                cores.add(cyclic_word(word))
    return sorted(cores)


def canonical_braids(mu):
    if mu <= 6:
        yield ('A', 2, (1,) * (mu + 1))
        if mu >= 4:
            yield ('D', 3, (1, 2) * 3 + (1,) * (mu - 4))
    if mu == 6:
        yield ('E', 3, (1, 2) * 4)
    if mu == 7:
        yield ('E', 3, (1, 2, 1) * 3)
    if mu == 8:
        yield ('E', 3, (1, 2) * 5)
    if mu == 9:
        yield ('X', 4, full_twist(4))


def read_paths():
    paths = {}
    for line in Path(__file__).with_name('small_mu_paths.txt').read_text().splitlines():
        if not line or line.startswith('#'):
            continue
        family, *codes = line.split()
        states = []
        for code in codes:
            rank, digits = code.split(':')
            states.append((int(rank), tuple(map(int, digits))))
        rank, word = states[0]
        key = (len(word) - rank + 1, rank, word)
        assert key not in paths
        paths[key] = family, states
    return paths


def verify_path(path, target_rank, target_class):
    for (rank, word), (next_rank, next_word) in zip(path, path[1:]):
        if rank == next_rank:
            assert next_word in set(circular_moves(word, preserve_bottom_marker=True))
        else:
            assert next_rank == rank - 1 and word.count(rank - 1) == 1
            assert next_word == cyclic_word(tuple(letter for letter in word if letter != rank - 1))
    rank, word = path[-1]
    assert rank == target_rank and word in target_class
    assert has_full_twist_at_a_cut(rank, word)


def verify():
    paths = read_paths()
    print('mu | minimal cores | explicit reductions | Coxeter squares')
    for mu in range(1, 10):
        targets = list(canonical_braids(mu))
        by_filter = {link_filter(rank, word): (family, rank, cyclic_class(word))
                     for family, rank, word in targets}
        assert len(by_filter) == len(targets)
        first_tests = {key[:2] for key in by_filter}
        target_components = {count for count, _ in first_tests}
        minimal = reduced = squares = 0
        for rank in range(min(rank for _, rank, _ in targets), mu + 2):
            for word in scan_cores(mu, rank):
                count, labels = component_labels(rank, word)
                if count not in target_components:
                    continue
                if mu == 9 and not all_pairs_link_once(labels, word):
                    continue
                at_two = alexander_value(rank, word, 2)
                if (count, at_two) not in first_tests:
                    continue
                at_three = alexander_value(rank, word, 3)
                target = by_filter.get((count, at_two, at_three))
                if target is None:
                    continue
                family, target_rank, target_class = target
                if rank == target_rank:
                    assert word in target_class and has_full_twist_at_a_cut(rank, word)
                    minimal += 1
                else:
                    path_family, path = paths.pop((mu, rank, word))
                    assert path_family == family
                    verify_path(path, target_rank, target_class)
                    if (mu, rank) == (6, 7):
                        assert family == 'A' and target_rank == 2
                        assert all(word.count(i) == 2 for i in range(1, rank))
                        for i in range(1, rank - 1):
                            pair = tuple(letter for letter in word if letter in (i, i + 1))
                            assert pair in ((i, i + 1) * 2, (i + 1, i) * 2)
                        squares += 1
                    else:
                        reduced += 1
        print(f'{mu} | {minimal} | {reduced} | {squares}')
    assert not paths


if __name__ == '__main__':
    verify()
