"""Direct elementary mutation replay for P6(vi). Requires Python 3 and NumPy."""

from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
N = 1649
LIMIT = 2**63 - 1


def magnitude(values):
    return max(int(values.max()), -int(values.min()))


def load_matrix(name):
    matrix = np.loadtxt(HERE / name, dtype=np.int64)
    if (matrix.shape != (N, N) or magnitude(matrix) > LIMIT
            or not np.array_equal(matrix, -matrix.T)):
        raise ValueError(name)
    return matrix


def replay(matrix, word):
    peak = magnitude(matrix)
    for k in word:
        column = matrix[:, k].copy()
        if peak + magnitude(column)**2 > LIMIT:
            raise OverflowError('int64 bound exceeded')
        positive = np.flatnonzero(column > 0)
        negative = np.flatnonzero(column < 0)
        if positive.size and negative.size:
            # b_ik > 0, b_kj > 0. The other correction is its negative transpose.
            changed = matrix[np.ix_(positive, negative)]
            changed += np.outer(column[positive], -column[negative])
            matrix[np.ix_(positive, negative)] = changed
            matrix[np.ix_(negative, positive)] = -changed.T
            peak = max(peak, magnitude(changed))
        matrix[:, k] = -column
        matrix[k, :] = column
    return peak


if __name__ == '__main__':
    initial = load_matrix('B_C.txt.gz')
    target = load_matrix('B_star.txt.gz')
    word = np.loadtxt(HERE / 'word.txt', dtype=np.int64).ravel()
    perm = np.loadtxt(HERE / 'permutation.txt', dtype=np.int64).ravel()
    if word.size != 2944 or word.min() < 0 or word.max() >= N:
        raise ValueError('invalid word')
    if not np.array_equal(np.sort(perm), np.arange(N)):
        raise ValueError('invalid permutation')
    peak = replay(initial, word)
    if not np.array_equal(initial, target[np.ix_(perm, perm)]):
        raise ValueError('endpoint mismatch')
    print(f'OK  N={N}  mutations={word.size}  entries={N*N}  peak_abs={peak}')
