"""Write the two dense matrices, word and permutation for P6(vi)."""

import gzip
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
H = 1024
WIDTH = 23
# Basis of z = (r1, r2, Q0, Q1, Q2^0, Q2^1, Q3).
r1, r2, q0, q1, q20, q21, q3 = np.eye(7, dtype=np.int64)
ZERO = np.zeros_like(r1)
# Each row gives d, the three tests, and the three coefficients of t.
RULES = [
    (q1 - q0 - r1, (q0 - q1, r1 + q0, r1), (1, -1, 1)),
    (q20 - q0, (r1 + q0, r1 + q20, ZERO), (1, -1, 0)),
    (q0 - q1 + r2, (q1 - q0, r2 + q0, r2), (1, 1, -1)),
    (q21 - q20 - r2, (q20 - q21, r2 + q20, r2), (1, -1, 1)),
    (q3 - q20, (r2 + q20, r2 + q3, ZERO), (1, -1, 0)),
    (q20 - q21 - r2, (q21 - q20, r2 + q21, r2), (1, -1, 1)),
    (q3 - q21, (r2 + q21, r2 + q3, ZERO), (1, -1, 0)),
]
RUN = (0, 2, 0, 2, 1, 3, 5, 4)
GATES = 2 * len(RULES)
READ = WIDTH * GATES
SITES = READ + len(q3)
N = 5 * SITES + 4

F = np.array([1, 1, -1, -1])
SIGNAL = np.tile(F, 3)
CLOCK = np.r_[SIGNAL, 1, -1, np.zeros(9, dtype=np.int64)]
CONTROL = np.array([1] * 22 + [-1])
PHASE = np.array([0] * 14 + [1, -1, 1, -1, 2, -2, 2, -2, 0])
WEIGHTS = np.array([1] * 14 + [2, 1, 1, 2, 2, 1, 1, 2, 26])
V = np.array([1, 1, -1, 1])
S = np.array([[1, 1, -1, 1], [1, 1, 1, -1], [-1, 1, -1, -1], [1, -1, -1, -1]])


def gate_slice(i):
    return slice(i * WIDTH, (i + 1) * WIDTH)


def group_slice(j):
    return slice(4 * j, 4 * (j + 1))


def magnitudes(i, j):
    residual = np.zeros((WIDTH, WIDTH), dtype=np.int64)
    residual[:12, 12] = -2 * SIGNAL
    residual[12, :12] = -2 * SIGNAL
    residual[12, 12] = 22
    residual[13, 13] = -2
    for group, shared in enumerate((False, i % 2 == j % 2, i // 2 == j // 2, True)):
        if shared:
            start = 14 + 2 * group
            residual[start, start] = residual[start + 1, start + 1] = -2
    residual[:-1, -1] = residual[:-1, :-1].sum(axis=1)
    residual[-1, :-1] = residual[:-1, :-1].sum(axis=0)
    residual[-1, -1] = residual[:-1, :-1].sum()
    return H * np.outer(WEIGHTS, WEIGHTS) + residual


def router(a, b):
    if a == 0 and b == 0:
        return np.ones((4, 4), dtype=np.int64)
    if a == 0:
        return np.tile(b * V, (4, 1))
    if b == 0:
        return np.tile(a * V, (4, 1)).T
    return np.roll(S, (2 if a < 0 else 0, 2 if b < 0 else 0), axis=(0, 1))


def gate_interaction(i, j):
    # Use orientation A to B for different types, increasing index otherwise.
    if i % 2 == 1 and j % 2 == 0:
        return -gate_interaction(j, i).T
    signs = np.ones((WIDTH, WIDTH), dtype=np.int64)
    alternating = np.tile([1, -1], 6)
    signs[:12, 12:] = alternating[:, None]
    signs[12:, :12] = alternating[None, :]
    if i % 2 != j % 2:
        _, tests, coeff = RULES[i // 2]
        displacement = RULES[j // 2][0]
        for g, test in enumerate(tests):
            value = test @ displacement
            pieces = (np.sign(value), value - np.sign(value))
            for h, piece in enumerate(pieces):
                signs[group_slice(g), group_slice(h)] = router(coeff[g], piece)
    return signs * magnitudes(i, j)


def site_matrix():
    E = np.zeros((SITES, SITES), dtype=np.int64)
    for i in range(GATES):
        for j in range(i + 1, GATES):
            E[gate_slice(i), gate_slice(j)] = gate_interaction(i, j)
        block = E[gate_slice(i), READ:]
        block[:] = H * WEIGHTS[:, None]
        if i % 2:
            for k, value in enumerate(RULES[i // 2][0]):
                if value:
                    block[:4, k] *= -value * V
    return E - E.T


def mixed_rows(z):
    average = np.zeros((SITES + 3, SITES), dtype=np.int64)
    difference = np.zeros_like(average)
    for i in range(GATES):
        average[:3, gate_slice(i)] = np.stack((CLOCK, CONTROL, PHASE))
        if i % 2 == 0:
            tests = np.array(RULES[i // 2][1])
            difference[0, gate_slice(i)][:12] = 2 * H * np.repeat(tests @ z, 4)
    difference[0, READ:] = 2 * H * z
    average[1, READ:] = 1
    difference[3:] = np.eye(SITES, dtype=np.int64)
    rows = np.empty((SITES + 3, 2 * SITES), dtype=np.int64)
    rows[:, 0::2] = average + difference
    rows[:, 1::2] = average - difference
    return rows


def matrix(z, principal):
    out = np.zeros((N, N), dtype=np.int64)
    plus = slice(0, 2 * SITES)
    minus = slice(2 * SITES, 4 * SITES)
    outside = slice(4 * SITES, N - 1)
    scale = 1 + 26 * np.arange(1, SITES + 4)
    mixed = 2 * scale[:, None] * mixed_rows(z)
    for part, sign in ((plus, 1), (minus, -1)):
        out[part, part] = sign * principal
        out[outside, part] = sign * mixed
        out[part, outside] = -sign * mixed.T
    out[-1, outside] = 4 * scale
    out[outside, -1] = -4 * scale
    return out


def save_dense(name, values):
    with (HERE / name).open('wb') as raw:
        with gzip.GzipFile(filename='', fileobj=raw, mode='wb', mtime=0) as stream:
            np.savetxt(stream, values, fmt='%d')


def instructions():
    for rule in RUN:
        for gate in (2 * rule, 2 * rule + 1) * 2:
            for offset in (0, 2 * SITES):
                start = offset + 2 * WIDTH * gate
                yield range(start, start + 2 * WIDTH)


if __name__ == '__main__':
    principal = np.kron(site_matrix(), [[1, -1], [-1, 1]])
    save_dense('B_C.txt.gz', matrix(2 * r1 + q0, principal))
    save_dense('B_star.txt.gz', matrix(q3, principal))
    np.savetxt(HERE / 'word.txt', list(instructions()), fmt='%d')
    np.savetxt(HERE / 'permutation.txt', np.arange(N)[None, :], fmt='%d')
