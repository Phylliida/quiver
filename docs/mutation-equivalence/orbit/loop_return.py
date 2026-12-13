"""Reduce an ordinary target with a labelled loop witness to the zero slice.

Requires only the Python standard library. Matrix convention as in GATES.md.
The marked vertex index is supplied (obtain it from the source's row-gcd tag
for that compiler). No vertex is excluded from a mutation word. This routine
does NOT find a loop on arbitrary input or solve membership in the slice.
"""
from math import gcd


def mutate(A, k):
    row = A[k]
    B = [list(r) for r in A]
    for i, x in enumerate(row):
        B[k][i] = -x
        B[i][k] = x
        if x > 0:
            for j, y in enumerate(row):
                if y < 0:
                    B[i][j] += x*y
                    B[j][i] = -B[i][j]
    return B


def _primitive(r):
    g = gcd(*r)
    return [a//g for a in r] if g > 1 else r


def zero_at(A, f):
    """Is e_f in the rational row space? Integer elimination, no tolerances."""
    n = len(A)
    pivots = {}
    for r in [*A, [int(i == f) for i in range(n)]]:
        for k in range(n):
            a = r[k]
            if not a:
                continue
            if k not in pivots:
                pivots[k] = _primitive(r)
                break
            b = pivots[k]
            r = _primitive([b[k]*u-a*v for u, v in zip(r, b)])
    # The last vector changed the rank iff it produced a new pivot. Use
    # the remainder instead, since it is zero exactly on dependence.
    return not any(r)


def _push(stack, lab):
    """Reduce a word of labels (letter, zero pattern) in the RACG."""
    k, zeros = lab
    for j in reversed(range(len(stack))):
        i, z = stack[j]
        if stack[j] == lab:
            stack.pop(j)
            return
        if i == k or i not in zeros or k not in z:
            break
    stack.append(lab)


def loop_return(A, f, word):
    """Return (prefix length, matrix) at the first zero-at-f hit, else None.

    For a source satisfying the loop theorem with f correctly identified,
    None certifies nonmembership. Otherwise the answer is equivalent to
    membership of the returned matrix. Invalid witnesses raise ValueError.
    """
    n = len(A)
    if f not in range(n) or any(len(r) != n for r in A):
        raise ValueError('invalid size or marker')
    if any(A[i][j] != -A[j][i] for i in range(n) for j in range(i+1)):
        raise ValueError('matrix must be skew-symmetric')
    start = [list(r) for r in A]
    T = start
    stack = []
    hit = (0, T) if zero_at(T, f) else None
    for t, k in enumerate(word, 1):
        if k not in range(n):
            raise ValueError('invalid vertex')
        _push(stack, (k, frozenset(i for i, x in enumerate(T[k]) if not x)))
        T = mutate(T, k)
        # ZeroAt is invariant across any step other than at f.
        if hit is None and k == f and zero_at(T, f):
            hit = (t, T)
    if T != start:
        raise ValueError('word is not a labelled loop')
    if not stack:
        raise ValueError('loop reduces to the empty word')
    return hit
