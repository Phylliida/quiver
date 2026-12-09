#!/usr/bin/env python3
"""Check the maximal-minor obstruction for a two-row Collatz cycle pair."""

import argparse
import json
from pathlib import Path
import subprocess
import sys


def decompose(path):
    """Read and verify the two-mate structure of the full exchange matrix."""
    matrix = json.loads(path.read_text())
    size = len(matrix)
    main = size - 2
    assert main > 0 and main % 4 == 0 and all(len(row) == size for row in matrix)
    assert all(matrix[i][j] == -matrix[j][i] for i in range(main + 2) for j in range(i + 1))
    even_vertices = range(0, main, 2)
    pairing = [[matrix[i][j] for j in even_vertices] for i in even_vertices]
    border = [[matrix[i][j] for j in even_vertices] for i in range(main, main + 2)]
    for i in range(main):
        for j in range(main):
            assert matrix[i][j] == (-1)**((i + j) % 2) * pairing[i // 2][j // 2]
        for f in range(2):
            assert matrix[main + f][i] == border[f][i // 2]
    assert matrix[main][main + 1] == 0
    x, y = border
    assert any(x[i] * y[j] != x[j] * y[i]
               for i in range(len(x)) for j in range(i))
    return pairing


def determinant_with_pari(pairing, gp):
    """Use PARI's exact integer determinant."""
    rows = ";\n".join(",".join(map(str, row)) for row in pairing)
    program = (
        "default(parisizemax, 350000000);\n"
        f"{{ e = [{rows}]; print(abs(matdet(e))); }}\n"
        "quit;\n"
    )
    result = subprocess.run([gp, "-q"], input=program, text=True,
                            capture_output=True, check=True)
    value = result.stdout.strip()
    if not value.isdecimal():
        raise ValueError(f"Could not read the PARI determinant\n{result.stderr}")
    return int(value)


def exceeds_hadamard(determinant, rank, digits):
    """Compare integers without rounding the bound on a determinant."""
    assert rank % 2 == 0
    return determinant > rank**(rank // 2) * (10**digits - 1)**rank


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("target", type=Path)
    parser.add_argument("--gp", default="gp", help="path to the PARI/GP executable")
    opts = parser.parse_args()
    sys.set_int_max_str_digits(0)
    pairing = decompose(opts.source)
    assert pairing == decompose(opts.target)
    determinant = determinant_with_pari(pairing, opts.gp)
    assert determinant > 0
    rank = len(pairing) + 4
    digits = len(str(determinant))
    lower = (digits - 1) // rank
    while lower > 0 and not exceeds_hadamard(determinant, rank, lower):
        lower -= 1
    print(f"Rank {rank} and a common maximal-minor divisor of {digits:,} decimal digits")
    print(f"Every mutation-equivalent representative has an entry of at least {lower + 1:,} decimal digits.")


if __name__ == "__main__":
    main()
