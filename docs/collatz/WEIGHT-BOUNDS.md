# A weight bound for the 134-vertex mutation classes

Every quiver mutation equivalent to either of the smaller-weight 134-vertex
matrices has an entry of at least **1,490 decimal digits**. The bound comes from
the integer lattice of maximal minors of the exchange matrix.

## The maximal minors

Let `E` be the 66-by-66 pairing block, obtained by selecting one vertex from each
of the 66 opposite-column pairs. Let `D` contain the two data rows restricted
to those same vertices. Each mate has the opposite column in the main block
and has the same data entries. Reorder the basis using the selected basis
vectors first and the sums of the mates second. This integral basis change
has determinant `±1`. The exchange matrix in the new basis is

\[
\begin{pmatrix}
E&0&-D^\mathsf{T}\\
0&0&-2D^\mathsf{T}\\
D&2D&0
\end{pmatrix}.
\]

The two data rows are independent on each of the source and target. The pairing
block `E` is invertible. The rank is 70. To see this, the middle 66 rows are
supported on just the last two columns. At most 66 first-block rows, two
middle-block rows and two data rows can contribute to the rank. Selecting all
66 first-block rows, two middle-block rows whose data columns are independent,
and the two data rows gives a nonzero minor of size 70 by the factorization below.

In any nonzero 70-by-70 minor, both the row and the column selections have at
most two middle-block indices, since those rows and columns are supported only
on the two data indices. The selections must therefore contain all 66
first-block indices, both data indices and exactly two middle-block indices.
Expanding along the two middle-block rows and then the two middle-block columns
shows that this minor is, up to sign, `det(E)` times two 2-by-2 determinants
from `2D`. In particular, `det(E)` divides every 70-by-70 minor.

Mutation and relabelling act by unimodular integral congruence. Cauchy–Binet
shows that multiplying by an integer matrix on either side sends each
`k`-minor to an integer combination of `k`-minors. Applying this to each
unimodular factor and its inverse preserves their gcd. Thus every
representative has rank 70, and each of its nonzero 70-by-70 minors has
absolute value at least `|det(E)|`. The repository verifies the integral
congruence of mutation-equivalent exchange matrices in Lean. See
[Inv/Congruence.lean](../../lean/QuiverMutation/Inv/Congruence.lean).

## The arithmetic

The pairing `E` extracted from the exports for both matrices is the same.
Its exact determinant has 104,327 decimal digits. If all entries of any
representative had at most 1,489 digits, Hadamard's inequality would give

\[
|\det M| \le 70^{35}(10^{1489}-1)^{70}<|\det E|
\]

for every 70-by-70 minor `M`. The rank guarantees a nonzero minor, giving a
contradiction. The [determinant check](check_weight_obstruction.py) verifies the
block form and row independence on both exact exports and runs PARI's
integer determinant on `E`. The following commands use the exports built by
[the 134-vertex workflow](CYCLE-134.md).

```sh
python3 docs/collatz/check_weight_obstruction.py \
  lean/.lake/cycle134/cycle-source-small-weights.json \
  lean/.lake/cycle134/cycle-target-small-weights.json
```

## The 190-vertex period-two pair

The same block calculation has a 94-by-94 pairing and gives rank 98 for the
190-vertex pair. Its pairing determinant has 2,226 decimal digits, which
exceeds `98^49 (10^21 - 1)^98`. Thus every representative of either
190-vertex mutation class has an entry of at least 22 digits. Run the same
checker on `cycle-source-190.json` and `cycle-target-190.json` to reproduce
this bound. The [period-two construction](SHORT-NORMS.md) gives those exports
and the separate 726-vertex pair with a 20-digit maximum.

The [cyclic-shift pair](CYCLIC-SHIFT.md) has rank 98 and a pairing determinant
of 1,133 digits. Its maximal-minor lower bound is 11 digits, so this
calculation allows a 20-digit representative of either class.
