# The bit ledger for the direct Laurent algorithm

Sources: [`QuiverMutation/Plane/Bit`](../../../lean/QuiverMutation/Plane/Bit/).
The implementation is [`directC`](../../../lean/QuiverMutation/Plane/Bit/Driver.lean), not a call
of `direct` with a bound attached. The equality of results is proved
separately. In the following declarations `s = (maxAbs B).size` (zero for
the all-zero input), and `Z = n+s+3`.

```lean
import QuiverMutation.Plane.Bit.Degree
open QuiverMutation

example {n : ℕ} (B : Mat n) : (Plane.directC B).val = Plane.direct B :=
  Plane.directC_val B

example {n : ℕ} {B : Mat n} (hb : IsSkew B) :
    ((Plane.directC B).val = true ↔ MutationAcyclic B) ∧
    (Plane.directC B).cost ≤ (n+(maxAbs B).size+3)^169 :=
  Plane.direct_in_P hb
```

The more useful [bound](../../../lean/QuiverMutation/Plane/Bit/Degree.lean) is
`directC_bit_bound`: `cost ≤ bitFactor * Z^67` with

```
bitFactor = 128576567597543894407548489978958997499002840992
```

The extra 102 in the single exponent just absorbs the constant, using
`3^102 ≥ bitFactor`. Neither estimate is intended to predict performance.
The bounds require only skew-symmetry, not acceptance, existence of a
compatible order, a spectral gap on a rejected candidate, or the validity
of the height oracle on a NO input. The valuation equality does not even
require skew-symmetry.

## What is formalized

This is a **bit-weighted instance of the project's tick convention**
([Costed](../../../lean/QuiverMutation/DecideCost.lean),
[integer linear algebra](../../../lean/QuiverMutation/LinAlg/Cost.lean)).
`bind` adds the costs of consecutive computations. The branch actually
taken determines subsequent costs. There are loops for components, Schur
pivots, Berkowitz levels, spectral bisections, epochs, sweeps, walks and
quotient bisections. Some tables are computed in full even if a lazy scan
would have stopped earlier. Negative results are ordinary values and do
not erase previous charges. Costs and values are separate fields; the
proof does not evaluate the entire search at its maximum fuel.

**Boundary of the model.** Table access is modeled by indexed dense
storage, and logically defined functions such as `Matrix` are read as
tables. Elementary add, multiply and division can be implemented by
schoolbook arithmetic at quadratic charge in a common word width. For
reduced fractions we allow cubic charge including gcd. Fixed loops of
known dimensions can have one local `tick` covering a whole block. The
formulas and their intended implementations are described below. Lean
proves the bound on this explicitly charged computation, together with
operand-size facts. That a particular concrete machine implements each
charged block within its assigned tariff is a modeling justification,
**not** a formal simulation theorem. In particular `.cost` isn't a profiler:
it doesn't count kernel reductions, allocations, `List.getD` pointer hops,
closure recomputation, the bookkeeping for the counter itself, or runtime
of the Python implementation. Some calibration lemmas (notably `Word` and
`proposal`) are checked independently, not assumptions of the final cost
inequality. No new axiom links a tick to an external computation.

The new buffers (`Array`, `Buffers`, `Moments`, `Prepare`, `PivotCost`)
address a practical issue with the evaluator: returning functions can
cause repeated evaluation of a complete matrix for each requested entry.
The compiled rewrites are Lean-proved equalities, including costs where
present. The same two-expression smoke file with indefinite upper entries
`(3,−3,1)` and `(3,−3,3)` exceeded a joint 120-second timeout before
buffering and completed in 6.48 seconds afterwards (one observation,
including Lean startup). The two outcomes, YES and NO, are now executable
regressions. This is not a speed claim for other inputs or for `plane.py`.
The dense binary division search still uses its full worst-case starting
interval.

## Where the bits are paid

All paths in this section refer to `Plane/Bit`. The scratch words are
upper bounds, not search cutoffs. None of them supplies rejection criteria
or changes the previous decision rule.

### 1. Components, tree and order

`Driver.components` repeatedly splits off the component of vertex zero.
`splitBill = 32(n+2)^5(s+n+3)^2` allows for n scans of all pairs during
closure, sorted vertex lists and dense copies of the two submatrices. The
remaining rank strictly decreases. Each submatrix has no larger entry and
the chosen connected block really is connected. The bound for a component
therefore applies each time, including the last, unsuccessfully tested one.

`Tree.edgeC` uses the two-child `counted` recursion of `Laurent/SplitSize`.
A cycle of length ℓ needs at most `2ℓ−5` node visits, independently of
compatibility. Each visit is charged `32(n+2)^4(n+s+3)^2`, allowing for n²
chord candidates, list operations and sign tests. The same block per
ordered pair pays for the path/BFS and index operations. `treeC` creates a
shared exponent table. `Selector.scans` allows for acyclicity, `S`, the
cleared polynomial entries, characteristic list comparison, integer guards
and the Kahn ordering. Ranks for a permutation can be tabulated by all
pairwise comparisons, with both index directions stored. There is no list
of candidate orders. Acyclic inputs bypass the selector.

### 2. Schur and the reserved vertex

`Elimination.Residual` describes **every** intermediate surviving matrix,
not only positive ones. Put the original integral `A` in the eliminated rows
of `D`, and identity rows elsewhere. At a positive pivot the systems
`D v_j = e_j` stay nonsingular. The new lift is the old one minus a
multiple of the pivot lift. For a surviving column `j`,

```
T_ij = (A adj(D))_ij / det(D).
```

Thus denominators need not be estimated by repeatedly squaring the
previous bound. With `|A_ij| ≤ 2^u`, the determinant and adjugate entries
are at most `n! 2^(un)`, bounded by `2^(n²+un)`. After reduction the sum
of numerator and denominator widths is at most `2(ratW n u+1)` where
`ratW n u = n+u+n²+un`. Use `u=s+1` for the computed symmetric matrix.
`PivotCost.classC` charges the **actual maximum width** on each visit,
allowing a product, quotient and subtraction on four stored entries before
reduction. A nonzero off-diagonal remainder with no positive pivots is
handled too. `Selector.gameC` wraps `UnitAlgo.extC` and scales its existing
cost by `(8+4n)^2`. The game runs only after the weight-two guard passes;
mutations have magnitude at most six before the next guard. The costed
source game uses machine indices/ranks, cached ancestor sets and appendable
move logs (a reverse stack suffices); it does not retry all reserved vertices.

### 3. Laurent polynomials

`Polynomial.Span t p` bounds **both** list length by `t` and coefficient
one-norm by `2^t`. Multiplication adds spans. Summing at most n lists of
span t costs at most n additional bits. In a matrix-vector power the
span therefore grows by at most `t+n` per round. The key to `berk_span`
is that one Berkowitz level multiplies the child coefficients by the
moments, not by each other. The extra span **adds** to the child bound at
each level. The uniform bound `berkW N t n` also applies after a unit-row
replacement for a cofactor. These estimates are independent of any
cancellation in the final polynomials and include padded zeros.

`Pencil.berkC` pays per level. At size k+1 there are k+2 coefficients,
≤k moments per coefficient and ≤k dense matvecs per moment even without
sharing the moments. The local allowance is `32(k+3)^5(2L+4)^4`, where
`L=laurentW n s`. This covers naive convolution of length-L lists and
quadratic bit arithmetic. The determinant is shared; each entry in one
adjugate column has a separate charge. The first sign test receives the
**actual Laurent determinant list**; it is not assumed to have exactly n+1
entries on unsuccessful trials.

### 4. Bisection and sign computation

`SpectralSize` bounds `rowS`, both characteristic and derivative data,
kernel columns and the precision `kRho`. `ExactCost.rounds_eq` rewrites
the sign precision as the bit length of an integer product plus one. For
both precisions the upper bound `loopW n u a` uses list span u and radius
`S≤2^a`. `bisC` records each actual iteration, and `queryC` handles all-zero
polynomials before bisection. `certC` and `Trial.rootC` use the two-endpoint
sign-change certificate, including its extrapolated lower test point.

`Grid` and `Word` check the arithmetic underlying the local tariff. After
j halvings the endpoints have denominator dividing `2^j`. Multiplying by
`[x,1]` in a Taylor step adds at most the bit length of the evaluation
point plus a constant to each numerator, because both contributions can
be written over the same denominator. `shift_size` proves this simultaneously
for Taylor shift and Horner evaluation. `midpoint_safe` and `endpoints_safe`
apply even to an arbitrary sequence of bisection outcomes; `shift_len`
bounds the number of coefficient cells. These are not estimates that
require an actual Perron root. `exactBlock` reserves `64(n+u+4)^3`
rational operations at cubic bit charge on a widened word, covering the
initial powers, repeated Taylor shifts for the coefficient tests, and the
final comparison. This intentionally replaces the earlier, narrower
`Exact.signCost` tariff for the end-to-end driver.

### 5. Exact on-wall descent

`Prepare` computes the spectral data once, using `LinAlg.berkC` and
`LinAlg.adjC` with their existing bit charges. It stores the resulting
height list. Let `w = work n s` so `J≤2^w`. `Transient` bounds contacts
by `2^(5w+1)`, and even rejected candidate coordinates by `2^(6w+4)`.
`Probe` uses `probeW w = 6w+6` for comparison vectors including the last
`k+1` quotient test. No assumption on root signs, real-root status, or
mathematical validity of the chosen exchange is used for these estimates.

`block` pays for the fixed dense operations: n² pairings of length-n
vectors with an n² matrix, storage of both permutation directions, local
choices, formation of query polynomials and the endpoint Gram. Initial
preparation also uses this tariff for n elementary reflection products,
kernel columns, finite sums, the box, and fuel calculations. The word
includes `W`, `widthPoly`, `aS`, n and s, and the count includes a linear
pass in the common polynomial span for each of the dense loops. `queryC`
charges separately for each subsequent spectral operation. `Tables` batches
all n² priority comparisons and the five sets of guard queries. `Walk`
rejects an excessive proposal **before** querying its heights.

For one sign operation of cost ≤C, one fixed block of cost D, the maximum
paid per crossing and per sweep are respectively

```
crossBill = D + (w+7) C + 5 n C
paid      = D + n² C + 2 C + n crossBill.
```

`Choose`, `Walk`, `Scheduler` combine these across the data-dependent
loops, preserving the coordinate guard on every continuation. In particular
`divC` uses the actual binary-search predicates and checks both last probes.
`Trial` charges the on-wall scheduler up to `sweepLimit_poly`, without
assuming that an unsuccessful run ever reaches a valid frame.

### 6. Why this is a polynomial

`Degree.lean` evaluates the budget a second time in graded functions.
Constants have degree zero; each input has degree one; addition uses max,
products use addition, and a fixed power multiplies the degree. Each
operation proves the graded bound `F(i,j) ≤ F(1,1) z^deg` when `i,j≤z`
and `z≥1`. `graded` checks by definitional equality that this is the same
`cell` function used for a component. The resulting degree is 66. At most
n component splits add one degree; doubling the coefficient sum allows
separate estimates for the split and its component. The displayed integer
factor and its absorption into a further 102 powers are kernel checked.
