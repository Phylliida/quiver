# Lazy precision for quiver mutation-acyclicity

`paper/main.pdf` is the standalone v5.1 draft. The single-row proof ends
on p. 17. Appendix A (pp. 18–19) gives the alternative used by the new
**Laurent** solver. This is AI-assisted research, unrefereed. Neither the
new proof nor this implementation is Lean-verified. The earlier archive,
Lean sources and the supplied solver are unchanged.

## Run

Python 3.10+, standard library. Run from this directory. In a checkout
the module imports the v4 Laurent helper and supplied MIT backend from
their original locations. In the ZIP, they're colocated and in `supplied/`.

```sh
python3 -I -B lazy_descent.py --upper --trace 12,-10,2
python3 -I -B lazy_descent.py --upper --trace --bits 1 1,3,-3,5,1,16
python3 -I -B lazy_descent.py --method adaptive --bits 8 --upper --trace 4,-41,11
python3 -I -B lazy_descent.py --upper 1,2,-2,0,-2,2
python3 -I -B lazy_descent.py '[[0,2,-2],[-2,0,2],[2,-2,0]]'
python3 -I -B check_lazy.py --full
python3 -I -B bench_lazy.py
```

Expected decisions: YES, YES, YES, NO, NO. For a negative first entry put
`--` before the tuple. The input is the row-major strict upper triangle or
a skew-symmetric integer matrix. API: `lazy_descent.decide(B, traces=None,
method='laurent', bits=None, detail=False)`. An optional list receives
one record per visited component. Use `detail=True` to keep the moves and
endpoint `P,V` in a successful descent. The matrices satisfy `P.T U P = V`
with `U` in the selected order and `V` in final slot order. Traces are
zero-based. `cross,x,y,p,q,r,s` replaces columns x,y by px+qy,rx+sy and
exchanges their slots. These are **not** quiver mutation words.

### `laurent` (default): refine only the pending comparison

Store the two coefficients of the height in the direction just to the
right of 1, as polynomials evaluated at the same isolated real root.
`bits` requests an initial root interval of width at most 2^-bits
(default 16); the selector may already know a narrower interval. Evaluate
signs by enclosure, with an exact gcd check to distinguish a zero from a
small nonzero value. Only the comparison that needs more precision waits;
the priority order, epoch and basis survive. The division quotient uses
exact comparisons, not a ratio of approximate numbers. In the wall example
`12,-10,2`, the first coordinate vanishes identically in the leading row,
and the second row resolves the tie. The compressed quotient is four.
The second example has a refinement after six strict crossings on a fresh
cache, recorded as `[6,2,4]`: six committed, width exponent two to four.
Its full transcript agrees with a 160-bit start. These bit counts are not
bit lengths of the polynomial coefficients or total work.

Appendix A gives the all-input bounds. As in v5, the code uses the v4
integer digit extraction for the pencil and the supplied Sturm routines,
not the interpolation and trace-form implementation in §9. The eigenrow
identity is automatic by the adjugate formula at the end of Appendix A.

### `adaptive`: keep the original dyadic procedure's crossed roots

This is an alternative modification to the supplied solver, not a stage
of the Laurent method. It retains the v3 selection, precision limit,
rounded weights, dyadic priority classes, and obstruction tests. `bits`
is now the starting scale exponent of the **weights** (default 64).

Write `X` for the exact current basis, with columns indexed by persistent
labels. After refinement, start a new priority epoch but use `w X`, not
`w`, with the **same** basis and slots. The algorithm reorients columns
as needed. Before the final scale the error on label i is at most the
one-norm of `X[:,i]`, since the input errors have magnitude at most one.
The same bound can be recomputed on every proposed column; triangle
inequality makes it no worse than propagating the two old radii through
that operation. An uncertain crossing commits nothing, not even a slot
swap. The stages in the third example are 8 bits, two new strict moves;
16 bits, two kept and one new.

Why the old validity argument transfers: each committed step is a signed
exchange or a compressed sequence of them. These preserve an ordered
upper unitriangular basis of hidden real roots on a positive input. At a
new scale all comparisons are made on the current representatives with
new error bounds. An equal-contact-row obstruction still works: the
column difference is in the radical and the exact beacon kills it.
The epoch proof needs only the current positive real roots and the
certified comparisons, not the order in which the basis was reached.
At the final scale the integer functional itself is valid by v3; its
error radii are zero. Earlier steps need not be those the final row would
have chosen. Conversely success is certified by reversing *all* committed
moves, including earlier scales, from the checked obtuse endpoint.

To keep arbitrary inputs bounded, an intermediate proposed column whose
one-norm uses more bits than the v3 limit promotes the last committed state
directly to the final scale. It does not reject. Thus every stage starts
with polynomial-bit coordinates and heights. Within a stage a crossing
never raises either rounded height, a bit loss clears the ledger, and
without a bit loss a repeated completed pair stops the run. The tested
gap bounds multipliers by the current maximum height plus two. These give
polynomial intermediate widths even in the final zero-error stage.

## Review: what changed from v3 to v5?

The decision theorem for skew-symmetric input is the same. I found no
missing implication in the proof of that theorem on this review. This
is a self-review, not an independent certification. In particular:

* The two representation-theoretic inputs in §2 remain external. I checked
  the positive-root version and reflection order in Igusa–Schiffler
  (Thm 4.1, with the braid argument in §§1–2), and the three conditions in
  Speyer–Thomas (Thm 1.4). The short mono-or-epi argument used in the route
  lemma is included in §8.
* The preliminary-order and rotation search is gone. Tree cycle sums and
  gauge cancellation suffice for §6. The parity assertion in §3 needs a
  compatible order; it is **not** an assertion about arbitrary tree data.
  V5.1 makes this explicit. No consistency promise on negative instances is
  used for soundness.
* The semidefinite branch is not just an inertia test. It still needs the
  source game, the unique positive pivot at a block and the proof that a
  second block is impossible. V5.1 spells out those last two arguments.
* The wall-counting and adjugate estimates replace the previous irrational
  beacon, precision schedule and error propagation. The integer proof needs
  polynomial bounds, not v3's sharper intermediate-width estimate.
* V3 already allowed any connected obtuse endpoint for acceptance. What v5
  omits is the **stronger** result identifying the valid trial's hidden basis
  up to relabelling, not the reverse-exchange proof of real-root membership.
* Worked examples, the teaching worksheet, alternate rational trials, Lean
  correspondence and much of the detailed implementation analysis remain
  useful in v3. The Lean theorem about the earlier transcription does not
  transfer to either new method by analogy.

## Checks

`check_lazy.py` checks exact tie handling, near-integral and large quotients,
transactional failure, a forced width guard, replay of signed operations,
1,000 cyclic triangles against Beineke–Brüstle–Hille (arXiv:math/0612213),
and 350 generated nonacyclic positive inputs (four games and 346 descents).
`--full` adds agreement with the supplied solver on all 15,625 labelled
rank-four inputs with entries bounded by two and 320 random inputs of ranks
5–8. The differential tests share backend routines. Regression counts for
the 346 descents: the adaptive variant reduces strict crossings from 2,969
to 2,801 overall and from 413 to 245 on the 19 where the old implementation
repeated work. These are **counts, not elapsed times**. `bench_lazy.py`
reports median whole-batch wall times over five warm-cache runs. Laurent
changes preprocessing and scheduling too; it is not an isolated measurement
of the effect of resumption.

To rebuild the paper, run `tectonic main.tex` in `paper/`. The ZIP includes
the source, PDF, scripts, Laurent helper and supplied MIT modules and license.
