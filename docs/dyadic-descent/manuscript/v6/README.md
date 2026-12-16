# The Coxeter plane of a quiver and the recognition of mutation-acyclicity

**Draft 6 · December 2026.** Start with [the paper](main.pdf). This is an AI-assisted working proof and an experimental Python implementation. The new arguments have not been independently refereed or checked in Lean. The result concerns skew-symmetric integer inputs and the **decision** problem, not finding a shortest mutation word or a cubic running-time bound.

## What changed

- Sections 2–4 derive order selection, signs and the height from the two reciprocal eigenlines. The symmetric and skew parts of a single rank-one form explain the metric and the area. The wall theorem classifies the real roots on a cut in a connected acyclic system of indefinite type.
- Section 5 bounds the hidden coordinates using two areas. It avoids moving a bounded chamber into position along an auxiliary grid. The algorithm never needs to find the extremal rays.
- Section 6 uses **one algebraic height**. A zero freezes a vector, not its slot. All zero columns encountered during any finite prefix are still together in its last basis. In the proof, one can therefore choose signs for all of them in the same simple system. This replaces both a perturbation and an integer rounding argument. A zero-height pivot can move without decreasing either height; the ordering argument counts those operations too.
- Section 7 gives the complete decision procedure and bit-cost proof. The appendices cover the external inputs on exceptional sequences and seeds, the signed cycle calculation, and the separate positive semidefinite branch. See the paper for precise hypotheses and references. Prior decidability in the skew-symmetrizable setting is due to Tang.

## Trying it

Use Python 3.10 or newer, standard library only. Run in the extracted directory or in the original v6 folder in the project checkout.

```sh
python3 -I -B plane.py --upper --trace 12,-10,2
python3 -I -B plane.py --upper --trace 2,2,-2,1,2,0
python3 -I -B plane.py --upper --trace 0,0,1,1,-2,2
python3 -I -B plane.py --upper --trace --reverse-ties 0,0,1,1,-2,2
python3 -I -B plane.py '[[0,2,-2],[-2,0,2],[2,-2,0]]'
```

Input is the skew-symmetric exchange matrix as JSON, or its strictly upper entries in row order as a comma-separated list. For a leading minus, use `--upper -- -1,2,-3`. In Python call `plane.decide(B)` on a list of rows. Optional `traces=[]` (pass your own list) and `detail=True` request the steps. Vertex, label and slot indices in the code start at **zero**. The trace gives root exchanges, not mutations.

1. The directed triangle gives `YES`, one division of quotient **5**, and an obtuse chain. The earlier one-sided rule has quotient **4** and a different obtuse endpoint. They differ by a source reflection and reordering; the paper computes both.
2. The next example gives `NO` despite passing the sign test. The code encounters a failed route. Example 4.5 gives a separate mathematical obstruction: independent roots on the same spacelike line would have contact two rather than zero.
3. The two runs on `0,0,1,1,-2,2` give `YES` with different final Euler forms. The two ends of a contact-one tie can be oriented either way. `--reverse-ties` changes which endpoint is treated as shorter, not the priority order.
4. The final matrix is the directed triangle of double arrows and gives `NO` by the semidefinite branch.

`--anchor j` uses slot `j` modulo the component size in the selected order. `--bits b` sets the initial precision of isolating intervals (default 16), **not** an accuracy cutoff or an epsilon for heights. Exact sign queries may refine the interval. For very large numbers the Python environment's decimal input/output limits may apply; prefer the Python API.

## Relationship between code and proof

`plane.py` implements the new on-wall procedure, not a call to the earlier decider. It uses the earlier basis bookkeeping, polynomial arithmetic, Laurent exponent construction, and source game. The archive contains those dependencies under `backend/`, with the original MIT license in `backend/supplied/LICENSE`. In the project checkout the corresponding files are read in place from `../../lazy`, `../v4`, and `../../src-zip`. No installation is needed.

The article specifies one polynomial bit-time implementation. The prototype makes different low-level choices:

- It obtains the pencil determinant and first adjugate column by integer evaluation with a radix large enough to read the coefficients, and uses isolation and polynomial zero tests rather than trace-form signatures. It reconstructs the companion from the sorted quiver: the signed off-diagonal entries at each edge put exactly one nonzero entry in the two possible positions.
- It bounds column sizes by a power of two exceeding the paper's `J`, doubles before searching for a quotient, and rejects a repeated **completed** endpoint pair within an epoch. A choice leading to a restart is not a completed pair. It verifies the terminal Euler congruence directly.
- A successful spectral trace contains the ordered basis `P` and the obtuse matrix `V` satisfying `P^T U P = V`. The prototype's booleans, running time and rejection traces are not certified by the paper or by earlier formalizations.

## Reproducing checks and the PDF

```sh
python3 -I -B check_geometry.py
python3 -I -B check_plane.py --full
tectonic main.tex
```

`check_geometry.py` is independent of the solvers. It checks the pencil, spectral projections and both pairing identities, both quotients and the two-ray calculation, the rank-four obstruction, 29 further bipartite examples and the semidefinite pivot. It uses exact quadratic arithmetic.

`check_plane.py` runs small fixtures, both tie choices, quotient safeguards, 1,000 rank-three criterion checks, and all anchors with both tie rules on 350 generated positives (2,818 trials). `--full` also compares with the supplied solver on all 15,625 labelled rank-four inputs with entries of absolute value at most two and 320 seeded examples in ranks five through eight. Recorded exchanges are replayed in slot order. These are **finite** checks. The implementations in the differential comparisons share dependencies, so agreement is not independent mathematical verification.

The two original figures are included as PDF. Regenerate them only if desired with `python3 -I -B figures.py` (needs `rsvg-convert` with PDF 1.5 support and DejaVu fonts). Building the paper uses TeX, not the Python backend.
