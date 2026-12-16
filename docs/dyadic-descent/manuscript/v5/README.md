# Mutation-acyclicity via a Laurent matrix and integer descent (v5)

`main.pdf` is the standalone 17-page draft. It does not take the earlier
project papers or a Lean development as mathematical inputs. The two
specialized external inputs in §2 are the exceptional-sequence and c-vector
theorems of Igusa–Schiffler and Speyer–Thomas; see the arXiv links in the
references. The other citations are for context and attribution.

**Status:** AI-assisted, unrefereed research draft. Neither the new proof
nor the associated implementation is formally verified. The code is a
reference experiment, not the recommended fast solver.

## Reading guide

- Start with §1, Algorithm 9.1 and the triangle in Examples 3.2 and 8.5.
- §3 constructs the Laurent matrix; §4 settles the semidefinite case.
- §§5–6 find a chamber and a passing order. The proof temporarily uses an
  unknown acyclic representative. The algorithm never assumes it as input.
- **§7, especially Theorem 7.3, is the one-row argument.** From the selected
  pencil form `K = -U^T adj(U+ρ U^T) U`. Take `A` from column one, `F`
  from row one with the sign of the pivot. The row is obtained by rounding
  `R²(A+F) + R F` once. The `n+1` midpoints are only witnesses in the
  proof: there is no enumeration of chambers or trial heights in the code.
- §8 uses integer comparisons, adjacent exchanges and the contact-two
  division. §9 supplies a polynomial bit implementation on all inputs.

## Running the reference code

Python 3.10 or newer, standard library, no installation. The strict upper
triangle is in row order; a positive entry `ij` denotes arrows `i -> j`.
Indices in traces are **zero-based**, unlike the paper. For tuples starting
with a minus sign, put `--` before the tuple.

```sh
python3 -I -B one_row.py --trace --upper 12,-10,2
python3 -I -B one_row.py --trace --upper 4,-3,10
python3 -I -B one_row.py --trace --upper 1,2,-2,0,-2,2
python3 -I -B one_row.py --trace --upper 0,1,1,-1,1,-1
python3 -I -B one_row.py '[[0,2,-2],[-2,0,2],[2,-2,0]]'
python3 -I -B check_v5.py --quick
python3 -I -B check_v5.py
```

Expected decisions in order: YES, YES, NO, YES, NO. Use
`one_row.decide(B, traces=None)` on a list of lists of integers; to get
traces pass an initially empty list. Each trace is local to one component;
`P,V` at a descent endpoint are in the selected input order and final slot
order, respectively. `steps` records operations on persistent labels; a trace
is diagnostic data, not an independently checked mutation word. Very large
integers in the CLI trace are printed in hexadecimal.

The reference takes the bit bound literally. On `(12,-10,2)` one of the
initial heights already uses **122,199 bits**. The quotient in the last
crossing is only four. Even moderate examples can take considerable time.

## Implementation and checks

`one_row.py` implements selection, the one-sided integer row and the
frozen-priority descent. It rounds R up to a power of two, then uses a
certified interval to obtain absolute error at most one, as allowed at the
end of §7. In the source checkout it imports the Laurent helpers from
`../v4/laurent.py` and that module imports the two modules in `../../src-zip/`.
All three files and the supplied MIT license are included in the portable
archive. The helpers use balanced integer digits and exact Sturm arithmetic
instead of the interpolation and trace-form algorithms of §9. Only the
first column of the Laurent adjugate is needed on positive instances: the
last paragraph of §6 gives the argument using left-kernel nonvanishing.
The supplied source game uses the looser whole-component round bound.
The v5 sweep does not call the backend's adaptive height or descent code.

`check_v5.py` checks the worked triangle, positive and negative branch
examples, a 1025-bit division quotient, 40 independent cofactor calculations,
and 180 rounded coordinates against exact signs. The default full run also
checks all 1,000 cyclic triples with multiplicities 1–10 (478 YES, 522 NO)
against the rank-three criterion of Beineke–Brüstle–Hille, arXiv:math/0612213,
and 90 constructed positives in ranks 3–5 (30 per type). Comparisons with v4
share routines and are not independent verification. Use `--quick` to skip
the last two batches. Assertions must be enabled.

Rebuild the paper from this directory with `tectonic main.tex` (or an
appropriate LaTeX installation and multiple passes). The archive contains
all nine TeX files. No source from earlier manuscripts is needed to build it.
