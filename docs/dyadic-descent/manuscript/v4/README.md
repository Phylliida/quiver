# A Laurent matrix for quivers — v4

`main.pdf` is a 15-page research draft on choosing an order for dyadic descent.
Read the triangle in §1 first. For the algorithm, read §§2–3 and §§6–7.
Sections 4–5 give the mutation formula and the deletion and wall consequences.
The main formula is Theorem 3.3. See also the all-negative cofactor example in §5:
the method needs **a nonzero cofactor, not a positive one**, in wild type.

This is a companion to the 60-page v3 manuscript, not a replacement for its
proofs of the seed, spectral, game and descent results. In the checkout these
are at `../v3/main.pdf`; the discussion of the two earlier research sessions
is in `../../../connectome-import/V4-REVIEW.md`. Neither external document is
needed to run the program or build this draft. The new arguments and code are
not peer-reviewed or Lean-verified. The earlier Lean result is for a different
preprocessing algorithm.

## Running the exact prototype

Python 3, standard library. Run from this directory, either in the checkout
or after extracting `laurent-v4.zip`. The portable archive includes unmodified
Python dependencies, tests and their MIT license under `supplied/`. In the
checkout the same files are loaded from `../../src-zip/`.

```sh
python3 -I -B laurent.py --upper --trace 12,-10,2
python3 -I -B laurent.py --upper --trace 4,-3,10
python3 -I -B laurent.py --upper --trace 0,1,1,-1,1,-1
python3 -I -B laurent.py --upper --trace 1,2,-2,0,-2,2
python3 -I -B laurent.py --trace '[[0,2,-2],[-2,0,2],[2,-2,0]]'
```

Expected answers: YES, YES, YES, NO, NO. `--upper` takes the strict upper
triangle in row order. Use `--` before a tuple beginning with a minus sign.
The default is a JSON matrix. The API is `laurent.decide(B, traces=None)`.
Supply an empty list for `traces` to get a diagnostic per tested component.
Vertices are zero-based; each component's `vertices` gives the translation
to input labels. `order` and `last` use local indices; polynomial coefficients
are in **ascending** degree. A trace is not a certificate. `stop: extension`
means the one-vertex branch was used; the final Boolean tells whether it worked.

`cochain`, `evaluate`, `branch`, `polynomials` and `select` expose the
construction on a connected nonempty input. `polynomials` returns the
determinant and the first adjugate column multiplied by the common monomial
in §7.2, or `None` on a failed guard. `decide` uses an actual path or a
sign-and-frame test for acceptance. Successful matrix construction alone is
insufficient, and no consistency of the prescribed periods is assumed on NO
inputs. The local mutation law is a theorem in the draft about positive inputs,
not a solver subroutine for arbitrary inputs.

## Verification and build

```sh
python3 -I -B check_v4.py
# The original tests in a portable extraction:
(cd supplied && python3 -B -m unittest test_mutation_acyclic_dyadic)
# Compile the manuscript, with the six section files in this directory:
tectonic main.tex
```

The v4 tests use assertions; don't pass `-O`. They include:

* all 1,000 cyclic triples with weights 1 through 10 against the independent
  rank-three criterion (478 YES, 522 NO);
* 300 constructed positives, 100 per type, using two BFS roots;
  1,500 local mutation steps verified at two rational values, including 339
  with an edge disappearing;
* all 15,625 labelled rank-four inputs with entries of magnitude at most two
  (12,595 YES and 3,030 NO) and 320 additional inputs of ranks 5–8 against
  the v3 implementation;
* examples from the text, sign and permutation checks, and 420 integer solves.

The v3 differential tests share routines for exact algebra, extension and
descent. These checks are not a proof. A single large integer evaluation makes
the Laurent code short, but it trades arithmetic operations for operand size;
there is no claim of a cubic bit bound or a practical speedup on every input.
