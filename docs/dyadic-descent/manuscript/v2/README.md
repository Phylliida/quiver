# Dyadic descent — version 2

[Read the paper](main.pdf) · [LaTeX entry point](main.tex)

This version starts from a calculation and builds the proof around what it leaves unexplained. It assumes familiarity with quivers and linear algebra. The mutation convention is in §2.1. Neither the code nor the formalization is required to read the proof.

## A first pass through the examples

- **What is the algorithm trying to recover?** Start with the triangle on p. 2. Compare the basis change there with the update of the two columns of numbers in Example 3.3 (p. 10). Appendix A shows the actual integer heights from the implementation.
- **Where do the heights and the order come from?** Follow the same three arrows between two vertices in Examples 6.5, 7.7 and 8.6 (pp. 24, 28 and 33). Theorem 7.10 is the certificate; Theorem 8.10 explains why one order is enough.
- **When can the algorithm reject?** Compare the repair in Example 10.1 (p. 40) with the last example of Appendix A. The complete decision procedure is Algorithm 11.1 (p. 45).

## What changed

- The integer algorithm and its guarantees now precede the cluster-algebra argument. Representation theory is introduced at the point where a sweep needs a route through intervening columns.
- The no-repeat argument uses relative order at the first putative repetition. Balancing projective slopes gives one positive chamber, and that chamber gives eventual signs. Selection uses triangular solves and a direct change at a sink instead of rerooting an entire cluster pattern.
- Section 9 explains a second positive functional in the same chamber. Appendix B works through the size estimates. The manuscript retains the supplied program's cutoff, not the smaller suggested budget. The direct winding recursion in §8 is an optional alternative; the independent-cycle implementation is also proved.
- The source game and a blocked example now come before the supporting algebra. Appendix C explains the scope of the Lean development.

## Status and build

This is an unrefereed working manuscript. The new arguments, in particular the estimate in Appendix B, are not certified by the earlier formalization or by the tests. The review of the earlier version is not a grade for this one. No executable or Lean sources are changed or bundled here.

All 18 `.tex` files belong in one directory. Run `tectonic main.tex` there (tested with Tectonic 0.17.0). The bibliography is in `biblio.tex`; no BibTeX step or external figures are needed. For comparison in the repository, `../` holds the earlier manuscript, `../../src-zip/` the Python implementation, and `../../simplifications/` the companion note and sink checker.
