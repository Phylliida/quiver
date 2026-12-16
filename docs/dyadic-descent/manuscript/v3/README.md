# Dyadic descent — version 3

[Paper (60 pages)](main.pdf) · [Two-page worksheet with answers](worksheet.pdf) · [Main LaTeX source](main.tex) · [Example checks](check_v3.py)

**First time through?** Try the front of the worksheet with a pencil before turning it over. The calculation needs only matrix multiplication. The shorter vector crosses two neighbours in succession, and a small change in the initial data interrupts the walk halfway. The worksheet studies the descent, not the entire decision algorithm.

## Where to look in the paper

- **How do you compress a long sequence?** The triangle on pp. 2–3 and Example 3.4 (p. 12) give the vector and matrix versions of the same division. The diagram in Example 3.1 (p. 9) distinguishes priority order, height order and slot order.
- **What does the calculation certify?** Lemmas 3.7–3.9 (pp. 13–14) explain why a division is a sequence of reversible exchanges. Theorem 7.10 (p. 30) supplies the extra sign criterion connecting the basis to mutation-acyclicity. A matrix congruence alone does not suffice.
- **What determines the order?** Follow the same two vertices and three parallel arrows in Examples 6.5, 7.7 and 8.6 (pp. 26, 29 and 35). For the orientation correction, see the triangle table on p. 31 and Appendix A.
- **Why bother with precision?** Example 9.5 (p. 41) plots the three simple heights. In Appendix A a 10-bit trial stalls despite computing the right quotient. An 11-bit trial succeeds. These are deliberately small examples; the supplied decision procedure normally starts at 64 bits.
- **When is failure conclusive?** Compare the repair in Example 10.1 (p. 44) with the rank-four obstruction on p. 55. Algorithm 11.1 (pp. 48–49) shows how the tests fit together.

## Mathematical changes from v2

The proof in §9 varies a parameter while keeping the same hidden basis. Products of two eigenrow coordinates eliminate their unknown scales. The resulting estimate on the length of an interval of positivity gives a way to choose safe heights. Appendix B checks the original precision cutoff. Appendix C uses the same argument to propose a different final step: try two rational parameters, with **O(n³ log(n(1+β))) bits per initial height**. This bound is not a cubic running time. The two-trial procedure may use more bits than a routine successful early trial.

Lemma 12.2 bounds the size of integers used **inside one descent** by O(s + nZ) bits, including on a rejected trial. Here s bounds the input entry lengths and Z the initial height lengths. The proof charges large update coefficients to drops in the product of heights. It does not assume a hidden frame.

This is an unrefereed, AI-assisted research draft. The new paper proofs are not certified by numerical tests or by the earlier Lean correctness theorem. Appendix D describes the precise scope of that theorem. Neither v2 nor the supplied decision algorithm, precision cutoff or Lean development has been changed.

## Build and reproduce

From this directory run `tectonic main.tex` and `tectonic worksheet.tex` (tested with Tectonic 0.17.0). The two builds are independent. The main paper uses 19 TeX files including its entry point; `worksheet.tex` is separate. The figures and bibliography are in the TeX sources.

Run `python3 -B -I check_v3.py` to reproduce the examples, local inequalities and small comparison batches. No external Python packages are needed. The companion script implements Appendix C separately in `two_trial_decide`; the supplied program continues to use Algorithm 11.1. The comparison uses the same selection and descent libraries, so it is not an independent correctness proof.

The ZIP contains the unmodified Python modules, their six regression tests and the supplied MIT license under `supplied/`. In a checkout, the checker instead finds the originals under `../../src-zip/`. A directory containing the two modules may also be supplied explicitly as a command-line argument. To run the regression tests, change into that directory and run `python3 -B -m unittest -v test_mutation_acyclic_dyadic.py`.
