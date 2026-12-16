# Mutation-acyclicity in polynomial time — v5.2

Read [the 25-page paper](main.pdf) or jump to the decision algorithm on p. 22. This is an AI-assisted working manuscript, not a refereed or formally verified result. It concerns skew-symmetric integer exchange matrices. It does not claim that a shortest mutation word can be printed in polynomial time.

- For the running triangle, read pp. 6, 14, 15 and 21. Page 23 explains why the length of a mutation word matters.
- For two tests of the argument, see the change of pivot on p. 9 and the sign-passing negative instance on p. 18.
- For exact comparisons without large prescribed initial precision, see Appendix A, pp. 23–25.
- [Review](review/REPORT.md) · [score ledger](review/scores.csv). The review compares against the separate v5.1 release. It is a self-assessment of writing, not a certificate of mathematical correctness.

Build `main.tex` with `tectonic main.tex` (tested with Tectonic 0.17.0), or use a current TeX installation with the packages named in `main.tex`. Run `python3 -I -B check_examples.py` with assertions enabled. The checker uses only the Python standard library and covers finite examples, not the general decision procedure. The solver and its tests remain unchanged in the v5.1 release at `../../lazy/` in the project checkout; they are not required to build this paper.
