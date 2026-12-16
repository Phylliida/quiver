# Recognizing mutation-acyclic quivers by projection to the Coxeter plane · draft 6.1

[Paper, 25 pp.](main.pdf) · [Writing study, 5 pp.](study/study.pdf) · [Example-reference index](study/index.txt)

This is an expository revision of the project's draft 6. The mathematical objective is unchanged: a polynomial bit-time **decision** procedure for quivers with binary arrow multiplicities. The code is the same exact-on-the-wall solver. This is AI-assisted work, not independently refereed or formally checked. It does not prove an ordinary-width cubic bound. Prior decidability for skew-symmetrizable inputs is credited to Tang.

## A way to read the revision

1. **pp. 1–4.** Start at the triangle in Figure 1. Each mutation on the short route reduces `m` by one. Try finding the columns of (1.3) before reading Lemma 2.4. Division avoids writing out `m` reflections. The inverse basis, however, has the wrong signs. Example 2.8 corrects them.
2. **pp. 5–10.** In Example 3.4 the three heights come straight from the arrow matrix. Remark 3.2 explains the special role of rank three. Figure 3 illustrates why the wall proof has one choice per vertex even when the chosen height is zero.
3. **pp. 10–13.** Distinguish the nullvector that recovers the order from the eigenrow that tests it. Compare Examples 5.8 and 5.9. Why can two vectors have identical projections in one example but not in the other?
4. **pp. 13–19.** The moving basis is not the hidden simple basis. The point of Lemma 6.5 is that each finite history can be analyzed in a single simple basis. Figure 4 illustrates why two determinants suffice to bound the hidden coordinates, including directions invisible to the height.
5. **pp. 19–21.** Algorithm 8.1 gives the order of execution, followed by the bit bound. Remark 8.2 returns to the triangle: exact quotient five versus nearby quotient four. The appendices cover the seed criterion, cycle periods and semidefinite insertion algorithm.

The study distinguishes two solo texts from three joint works. It describes specific expository decisions and their use here, not a claim about any individual's contribution to a coauthored paper. The triangle example and the idea of reusing it predate this revision. No author studied here is being credited with the new manuscript or its verification.

## Examples and checks

Requires Python 3.10+, standard library only. Use a skew-symmetric integer matrix as JSON or a comma-separated strictly upper triangle in row order. Indices in the program start at **zero**. A trace records root exchanges, not a mutation sequence.

```sh
python3 -I -B plane.py --upper --trace 12,-10,2
python3 -I -B plane.py --upper --trace 2,2,-2,1,2,0
python3 -I -B plane.py --upper --trace 0,0,1,1,-2,2
python3 -I -B plane.py --upper --trace --reverse-ties 0,0,1,1,-2,2
python3 -I -B plane.py '[[0,2,-2],[-2,0,2],[2,-2,0]]'
python3 -I -B check_geometry.py
python3 -I -B check_plane.py --full
```

Expected answers are YES, NO, YES, YES, NO. The third and fourth calls have different acyclic representatives. `--bits` sets the initial interval precision, not a tolerance; `--anchor` chooses a slot in the selected order modulo component size. In Python call `plane.decide(B)` or `plane.decide(B, traces, detail=True)` with an empty list `traces`. For a leading negative weight use `--upper -- -1,2,-3`.

The implementation reuses the v6 basis bookkeeping, Laurent construction, sign arithmetic and source game. It uses isolating intervals and polynomial zero tests rather than the trace signatures in §8, and a power-of-two box exceeding the paper's `J`. It checks the final Euler congruence. The archive includes the dependencies under `backend/` and the original MIT license in `backend/supplied/LICENSE`. In the project checkout the imports use `../../lazy/`, `../v4/` and `../../src-zip/`.

`check_geometry.py` uses independent integer and quadratic arithmetic. It now also checks 202 parameters of the triangle family, including `m=10**100`, both shifts of basis and the formula for the height row. `check_plane.py --full` uses a rank-three criterion, generated positives, replay of exchange logs and comparisons with the supplied solver on every labelled rank-four input of absolute weight at most two and 320 seeded higher-rank examples. Finite agreement, especially with shared backend code, is not verification of the proof.

## Rebuilding the documents

```sh
tectonic main.tex
(cd study && tectonic study.tex)
```

All four vector figures are included. To redraw them, use `python3 -I -B figures.py` with DejaVu fonts and `rsvg-convert` supporting PDF 1.5. The study's source PDFs are not redistributed. To regenerate its mechanical location index, save the five versions linked on p. 5 as `0004083.pdf`, `1005.1086.pdf`, `0104151.pdf`, `2406.03604.pdf`, and `1608.05735.pdf`, respectively for Fomin's walk paper, his ICM article, Fomin–Zelevinsky, Fomin–Neville, and Fomin–Williams–Zelevinsky. Run `python3 -I -B study/map_examples.py PATH_TO_PDFS` with Poppler's `pdftotext` installed. File hashes can vary if PDFs are rebuilt upstream. The script does not measure quality or attribute authorship.
