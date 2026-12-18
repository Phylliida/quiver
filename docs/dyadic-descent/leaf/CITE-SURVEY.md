# Citation survey of draft 4: where a published result can replace or shorten our own proof

Agent LEAF, 2026-12-18. Scope: all of `manuscript/final/*.tex`, including `appendix.tex`. Statement numbers
are the compiled ones (`main.aux`). "Verified" means the statement and number were checked against a local
copy (path given); "unverified" means the number comes from secondary sources and must be checked before use.

Overall: the draft already cites the literature for everything deep outside Section 7. The main gain is
Section 7 itself (about 300 LaTeX lines, with its appendix part). The other items are small: a few lines each,
or a citation added next to a short proof.

## A. Section 7 (whole): replace by the leaf reduction — HIGH value

| Our statement | Citable result (exact) | What it replaces |
|---|---|---|
| Alg 7.3, Prop 7.6 (psd case decided by the insertion game), Lemma 7.4, Ex 7.5 | Leaf reduction, `LEAF-PROOF.md`. Ingredients: **[BMR08, Cor. 5.3]**, **[CK06, Thm. 4 and Cor. 3]**, **[HR81, Lemma 3.1 and §1 p. 126]**, [BMRRT06, Props. 1.1, 1.3, 1.6, 1.7, Thm. 3.3], [CB, §4, §7] | all of Section 7 and appendix lines 502–636. Cost: the psd branch becomes `n` calls of steps 3–6 on `n+1` vertices (Thm 8.3: `n^26 → n^27`) |
| Lemma 7.1 (switching), Cor 7.2(a)–(d) | not needed after the replacement. For the record: 7.2(a)'s congruence is [Se, Thm 1.4]. 7.2(b) is [CB, §4 Classification (2)] (radical `Zδ`, `δ` sincere and positive) | — |
| Remark 7.7 ("no classification used") | no longer true: the new proof uses the Dynkin/Euclidean dichotomy [CB §4] and tame hereditary theory [HR81] | — |

Verified sources (paths under `docs/papers/`):
- BMR08 published Cor 5.3: `bmr-math0412077/cmh-published.pdf`. The arXiv source lacks it.
- CK06 published: `caldero-keller-II-math0510251/published.pdf` (numdam).
- HR81: `happel-ringel-construction-lnm903/paper.pdf`.
- BMRRT arXiv: `bmrrt-math0402054/main.tex`.

## B. Section 2

| Our statement | Citable result | What it replaces / value |
|---|---|---|
| (2.7) `B' = L^T(E^T−E)L` (proof of Prop 2.6, 5 lines) | Nakanishi–Zelevinsky, *On tropical dualities in cluster algebras*, Contemp. Math. 565 (2012), **eq. (2.9)** in Remark 2.1: `D B_t = C^T·DB·C`, and eq. (2.8) `G B_t = B C` (= FZ IV, (6.14)). Here `D = I`, `B = E^T−E`, `C = L`. Hypothesis: sign-coherence of `c`-vectors, which holds for skew-symmetric `B` by DWZ10 Thm 1.7 (or by [ST, Thm 1.4](i) here). Verified against `nakanishi-zelevinsky-1101.3736/main.tex` (equation counters per section; numbers counted, not compiled) | optional; saves the induction paragraph, but our proof is short and self-contained |
| (2.6) `c`-vector mutation rule with the sign `σ` | NZ12 eq. (1.?) "C-matrix mutation" / FZ IV (5.9) under sign-coherence. Number **unverified** | optional citation next to the formula |
| Prop 2.3 (exchanges keep upper unitriangularity) | The braid group action on unipotent upper-triangular matrices, Bondal, *A symplectic groupoid of triangular bilinear forms and the braid group*, Izv. Math. 68 (2004), §2, as reviewed in [FN, §17] (`σ_k(U) = G U G^T`, (17.1)–(17.6) of arXiv 2406.03604v3; definition numbers **unverified**, extraction failed) | optional: say "these are the signed-braid moves of [Bondal, §2], [FN, §17]"; keep our 4-line proof |
| Lemma 2.2 (`c_U = s_1⋯s_n`, `χ_U(x,y) = −χ_U(y, c_U x)`) | classical (Coxeter transformation as product of reflections; e.g. [FN, §17] for unipotent `U`, [CB §7] for Euler forms). No exact number verified | keep the proof (5 lines) |
| Prop 2.6 (certificate) | already a restatement of [ST, Thm 1.4] with [IS, Thm 4.1]; also [NT, Prop 2.11, Thm 5.2] (unpublished) | already cited; keep the deduction |

## C. Section 3 (Coxeter transformation)

| Our statement | Citable result | Value |
|---|---|---|
| Prop 3.1 (largest real root `ρ` of `f_E` is simple and `> 1`, with positive nullvectors `η, ξ`) | de la Peña–Takane, Arch. Math. 55 (1990) 120–134, main theorem: for connected wild `kΔ`, `ρ(Φ) > 1` is a simple root of the Coxeter polynomial, with eigenvectors `y^±` with positive coordinates. Also Ringel, Math. Ann. 300 (1994) 331–339. Both are already in our bibliography. **Theorem numbers unverified**: the papers are not on hand; the statement is confirmed by de la Peña's ICTP 2006 notes p. 16 (web), and a MaRDI review suggests dlPT may restrict to bipartite orientation, so **check that dlPT covers every acyclic orientation** | moderate: shortens the proof of Prop 3.1 to a citation plus the definition of `η, ξ`. Lemma 3.2 (arrow inequality) must stay, since it feeds (3.6), Lemma 3.3 and Thm 3.4 |
| Lemma 3.3 (sink reflection changes one dual vector) | classical reflection functors / APR tilting (BGP 1973; Auslander–Platzeck–Reiten, TAMS 250 (1979)). At class level it is the formula for the simple basis after reflection | keep (short) |
| Thm 3.4(c) (`av ≠ 0` and `Φ^k v` eventually has the sign of `av` for every real root `v`) | related to dlPT's criterion: an indecomposable `X` is preprojective / regular / preinjective according to signs of `⟨y^±, dim X⟩`. Not the same statement; **unverified** | low; mention as related work |

## D. Sections 4–6

| Our statement | Citable result | Value |
|---|---|---|
| Prop 4.2 (seed orders compatible) | already [Ne, Lemmas 4.7, 5.8, proof of Thm 1.1] + [FN, Cor 14.10] (+ [NT, Thm 5.1]) | already cited |
| Lemma 4.3 (gauge exponents) | none found; closest is Seven's admissible quasi-Cartan companions [Se, Thm 1.4] and BGZ (J. LMS 73 (2006)) Prop 1.4 (sign choices on chordless cycles). Not the same statement | keep |
| Lemma 5.9 (gap `a^2 + b^2 > c·ab`) | rank-2 real-root subsystem argument; no exact citation found | keep |
| Lemma 5.10 (route) | already [IS, Thm 4.1], [HR, Lemma 4.1], [BRT, Lemma 1.3] | already cited |
| Lemma 6.2(a)(b) (Cauchy root bound; Liouville / norm bound) | standard (e.g. Mignotte, *Mathematics for Computer Algebra*, or [ET]). Our proofs are 3–4 lines | keep; optionally add "standard, cf. [ET]" |
| Sturm sequences, root isolation (Thm 8.3) | already [ET] | already cited |

## E. Section 8 and the introduction

| Our statement | Citable result | Value |
|---|---|---|
| §8.1 "mutation never connects or disconnects; mutation-acyclic iff each component is" | folklore; e.g. [BMR08] uses it implicitly. Our 4-line argument is fine | keep |
| Thm 8.2 psd branch | becomes [BMR08, Cor 5.3] + Lemma 7.2 (`LEAF-PROOF.md`) | see A |
| Intro: "No shorter route exists" for `Q_m` | already [BBH, Sec. 2, proof of Lemma 2.1] | already cited |
| Intro: decidability | already [Ta, Thm 1.1] | already cited |
| Intro "What we use" list | add BMR08 Cor 5.3, CK06 Thm 4/Cor 3, HR81 Lemma 3.1, BMRRT06; remove Seven | see A |

## F. New bibliography entries (if A is adopted)

- [BMR08] A. B. Buan, R. J. Marsh, I. Reiten, *Cluster mutation via quiver representations*, Comment. Math.
  Helv. 83 (2008), 143–177. Cor. 5.3, Thm. 5.1, Thm. 6.1.
- [BMRRT06] A. B. Buan, R. Marsh, M. Reineke, I. Reiten, G. Todorov, *Tilting theory and cluster
  combinatorics*, Adv. Math. 204 (2006), 572–618; arXiv:math/0402054. Props. 1.1, 1.3, 1.6, 1.7, Thm. 3.3,
  Prop. 3.5.
- [CK06] P. Caldero, B. Keller, *From triangulated categories to cluster algebras II*, Ann. Sci. École Norm.
  Sup. (4) 39 (2006), 983–1009; arXiv:math/0510251. Thm. 4, Cors. 2–4, Thm. 5.
- [HR81] D. Happel, C. M. Ringel, *Construction of tilted algebras*, in: Representations of Algebras (Puebla,
  1980), Lecture Notes in Math. 903, Springer, 1981, 125–144. §1 (p. 126), Lemma 3.1 (p. 132).
- Optional:
  - [BMRT07] A. B. Buan, R. J. Marsh, I. Reiten, G. Todorov, *Clusters and seeds in acyclic cluster
    algebras*, Proc. AMS 135 (2007), 3049–3060 (Appendix with Caldero and Keller, Thm. A.1).
  - [CL20] P. Cao, F. Li, *The enough g-pairs property and denominator vectors of cluster algebras*,
    Math. Ann. 377 (2020), 1547–1572, Thm. 6.2 (arXiv v2 numbering).
  - [NZ12] T. Nakanishi, A. Zelevinsky, Contemp. Math. 565 (2012), eqs. (2.8)–(2.9).
- Drop [Se] if A is adopted (used only in Section 7).
