# Sources on hand (local copies, not committed)

The axioms of `lean/` are checked against these papers. The downloaded files live in the
subdirectories below (git-ignored); re-fetch with `fetch.sh`.

| Directory | Paper | Used for |
|---|---|---|
| `fu-keller-0710.3152` | C. Fu, B. Keller, *On cluster algebras with coefficients and 2-Calabi-Yau categories*, Trans. AMS 362 (2010), arXiv:0710.3152 | axiom `fuKeller_gvec_mutation` (Thm 6.3(e), §6.6); conventions (§2.1, §2.3, §6.2 Example) |
| `dehy-keller-0709.0882` | R. Dehy, B. Keller, *On the combinatorics of rigid objects in 2-Calabi-Yau categories*, IMRN 2008, arXiv:0709.0882 | `IndexData.ind_mut` (Thm 3.1, §3, §4) |
| `palu-math0703540` | Y. Palu, *Cluster characters for 2-Calabi-Yau triangulated categories*, Ann. Inst. Fourier 58 (2008), arXiv:math/0703540 | `IndexData.ind`, `ind_self`, `ind_proj` (§2.1, Lemma 2.1) |
| `fomin-zelevinsky-IV-math0602259` | S. Fomin, A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007), arXiv:math/0602259 | `g`-vectors (Def 7.10, Prop 7.8) in `ClusterAlg.lean` |
| `bmrrt-math0402054` | A. Buan, R. Marsh, M. Reineke, I. Reiten, G. Todorov, *Tilting theory and cluster combinatorics*, Adv. Math. 204 (2006), arXiv:math/0402054 | `complement` (Thm 5.1), `tauC_*` (Prop 1.3), Hom/Ext in `C` (Prop 1.7), `IsCT` (Thm 3.3) |
| `keller-1202.4161` | B. Keller, *Cluster algebras and derived categories*, arXiv:1202.4161 | background |
| `plamondon-1004.0830` | P.-G. Plamondon, *Cluster algebras via cluster categories with infinite-dimensional morphism spaces*, arXiv:1004.0830 | background |
| `speyer-thomas-1203.0277` | D. Speyer, H. Thomas, *Acyclic cluster algebras revisited*, Abel Symp. 8 (2013), arXiv:1203.0277 (`main.tex`) | axiom `speyerThomas` (Thm 1.4); formalization blueprint `docs/st-formalization/BLUEPRINT.md` |
| `reading-speyer-frameworks-1111.2652` | N. Reading, D. Speyer, *Combinatorial frameworks for cluster algebras*, IMRN 2016, arXiv:1111.2652 (`framework40.tex`) | [ST, Thm 7.1] = RS Thms 3.25, 3.26 (Lemmas 3.27, 3.28, Prop 2.13) |
| `igusa-schiffler-0901.2590` | K. Igusa, R. Schiffler, *Exceptional sequences and clusters*, J. Algebra 323 (2010), arXiv:0901.2590 | Hurwitz transitivity (Thm 1.4), Thm 4.1 used in [ST, §8] |
| `buan-reiten-thomas-mnc-1007.0928` | A. Buan, I. Reiten, H. Thomas, *From m-clusters to m-noncrossing partitions via exceptional sequences*, Math. Z. 271 (2012), arXiv:1007.0928 | [ST, Lemma 4.1] = Lemma 1.2; [ST, Thm 4.11] = Thm 6.9 (`mu_rev`) |
| `buan-reiten-thomas-three-mutations-1005.0276` | A. Buan, I. Reiten, H. Thomas, *Three kinds of mutation*, J. Algebra 339 (2011), arXiv:1005.0276 | [ST, Prop 4.4] = Thm 1.4 (Hom-Ext quiver acyclic) |
| `hubery-cluster-complex-0812.1475` | A. Hubery, *The cluster complex of an hereditary artin algebra*, Algebr. Represent. Theory 14 (2011), arXiv:0812.1475 | [ST, Thm 4.10] = Thm 19 (polytope; connectivity) |
| `hubery-krause-1310.1907` | A. Hubery, H. Krause, *A categorification of non-crossing partitions*, JEMS 18 (2016), arXiv:1310.1907 | exceptional sequences, braid action, Igusa–Schiffler for hereditary algebras (§4) |
| `ingalls-thomas-math0612219` | C. Ingalls, H. Thomas, *Noncrossing partitions and representations of quivers*, Compos. Math. 145 (2009), arXiv:math/0612219 | background (wide subcategories, noncrossing partitions) |
| `crawley-boevey-exceptional-1992` | W. Crawley-Boevey, *Exceptional sequences of representations of quivers*, Representations of algebras (Ottawa 1992), CMS Conf. Proc. 14 (1993) 117–124 (scanned `paper.pdf`, no text layer) | braid action (Lemmas 6, 8, 9), transitivity; perpendicular categories (Lemmas 1–5) |

Not available online: C. M. Ringel, *The braid group action on the set of exceptional sequences of a
hereditary artin algebra*, Contemp. Math. 171 (1994) 339–352 (no PDF on Ringel's publication list).

Numbering refers to the arXiv versions (theorem counters as in the LaTeX sources).

Added for the FK blueprint (`docs/fk-formalization/`, 2026-11-20):

| Directory | Paper | Used for |
|---|---|---|
| `nakanishi-zelevinsky-1101.3736` | T. Nakanishi, A. Zelevinsky, *On tropical dualities in cluster algebras*, Contemp. Math. 565 (2012), arXiv:1101.3736 (`main.tex`) | `G`-matrices (`GMat.lean`: Prop 1.3, Thm 1.2), left-end formula (`LeftEnd.lean`: Prop 1.4); FK blueprint `docs/fk-formalization/BLUEPRINT.md` (Thm 1.2, Prop 1.4, Prop 4.2(v) = FZ Conj 7.12, proofs in §3–4) |
| `dwz-0904.0676` | H. Derksen, J. Weyman, A. Zelevinsky, *Quivers with potentials and their representations II: applications to cluster algebras*, J. AMS 23 (2010), arXiv:0904.0676 (`main.tex`) | FK blueprint: Thm 1.7 (`th:fg-conjectures`) proves FZ IV Conj 5.4, 5.5, 6.13, 7.10, 7.12 for skew-symmetric `B`; with FZ IV Prop 5.6 this is sign-coherence of `c`-vectors for every initial seed |

Added for the Tang undecidability formalization (`docs/tang-undecidability/`, 2026-11-29):

| Directory | Paper | Used for |
|---|---|---|
| `tang-2611.00158v2` | Tang, *Undecidability of quiver mutation equivalence*, arXiv:2611.00158v2 (`Quiver_Mutation.tex`, `paper.pdf`, from hexagonmath.org) | the whole reduction (Track Q, `BLUEPRINT-Q.md`) |
| `simpson-2005-slick-word-problem` | S. G. Simpson, *A slick proof of the unsolvability of the word problem for finitely presented groups* (seminar notes, 2005; Aanderaa–Cohen modular machines) (`paper.pdf`, `paper.txt`) | Novikov–Boone (Track N, `BLUEPRINT-N.md`) |

Not fetched: Stillwell, Bull. AMS 6 (1982) 33–56 (ams.org bot check); Aanderaa–Cohen, *Modular machines I, II*, Word Problems II (1980) (not online).
| `aanderaa-cohen-1980-modular-machines` | S. Aanderaa, D. E. Cohen, *Modular machines, the word problem for finitely presented groups and Collins' theorem*, Word Problems II (1980) 1–16 (`paper.pdf`, `paper.txt`; copied from the user's `~/math/priorgroupforms/tactus-group-theory/`) | primary source for Track N: §1 TM → modular machine (two pairs per configuration, two quadruples per quintuple; halting on a blank tape is assumed via their ref. [18]), §2 Theorem A |
| `miller-cgt-notes` | C. F. Miller III, *Combinatorial group theory* (lecture notes) (`paper.pdf`, `paper.txt`; copied from `~/math/priorgroupforms/verus-group-theory/CGTMiller.pdf`) | HNN extensions, Britton's lemma, background |

Also on disk (not copied, 22 MB): D. E. Cohen, *Combinatorial Group Theory: A Topological Approach*,
`~/math/priorgroupforms/tactus-group-theory/Combinatorial Group Theory_ A Topological Approach.pdf`.

Added for the kernel-descent blueprint (`docs/kernel-descent/`, 2026-11-29):

| Directory | Paper | Used for |
|---|---|---|
| `beineke-bruestle-hille-math0612213` | A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov equation*, arXiv math/0612213 | rank-3 case of kernel-vector descent (Lemma 2.1(a), Thm 1.2(5)) |
| `grabowski-graded-1309.6170` | J. Grabowski, *Graded cluster algebras*, arXiv 1309.6170 | transported kernel vector = grading (Def. 3.1, Lemma 3.7) |
| `booker-price-thesis-2017` | J. Booker-Price, PhD thesis (Lancaster 2017), arXiv 1803.02341 | minimal representatives / positive degrees (Alg. 4.3.3, Thm 4.3.16) |

Not obtained: E. Hindmarch, *Degree growth in graded cluster algebras*, PhD thesis (Lancaster 2026), eprints.lancs.ac.uk/id/eprint/235220 — to read before any novelty claim.

Added for the ZF/ZFC machine instance (`docs/executable/ZF-MACHINES.md`, 2026-11-29; provenance, hashes there):

| Directory | Source | Used for |
|---|---|---|
| `k211-patel` | S. Patel, K211 review packet (bbchallenge wiki), 211-state TM, blank halting ⟺ ZFC ⊢ ⊥ (Lean 4.32.1; PA in Metamath Zero) | `Exec/ZFMachine.lean` (`zfTable`, `zf_halts_iff`) |
| `k215` | V. Reshetnikov, ProveIt @c9dc7932, 215-state TM (Lean 4.32.0, Rocq 9.1; PA proof by E. Glazer) | `zfTable215`, `zf215_halts_iff` |
| `jamesyc-BusyBeaver` | J. Chang, ZF192 (independence only; rejected); 71 MB clone, only `ZF192/` inspected | — |
| `klr-adian-rabin` | M. Kegel, S. Y. Li, Q. Ren, Lean 4 formalization `32805433/Adian-Rabin` @fb4a401 (MIT, Lean/Mathlib v4.33.0, 28.3k lines): `∃ P : FP 3 9, ¬ ComputablePred P.wordProblem` and two Adian–Rabin families | assessment `docs/size-reduction/KLR.md` |
| `klr-2609.10461` | M. Kegel, S. Y. Li, Q. Ren, *Small undecidable groups and unrecognizable 4-manifolds*, arXiv:2609.10461v1 (abstract, PDF, TeX source) | assessment `docs/size-reduction/KLR.md` |
| `ren-3rel` | Q. Ren, *Three-Relator Universal Group, Four-Relator Adian–Rabin Family, and Unrecognizability of #²(S²×S²)*, hexagon 2611.00112v1 (PDF, source zip); Lean repo `32805433/Small-Groups` @4a302a9 (MIT, Lean/Mathlib v4.35.0, 602 files; the theorem cone is 577 modules, 89.4k lines, Mathlib only; audit allows only the 3 standard axioms, no native_decide) | plan `docs/size-reduction/REN.md` |
| `burcroff-neville-2605.12865` | A. Burcroff, S. Neville, *Eventual sign coherence*, arXiv:2605.12865 (TeX, PDF) | `docs/sign-coherence/NOTE.md` |
| `gekhtman-nakanishi-1904.00971` | M. Gekhtman, T. Nakanishi, *Asymptotic sign coherence conjecture*, arXiv:1904.00971v2 (Exp. Math. 2022) | `docs/sign-coherence/NOTE.md` |

Added by the formalization survey (2026-12-07):

| Directory | Paper | Used for |
|---|---|---|
| `fomin-zelevinsky-I-math0104151` | S. Fomin, A. Zelevinsky, *Cluster algebras I: Foundations*, JAMS 15 (2002), arXiv:math/0104151 | Laurent phenomenon (Thm 3.1, caterpillar lemma), `Laurent/` |
| `fwz-ch6-2008.09189` | S. Fomin, L. Williams, A. Zelevinsky, *Introduction to cluster algebras, Ch. 6*, arXiv:2008.09189 | Laurent phenomenon background |
| `fwz-ch45-1707.07190` | S. Fomin, L. Williams, A. Zelevinsky, *Introduction to cluster algebras, Ch. 4–5*, arXiv:1707.07190 | background |
| `fomin-neville-2406.03604` | S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 | FN companions, Thm 7.1, `FPST/` |
| `neville-2409.17832` | S. Neville, arXiv:2409.17832 | totally proper orders |
| `fpst-morsifications-1711.10598` | S. Fomin, P. Pylyavskyy, E. Shustin, D. Thurston, *Morsifications and mutations*, J. LMS 105 (2022), arXiv:1711.10598 | FPST items, `FPST/`, `FPSTData/` |
| `monodromy-plane-curves-2608.12484` | R. Casals, *Monodromy of plane curve singularities and quiver mutation*, arXiv:2608.12484 | graded Euler matrix, `FPST/` |
| `barot-marsh-1112.2300` | M. Barot, R. J. Marsh, *Reflection group presentations arising from cluster algebras*, Trans. AMS 367 (2015), arXiv:1112.2300 | `BarotMarsh/` |
