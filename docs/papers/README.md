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

Numbering refers to the arXiv versions (theorem counters as in the LaTeX sources).
