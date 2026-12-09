# Congruent companions, inequivalent acyclic quivers: the 11 genuine rank-4 census pairs

Agent CONGMA, 2026-12-08. Lean: `lean/QuiverMutation/CongMA/Pairs.lean` (build:
`lake build QuiverMutation.CongMA.Pairs`; axioms: `CongMA/CheckAxioms.lean`, only `propext`,
`Classical.choice`, `Quot.sound`).

## Census provenance

* Scripts: `src/acyc.py` (reflection classes of connected acyclic rank-4 quivers, weights ≤ W;
  `refl_class` = least canonical form, up to relabelling, over the sink/source reflection class),
  `src/e15b_gen.py` → PARI/GP (`src/e13_congruence.gp`, buckets of equal Alexander polynomial, i.e. equal
  cosquare charpoly), `src/e17c_gen.py` + `src/e17_congr_general.gp` (`congrG`, which decides the pairs
  `e15b` left unhandled), `src/e16_opptype.py` (Python re-check of every certificate, and the
  classification).
* Outputs: `out_e15b_W{2,3,4,5}.txt`, `out_e17c_W{2,3,4,5}.txt` (repo root). Journal: `docs/journal.md`
  (search for "e15", "e17", "COMPLETE W<=5").
* Totals (W ≤ 5): 8345 reflection classes; 11356 pairs with equal Alexander polynomial; **96 congruent pairs**
  (85 opposite-type, 11 genuine), 11260 not congruent, 0 undecided. Rerun of `src/e16_opptype.py` on
  2026-12-08: `out_e15b_W4` 10 opp, `out_e15b_W5` 82 opp + **11 GENUINE**, `out_e17c_W5` 3 opp (total 85 + 11).
  All certificates re-verified in Python by `e16`; the 11 genuine ones are re-verified in the Lean kernel.

## Conventions (census = library = Fomin–Neville)

* Tuple `(b12, b13, b14, b23, b24, b34)`, all `≥ 0`: `b_ij` arrows `i → j` for `i < j`. Lean: `CongMA.qv`,
  library convention `b_ij > 0` ⇔ arrows `i → j`. The identity is a topological order (`UpperLabelled`),
  hence in Λ (`CKFin.inLambda_of_upper`).
* Census `U(a) = [[1,-b12,-b13,-b14],[0,1,-b23,-b24],[0,0,1,-b34],[0,0,0,1]]` = library `companion B`
  (FN Def 4.2 convention `-B = U - Uᵀ`; same as `FNPair/Big.lean`'s `companionAt`).
* Congruence certificate: `gᵀ U(a) g = U(b)` (`e16`: `mul(mul(tr(g), U(a)), g) == U(b)`), i.e.
  `COQ.IntCongr U(a) U(b)` (`U' = G U Gᵀ`, `G = gᵀ`), the same form as `FNPair.fn_congruent_opp`.
* **opposite-type**: `refl_class(a) = refl_class(-b)`, i.e. `Q_b` is reflection equivalent (up to
  relabelling) to the opposite quiver `Q_a^op` (`B ↦ -B`). **genuine**: `Q_b` is reflection equivalent
  neither to `Q_a` nor to `Q_a^op`.

## The 11 genuine pairs

`#` = census line in `out_e15b_W5.txt`; `f` = cosquare charpoly = Alexander polynomial; arrow counts
`Σ|b_ij|` over all `(i,j)`; `max|g|` = largest certificate entry.

| # | Q | Q' | f | line | arrows Q / Q' | max\|g\| |
|---|---|---|---|---|---|---|
| 1 | (0,0,3,5,0,5) | (0,0,3,5,1,3) | x^4+55x^3+113x^2+55x+1 | 145 | 26 / 24 | 54 |
| 2 | (0,0,3,5,0,5) | (0,0,3,5,3,1) | x^4+55x^3+113x^2+55x+1 | 146 | 26 / 24 | 1419 |
| 3 | (0,0,4,5,0,5) | (0,0,4,5,1,3) | x^4+62x^3+274x^2+62x+1 | 199 | 28 / 26 | 732 |
| 4 | (0,0,4,5,0,5) | (0,0,4,5,3,1) | x^4+62x^3+274x^2+62x+1 | 200 | 28 / 26 | 786 |
| 5 | (0,1,4,5,5,0) | (0,1,4,4,1,3) | x^4+63x^3+97x^2+63x+1 | 203 | 30 / 26 | 6 |
| 6 | (0,3,4,5,1,1) | (1,0,3,5,0,2) | x^4+65x^3+157x^2+65x+1 | 211 | 28 / 22 | 665820 |
| 7 | (0,3,4,5,1,1) | (1,0,5,3,0,2) | x^4+65x^3+157x^2+65x+1 | 212 | 28 / 22 | 14 |
| 8 | (0,1,5,4,3,1) | (1,0,3,5,0,2) | x^4+65x^3+157x^2+65x+1 | 213 | 28 / 22 | 18 |
| 9 | (0,1,5,4,3,1) | (1,0,5,3,0,2) | x^4+65x^3+157x^2+65x+1 | 214 | 28 / 22 | 18504 |
| 10 | (0,2,5,5,4,0) | (1,2,4,4,0,1) | x^4+66x^3+155x^2+66x+1 | 216 | 32 / 24 | 13 |
| 11 | (0,2,5,5,4,0) | (1,0,4,4,2,1) | x^4+66x^3+155x^2+66x+1 | 217 | 32 / 24 | 88 |

Congruence classes involved (each listed class is a congruence class of companions among the census
reflection classes; the remaining congruent pairs inside them are opposite-type):
F1 = {(0,0,3,5,0,5), (0,0,3,5,1,3), (0,0,3,5,3,1)} (pairs 1–2; (0,0,3,5,1,3) ~ (0,0,3,5,3,1) opp, line 147);
F2 = {(0,0,4,5,0,5), (0,0,4,5,1,3), (0,0,4,5,3,1)} (pairs 3–4; line 201 opp);
F3 = {(0,1,4,5,5,0), (0,1,4,4,1,3)} (pair 5);
F4 = {(0,3,4,5,1,1), (0,1,5,4,3,1), (1,0,3,5,0,2), (1,0,5,3,0,2)} (pairs 6–9; lines 210, 215 opp);
F5 = {(0,2,5,5,4,0), (1,2,4,4,0,1), (1,0,4,4,2,1)} (pairs 10–11; line 218 opp).

**Why they are not mutation equivalent (elementary).** Sink/source reflections only negate a row and a
column, so they preserve the underlying weighted graph `|B|` up to relabelling (`Inv.reflEquiv_abs`); in
every genuine pair the arrow counts already differ (table), and `-Q'` has the same arrow count as `Q'`.
By Caldero–Keller (`CK.mutEquiv_iff_reflEquiv`), `Q ≁ Q'` and `Q ≁ Q'^op`. (The congruence does force the
Tits forms `U + Uᵀ = 2I - |B|` to be integrally congruent; the graphs nevertheless differ.)

## Lean results (`QuiverMutation.CongMA`)

* `genuine : List CPair` (the table, certificates copied from the census), `genuine_ok : ∀ p ∈ genuine,
  p.Ok` by `decide` (skew, upper labelled, `gᵀ U(Q) g = U(Q')` via explicit 4×4 products, arrow counts
  differ).
* `genuine_pairs`: `genuine.length = 11` and for every pair: skew, acyclic, `COQ.IntCongr (companion Q)
  (companion Q')`, `¬ MutEquiv Q Q'`, `¬ MutEquiv Q (-Q')`, and for **all** `o ∈ Λ(Q)`, `o' ∈ Λ(Q')`:
  `IntCongr (U(Q,o)) (U(Q',o'))` and `¬ InBraidOrbit (U(Q,o)) (U(Q',o'))`.
* `intCongr_of_inBraidOrbit`: `U(B',o') ∈ B_n^±·U(B,o)` ⇒ `IntCongr` (Gram matrix = `(colMat V)ᵀ U colMat V`,
  `det colMat V = ±1` from `det companion = 1`).
* **`congruence_strictly_coarser`** (headline): (1) the signed braid orbit of `Λ`-companions (indeed of any
  companions) refines integral congruence; (2) there are skew acyclic (hence mutation-acyclic) rank-4
  `Q`, `Q'` with `1 ∈ Λ(Q)`, `1 ∈ Λ(Q')` such that for all `o ∈ Λ(Q)`, `o' ∈ Λ(Q')` the companions are
  integrally congruent but not in one signed braid orbit. Witness `smallPair` = pair 5,
  `Q = (0,1,4,5,5,0)`, `Q' = (0,1,4,4,1,3)`, `g = [[-2,2,-5,1],[1,-1,2,-1],[2,-1,1,-3],[-1,2,-6,-2]]`.
  The orbit part rests on `CK.braidOrbit_iff_mutEquiv` (library, proved).

## Fomin–Neville's big pair (`FNPair/Big.lean`): one signed braid orbit? — OPEN

No proof either way. `CK.braidOrbit_iff_mutEquiv` does not apply (neither quiver is mutation-acyclic,
`FNPair.fn_not_mutationAcyclic_1/2`). Attempts (evidence only, not results):
* earlier project (journal E14): integer orbit flood of `U1` to entry cap 1e7 (8.3M nodes) meets no companion
  of `Q2`'s class; frame test mod m ∈ {2,3,4,5,7,8,9} finds no obstruction;
* CONGMA (`congma/scripts/hurwitz_modm.c`, `fn_modp_orbit.py`): the signed Hurwitz action is well defined on
  upper-unitriangular Gram matrices mod m; for every m ≤ 21 and m ∈ {23, 25, 27}, `U(Q2, rev)` mod m lies in the
  orbit of `U(Q1, rev)` mod m, so this invariant gives no obstruction. (Same test does separate census pair 5
  at m = 5, 7, so it is not vacuous.)
A proof of non-membership would need a finer (arithmetic, non-modular) invariant; a proof of membership would
need an explicit braid word.
