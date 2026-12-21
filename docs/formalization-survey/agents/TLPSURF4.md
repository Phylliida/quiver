# TLPSURF4 journal (affine type A)

## Goal
Formalize the TLP criterion for affine type A (annuli) in `lean/QuiverMutation/TLPSurf/` (new files `Ann*.lean`,
`AffineA.lean`; namespace `QuiverMutation.TLP.Annulus`): milestone M3 of `docs/formalization-survey/agents/TLPSURF.md`.
Types A and D are done and committed (`TypeA.lean` `tlp_typeA_iff`; `TypeD.lean` `tlp_typeD_iff`). Read the M3 design in
`TLPSURF.md` ("M2/M3 design and handoff") and the reusable pieces listed at the end of `TLPSURF2.md` ("TLPSURF3
session"): the family lemmas in `Deg.lean` (one-step degree tracking, family ⇒ `TLPOnline`), gauge certificates in
`DGauge.lean` (`GCert`), and the words-avoiding-two-labels technique (`test_by_word`, `test_by_word2`).

Mathematical source: `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of affine type A" (the cyclic list, the
test, changes of the list, preparing comparisons, necessary bounds between families, sufficiency); status
`P10-RESULTS.md` item 15 (hand-checked; numerical 1,136/1,136, lookahead reruns identical). Reference implementation:
`docs/prover-prompts-2026-12-19/checks/p10_affine_a.py`.

Headline: `tlp_affineA_iff`: for a triangulation of the annulus (choose the model: bridges and the two boundary
families, sectors with bases), TLP ⇔ ∃ heights p with the reference-degree relation on arrows and (1) spread ≤ 1,
(2) every peripheral height ≤ every bridge height, (3) on each boundary with ≥ 4 marked points all peripheral heights
equal. Also `tlpOnline_affineA` and `tlp_iff_tlpOnline_affineA` if the proof gives them. Add to `TLPSurf/Index.lean` and
`TLPSurf/CheckAxioms.lean` (back up the old versions to `lean/old/TLPSurf/` before editing).

## Rules
Read `docs/formalization-survey/COMMON.md` fully first; it applies except: at most **two** agents run at a time (you and
TLP4, which works in `lean/QuiverMutation/TLPRank4/`). Additional:
- Do not read conversation logs/transcripts or `*.output` files.
- Think in short steps. After writing any file, check it is non-empty (`wc -l`) before building.
- Toolchain: `export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH`; build with
  `timeout 2400 lake build QuiverMutation.TLPSurf.<File>` (background for long builds).
- Do not change committed headline statements in `TLPSurf/` (type A, type D). Never edit `lean/QuiverMutation/Spec/`,
  `lean/QuiverMutation/TLP/`, `lean/QuiverMutation/Surfaces/`; never run `scripts/spec_gate.sh`; do not touch the
  CollatzCycle WIP files or `lean/scratch-*`.
- Context budget: if you approach your limit, stop at a building state, write the exact next step in Current state,
  and send the final report; the coordinator launches a successor from this journal.
- If a statement is false as written, stop and report with evidence.

## Current state
2026-12-20: design fixed (below). BUILT: `AnnModel` (defs: AnnTri, AE, phi, annB, IsBr/IsOut/IsIn,
gP, Test; basic lemmas), `AnnArr` (arrE_to/from_ac/bd + arrE_update_ac for arbitrary edges,
phi_update_ac, phi_update_k), `AnnFlip` (aflip, AnnTri.aflip, **annB_aflip**: flip at k ≠ c =
mutation), `AnnCut` (re-cut at a bridge d=(u,v): `recut`, **AnnTri.recut**, **annB_recut**,
`recut_kind`, `recut_gP` (gP equal on arrows)), `AnnGauge` (Sits, AnnTri.nc, exists_arr, no_arr,
gC, gP_eq_gC, WCert(+inv), dstep_of_wcert, **wcert_ac**, **wcert_aflip** (cst ∈ {0,−1})).
`AnnState` (ASt states, exists_bridge, recutAt, base (cut ≠ k), **step**, **step_B** (= mutation),
step_kind, dstep_congr, **step_gauge**, seq, seq_B, **track_run**, tlpOnline_of_closed).
`AnnStrat` (Legal, test_update/copy/congr, neighbour + legal_of/deg_of tools), `AnnStrat2`
(Good; good_OOOO/IIII_ac/bd, good_OOOI_ac, good_OIII_bd, good_OOII_ac/bd), `AnnStrat3`
(good_OOOI_bd, good_OIII_ac: merges) — ALL 10 strategy cases proved.
`AnnSuff` (flip_good, dstep_bounds, fam_step, Fam, Fam.nxt/hmut/hstep), `AnnRef` (ZZ zigzag,
exists_zigzag, zz_topological, ASt.step_step, seq_reverse, **exists_refA**, **tlpOnline_of_test**:
SUFFICIENCY DONE). All build, no sorry.
NEXT (necessity, `AnnNec*.lean`), all in paper heights H with reference gP:
1. `exists_heights_of_tlp` (copy TypeDSuff.exists_heightsD_of_tlp with exists_refA).
2. `nec_word2` for a state x' with x'.B = x.B and gP x'.T = gP x.T on arrows (re-cut transfer):
   word avoiding e, f ⇒ H' with H' e = H e, H' f = H f, degrees of (x'.seq ks) in {0,1}, no cut-cut
   (copy DNec10.test_by_word2 using ASt.track_run, LinProper.not_cut_cut).
3. insertion words keeping the cut: ASt.seq_of_ne + exists_insert_list (K = kept labels), then
   faces from edges (ArrE with edges) give arrows via arr_of_sits.
4. N1 (z bridge, A per): cut at z (recut), outer A=(a,b): H z ≤ H A + 1 via D=(0,b), (0,a), (b,N−1)
   [A→D? no: D→A lex 0, D→z(s1) 0]; H A ≤ H z via D'=(a,p), (b,p), (a,p+1) [A→D', z(s2)→D' gP 1].
   inner A=(a,b): H A ≤ H z via D=(a,N−1) [A→D, z(s1)→D gP 1]; H z ≤ H A+1 via D=(p+1,b) [D→A,
   D→z(s2) gP 0]. N2 (bridges z1=cut, z2=(u,v)): w=(u,N−1) common head (z1→w, z2→w, gP 0).
   Spread & per ≤ bridge follow from N1+N2.
5. N4 (boundary ≥ 4): disjoint A=(a1,a2) left of B=(b1,b2): A'=(a1,b1), x=(b1,N−1): A→A', B→x→A'
   (degrees H x−H B, 1+H A'−H x) + no cut-cut ⇒ H A ≤ H B; other direction after re-cut at a bridge
   (t,N−1), a2≤t≤b1. Nested: paper's 4 cases (+ mirrored configurations instead of reflection).
## Plan
Model (annulus triangulations, flips, flip = mutation) → gauges → sufficiency → reference order → necessity →
`tlp_affineA_iff`.

**Design (TLPSURF4).** *Cut-polygon model*: labels `Fin (m+1)`, cut bridge `c`, chords `T`; polygon
`N = p+q+2`, vertices `0..p` outer (x0..x0+p), `p+1..p+q+1` inner (y0+q down to y0); `c` sits on the two
sides `s1 = (0, p+q+1)` (= `T c`) and `s2 = (p, p+1)`; `AnnTri p q c T`: `1 ≤ p, 1 ≤ q`, `T c = s1`,
`IsTri N (T ∘ c.succAbove)` (reuse all of type A for labels ≠ c). Matrix `annB` = chord sum
`phi E x y = ind ArrE x y - ind ArrE y x` with `c`'s two chords (explicit cases). Kinds: bridge
`x.1 ≤ p < x.2`, outer `x.2 ≤ p`, inner `p < x.1`. **Reference = paper's g** (label level):
`gP i j = 1` if `i` bridge, `j` peripheral; lex `[(T j).1 < (T i).1]` if both peripheral; else 0.
(Checked: matches A→u→v→A with 1 on v→A for both boundaries; gauge differs from the strip/lex
reference by `q = -[inner peripheral]`.) Weak gauge certificate (composite condition only on pairs
that become arrows) holds for all quad types: ac-flip constants OOOO/IIII/OOOI/OOII: 0, OIII: −1
(a<b<e<d, O = outer vertex ≤ p).
Flip at `k ≠ c` = type A flip (per-chord identity from generalized `arr_*` lemmas + no cancellation
of `c`'s two chords). Flip at `c`: re-cut at another bridge `d=(u,v)` (regions R=[u,v], L=rest;
ψ_R x = x-u (x≤p) / x+N-1-v; ψ_L x = x+p-u (x≤u) / x-v+p+1), then flip.
Sufficiency: own family lemma where the step may assume degrees in {0,1} and no cut-cut; strategy
per quad type. Necessity (paper H): N1 bridge z/peripheral A via cut at z (faces at s1/s2 + type A
insertions); N2 bridges via common neighbour w=(u,N-1) (both arrows into w); spread from N1+N2;
N4 same boundary (disjoint: 2-path B→x→A' + no cut-cut; nested: 4 cases + reflection).

**Sufficiency strategy (checked by hand, TLPSURF4)**, quad a<b<e<d, k = ae (ac) or bd (bd), v = new
height of k, s = v − H k − cst, legal(0) ⟺ all out-degrees of k are 0, legal(1) ⟺ all in-degrees 0;
invariant X = Test ∧ degrees ∈ {0,1} (composite arrows keep {0,1} since a legal s zeroes one side):
- OOOO/IIII (both configs): v = H(ad) (ad is a label; p ≥ 4 const, p = 3 then ab, be, ed are sides).
- OOOI-ac (split, ae O→bd B): v = H(ad). OIII-bd (split, bd I→ae B): v = H(ab).
- OOII-ac (swap): v = max(H be, H ad); OOII-bd: v = min(H be, H ad) (be, ad always labels).
- OOOI-bd (merge → outer): if 4 ≤ p ∧ ∃ outer i ≠ k: v = H i (common value); else
  v = H k − 1 if (legal(0) ∧ H k is max) else H k. OIII-ac (merge → inner): same with q, inner.
Test(H') only needs: |v − H j| ≤ 1, per ≤ bridge for k's new kind, T3 for k's new kind.

## Log
- 2026-12-20: AnnStrat (211), AnnStrat2 (~420), AnnStrat3 (~300), AnnSuff (~250), AnnRef (~300):
  sufficiency (tlpOnline_of_test) and the reference order (exists_refA) done.
- 2026-12-20: AnnModel (209), AnnArr (286), AnnFlip (213), AnnCut (~720), AnnGauge (~390),
  AnnState (221) build; no sorry.
