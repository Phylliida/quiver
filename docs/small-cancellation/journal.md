# Small-cancellation blueprint journal

## 2026-11-30 start
- Task: BLUEPRINT-SC.md (no Lean). Step 1: read README stub + prover logs (collatz quiver.txt 765-806, 1013-1200).
- read collatz quiver.txt 700-830 and 1013-1250
- study Tang pipeline: isTrivial_iff_reflP, WordsNP T1 list, Membership
- Read Tang pipeline: MembershipNP (isTrivial_iff_mem_NP: (⟹) substituted relators central in F/N via θ(qR)qR;
  (⟸) permutation rep χ on Bool×G with generators ↦ involutions), MembershipN generic layer (TsetL/NsubL/MsubL,
  HasGens, theta inverts generators of F(Gen k)).
- Audit idea: in J-route, N ⊆ ker(F₂ → J/⟨⟨R'⟩⟩_J) automatically (θ = conj by t0); need K = G*⟨x⟩ ↪ J/⟨⟨R'⟩⟩.
  Window certificate: pieces ≤ 18 (≥19 ⇒ 17 interior full syllables ⇒ same relator & position ⇒ same first syllable).
- Next: grep improved-gadget logs for 3r+3 / congruence extension / rank-two.
- web search: LS V.9 statements; formalizations of small cancellation / van Kampen diagrams
- grep Mathlib for CoprodI/PushoutI/planar/Euler characteristic/combinatorial map
- check KLR presentation size; then python window-certificate experiment
- write docs/small-cancellation/window_experiment.py (random + greedy window certificates)
- run window_experiment.py
- read refl_iff_mutEquivSC2m hypotheses, FrameHyp, vTP_mod4/LTP_mod4
- extend experiment: wildcard (★) windows containing the K-syllable
- entry-size estimate for J-route Collatz normals (python, scratchpad)
- Experiment results: random 6 words n=108 L=17 pass 5% (prover plausible); greedy finds certificates down to
  n=66 (L=10) for W=6, n=54 (L=8) for W=4, incl. wildcard K-windows. Entry sizes (U=[1 4;0 1], V=[1 0;4 1]):
  n=108: normals 507 digits, max |bil| 720, target n=3 unary ~1727; n=66: 350/483/~1171. Span holds.
- Audit conclusions: argument correct; needed: K=G*<x> ↪ J/<<R'>>_J (LS Cor V.9.4 over C2*C2*C2*K);
  flags: piece bound 18 not 17 (harmless), K-symbol windows (wildcard), span via relator normal, Even m (r odd),
  rank-2 generic layer, Tietze iso, nontrivial K-generators. Option B (Gen 0, x genuine): 4(r+1), reuses layer.
- Writing BLUEPRINT-SC.md now.
- polish blueprint (citation precision, nontriviality wording, letters); update README stub

## 2026-11-30 — blueprint done
- docs/small-cancellation/BLUEPRINT-SC.md (443 lines): §0 go/no-go, §1 audit (Theorem J, flags, variant B, why no
  Britton route), §2 SC theorem + proof outline + diagram-model comparison (recommend combinatorial maps with Euler
  invariant, singular disc diagrams, minimal-area reduction), §3 Mathlib inventory, §4 Lemma W + checker + lengths +
  entry sizes, §5 milestones (11–21k lines; gate = free-group Greendlinger), §6 experiment, §7 references.
- docs/small-cancellation/window_experiment.py (python3 -I, ~2 s). README stub: pointer appended.

## 2026-11-30 — implementation started (coordinator GO; gate tolerance 3×)
- Lakefile: lean_lib globs `.andSubmodules QuiverMutation` ⇒ `QuiverMutation/SmallCancel/*` is picked up; no stanza needed.
- Plan M0 `SmallCancel/Words.lean`: Syl G := Σ i, G i; Reduced; invW; SemiRed b c r; IsPiece; C6 (C'(1/6));
  symmClosure (rotations of r^{±1} + split words (y⁻¹x)·rest·y); prodW; normal-closure equality.
- Plan M1 `SmallCancel/Window.lean` (Lemma W for factors C₂,C₂,C₂,K over Option (Fin 3)) and
  `SmallCancel/Certificate.lean` (explicit h-words, windows Nodup by `decide +kernel` on Nat encodings).
- Step: generate certificate words (Collatz W=6 n=66 L=10; KLR W=4 n=54 L=8) with the greedy script.
- Certificate words generated (greedy seeds 1 / 2): Collatz W=6 n=66 L=10 (6·11=66<67), KLR W=4 n=54 L=8
  (6·9=54<55); both pass pure + wildcard window checks in Python. Choice recorded: shorter words.
- Writing SmallCancel/Words.lean (M0).
- build SmallCancel.Words
- fix Words round 1
- M0 Words.lean builds. Writing SmallCancel/Window.lean (Lemma W)
- build SmallCancel.Window
- fix eq_of_head
- Window.lean (Lemma W) builds (200 lines). Writing SmallCancel/Certificate.lean
- build SmallCancel.Certificate (decide +kernel timing)
- maxRecDepth for decide +kernel; rebuild
- try maxRecDepth 1e6 for Collatz windows
- recursion depth problem for 804-window Nodup; restructure Lemma W with injectivity hypothesis + pairwise (k1,k2) window lists
- debug recursion depth: scratch-SC2/T1.lean single-pair tests
- single-pair decide OK (~8s each); ∀-over-Fin6² fails (depth). Use k1 ≤ k2 + fin_cases (21/10 decides)
- decide +kernel for length/reduced; maxHeartbeats 0 for window theorems
- Certificate builds (~3 min). Axiom check

## 2026-11-30 — M0 + M1 DONE (report to coordinator)
Files (new, `lean/QuiverMutation/SmallCancel/`), all build with targeted `lake build`, standard axioms only
(`scratch-SC2/Axioms1.lean`), no sorry/axiom/native_decide:
- `Words.lean` (145 lines, M0): `Syl G := Σ i, G i`, `Reduced`, `CycReduced`, `invW`, `SemiRed b c r`, `IsPiece`,
  `C6` (C′(1/6), syllable length), `SymmOf`, `symmClosure` (rotations of r^{±1} + split words), `prodW` into
  `Monoid.CoprodI G`, `normalClosure_prodW_symmClosure`, `SemiRed.getElem?_eq`, `SemiRed.length_le`.
- `Window.lean` (243 lines, M1): factors `Fac K` over `Option (Fin 3)` (C₂ ×3, K), `tS`, `kS`, `relW`, `strW`, `win`,
  `winList`/`winList2`; **Lemma W**: `C6_of_windowInj` (core), `C6_of_windows`, `C6_of_windows2` (pairwise form).
  Proof gives pieces ≤ L+1 exactly as in BLUEPRINT §4.1; no hypothesis on the g's needed for C6.
- `Certificate.lean` (128 lines, M1): `hCollatz` (6 words, n=66, L=10), `hKLR` (4 words, n=54, L=8),
  `*_length`, `*_reduced` (decide +kernel), `*_windows` (21 / 10 pair checks by decide +kernel on base-5 encodings,
  `encW_injective`; ~3 min build), **`collatz_C6`, `klr_C6`** (any K, any g).
- Lessons: plain `decide` hits maxRecDepth on 66-letter literal lists (use `decide +kernel`); a single kernel decide
  over all 804 windows / over ∀ k₁ k₂ hits maxRecDepth; per-pair goals via fin_cases work (needs maxHeartbeats 0).
- Line count M0+M1: 516 (blueprint estimate 1,500–2,800).
- Deferred from M0 to later: Tietze iso `J/⟨⟨r_j(h)⟩⟩ ≅ (J*K)/⟨⟨h_g g⁻¹⟩⟩` (M5), reducedness of symmClosure elements
  (needed by the diagram layer), connection of `Syl (Fac K)` words to `Monoid.CoprodI (Fac K)` (prodW exists).

### Handoff / next: the gate (M2–M4 for free groups)
- Design to start M2: `structure CMap` (darts Fintype, `ι` involutive fixed-point-free, `σ` perm, outer face),
  vertices = σ-orbits, faces = (σ ∘ ι)-orbits, Euler `V − E + F = 2` as invariant; singular disc diagrams;
  operations with Euler lemmas. See BLUEPRINT §2.3–2.4, §5.

## 2026-11-30 — gate started
- KEY SIMPLIFICATION (to record in DESIGN-DIAGRAMS.md): SC-Embed needs only the WEAK statement "no reduced
  C′(1/6) diagram over the free product has boundary length ≤ 1 and ≥ 1 face"; this follows from a GLOBAL Euler
  count (V − A + F_in + 1 = 2, 2A ≥ 3V − 1, 2A ≥ 7F_in + b, b = 1 ⇒ A ≤ −17), no Greendlinger boundary-region
  analysis. M4 shrinks to a few hundred lines; the weight moves entirely to maps + van Kampen + reduction.
- Check Mathlib for swap/cycle-count lemmas (key for Euler bookkeeping of map operations).
- DESIGN-DIAGRAMS.md written (weak statement via global Euler count; explicit-data model; revised gate estimate 2.9–5.3k). Writing SmallCancel/Euler.lean (counting lemma)
- fix Euler hsplit

## 2026-11-30 — gate part 1 done; HANDOFF (context nearly exhausted)
- `SmallCancel/Euler.lean` (~120 lines): `deg`, `corners`, `sum_deg`, `sum_corners`, **`euler_count_false`**
  (Euler V+F=E+2, all degrees ≥ 2, inner faces ≥ 7 corners ⇒ False). Standard axioms (scratch-SC2/Axioms2.lean).
- `docs/small-cancellation/DESIGN-DIAGRAMS.md`: weak statement suffices (global Euler count, no Greendlinger boundary
  analysis); explicit-data diagram model (edges, darts E×Bool, head, faces with cyclic boundary lists, labels,
  Euler maintained as invariant); construction steps with (ΔV,ΔE,ΔF); van Kampen via lollipops + folding;
  reduction via minimal face count (delete shared edge + fold the merged face shut); revised gate estimate
  2.9–5.3k lines (old 6–8k).
- NEXT (for the implementing agent): `SmallCancel/Diagram.lean` — the explicit structure with invariants
  (each dart in exactly one face boundary, walks, labels λ(αd) = λ(d)⁻¹, face readings ∈ R up to rotation,
  outer reading = boundary word, connected, V+F=E+2); then the construction steps of the table in §3 with
  Δ-lemmas; then van Kampen (normal-closure induction in `Monoid.CoprodI`); then minimality ⇒ pieces + the
  segment argument giving `corners ≥ 7`; then apply `euler_count_false`.
- Gate line count so far: Euler.lean ~120 (of revised 2.9–5.3k).


## 2026-11-30 — new agent (diagram layer takeover)
- Starting: reading BLUEPRINT-SC, DESIGN-DIAGRAMS, journal handoff, SmallCancel/*.lean.
- Design decision (details to DESIGN-DIAGRAMS §6): rotation-system maps on fixed darts E×Bool with ghost edges; invariant 2V+2F ≥ |D|+4·comp maintained per swap; ops = swaps.
- DESIGN-DIAGRAMS §6 written. Next: SmallCancel/Diagram/Perm.lean (IsCyc, swap merge/split, class counts).
- writing Diagram/Perm.lean
- build Diagram.Perm (round 1)
- fix Perm round 1
- Perm.lean builds (~470 lines). Next: Diagram/Map.lean (rev, Euler invariant, swap steps, ghosts, count_false in Q).
- writing count_false in Map.lean
- Map.lean builds (count_false, euler_rev, swap types, ghosts). Next: Diagram/Ops.lean (attach, connect, deleteEdge_spec, fold_spec with substitution s = sub d2 d1).
- build Diagram.Ops (round 1)
- deleteEdge_spec builds. Writing fold_spec.
- Ops.lean builds (attach_spec, deleteEdge_spec, digon_spec, fold_spec). Plan next: Labeled.lean (IsDiag with exempt dart, diagram-level attach/connect/fold), VanKampen, Reduce (minimal live darts => reduced), Segments (runs => pieces => corners>=7, covering count), FreeGroup gate theorem. Measure for minimality = number of live (non-ghost) darts. Leaves contradict cyclic reducedness directly.
- writing Labeled.lean: fold_classify, fold_core, fold_inner, fold_outer
- fold_core builds; writing fold_inner / fold_outer
- Labeled.lean builds (fold_inner, fold_outer). Writing Reduce.lean: deleteEdge_inv, fold_shut (induction), cancel_reduce.
- build Reduce (deleteEdge_inv)
- deleteEdge_inv builds; writing fold_shut + cancel_reduce
- Reduce.lean builds (deleteEdge_inv, fold_shut, cancel_reduce). Next: Segments.lean (run lemma via iterates, run_bound: piece/outer/cancel/self-inverse, window covering => corners >= 7).
- build Segments part 1 (rotate_pow, vtx_two, run_rev)
- Segments part 1 builds; writing run_bound (SCHyp, Final structures)
- run_bound builds; writing corners_seven (window covering)
- Segments.lean builds (run_bound, corners_seven). Writing Weak.lean: no_monogon by induction on live darts (cancel_reduce or Final -> count_false).
- Weak.lean builds: no_monogon (generic weak Greendlinger). Total Diagram/ 2165 lines. Next: VanKampen.lean (attach_diag, connect_diag, path, loop, lollipop, bouquet, normal closure).
- build VanKampen part A (attach_diag)
- attach_diag builds; writing connect_diag, insert_path
- connect_diag, insert_path build; writing attach_tip, insert_loop, lollipop, bouquet
- insert_loop builds; writing lollipop, bouquet, initDiag, normal closure list, vanKampen
- VanKampen.lean builds (vanKampen generic). Next: Diagram/FreeGroup.lean (fold_boundary + gate theorem).
- build Diagram.FreeGroup (gate theorem)
- GATE THEOREM builds: letter_not_mem_normalClosure. Checking axioms.

## 2026-11-30 — GATE REACHED (free groups): report
**Result.** `SmallCancel/Diagram/FreeGroup.lean`: **`letter_not_mem_normalClosure`** — for letters `α × Bool` and a set
`R` of words with `SCHyp finv R` (symmetrized: closed under rotation and formal inverse; every word reduced in all
rotations and of length ≥ 7; letter-C′(1/6): a common prefix `s` of two distinct elements has `6|s| < |r|`; and no
element is a rotation of its own inverse), `FreeGroup.mk [k] ∉ normalClosure (mk '' R)`. Axioms: propext,
Classical.choice, Quot.sound (`scratch-SC2/Axioms3.lean`). No sorry/axiom/native_decide.
**Files** (`lean/QuiverMutation/SmallCancel/Diagram/`, all build with targeted `lake build`):
Perm 480 (cycle lists, swaps, class counting), Map 452 (rev, Euler invariant `|D|+4comp ≤ 2V+2F`, allowed swaps,
ghosts, `count_false`, `euler_rev`), Ops 316 (`attach_spec`, `deleteEdge_spec`, `digon_spec`, `fold_spec`),
Labeled 235 (`Diag`, `Inv`, `fold_classify`, `fold_core`, `fold_inner`, `fold_outer`), Reduce 260 (`deleteEdge_inv`,
`fold_shut`, `cancel_reduce`), Segments 354 (`run_rev`, `run_bound`, `corners_seven`), Weak 68 (`no_leaf`,
**`no_monogon`** = generic weak Greendlinger), VanKampen 566 (**`vanKampen`** generic over any group with an
evaluation `A → G`), FreeGroup 181 (`fold_boundary`, gate theorem). **Total 2,912 lines** (+ Euler.lean 105 from
before, now superseded by `count_false`). Estimate 2.9–5.3k (old 6–8k): at the low end; far inside the 3× tolerance.
**Design actually used** (DESIGN-DIAGRAMS §6): rotation systems on a fixed dart type `E × Bool` with ghost edges;
invariant `V − E + F ≥ 2·comp` maintained swap by swap; no component is ever discarded; minimality = induction on the
number of live darts.
**Remaining risks.** (R2) Free products: corner merging. Plan in DESIGN-DIAGRAMS §7: syllable labels, faces judged by
consolidation of the edge reading (`Good l := ∀ k, cons (l.rotate k) ∈ symmClosure`), a subdivision operation for
merging on the outer boundary, leaves removed by spur folds (not excluded by reducedness any more), and a genuine
segmentation of each face (windows no longer work since runs can have many edges). Estimate +1.2–1.8k lines.
(R3) `SCHyp.self` must be derived for the explicit certificates from the window check (reversed strings never equal a
rotation: `hinj` with ε₁ ≠ ε₂). (R4) M6 Tang side ~1.5–2.5k lines (rank-2 generic layer copy) — Variant B is cheaper.
**Recommendation: GO** for free products (the hard, risky part — maps, invariant, surgery, van Kampen — is done and
generic in the labels; free products change only labels/consolidation and the segment lemma).
- DESIGN-DIAGRAMS §7 (free-product plan) written. Continuing with free products: Diagram/Cons.lean (consolidation).

### Handoff after the gate (for the free-product milestone)
State: gate done and verified (above). Nothing uncommitted outside `lean/QuiverMutation/SmallCancel/Diagram/*.lean`,
`lean/scratch-SC2/Axioms3.lean`, and the docs. `Euler.lean`'s `euler_count_false` is superseded (not used).
Generic API to reuse (all generic in labels `A`, `inv`, `Good`):
* `Inv inv Good D m` (Labeled), `fold_inner`/`fold_outer`/`fold_core` (folds with renaming `sub d₂ d₁`),
  `deleteEdge_inv`, `fold_shut`, `cancel_reduce` (Reduce), `vanKampen` (any group `G`, evaluation `ev : A → G` with
  `ev (inv a) = (ev a)⁻¹` and surjective word evaluation; for `CoprodI` take `A = Syl G`, `ev s = of s.2`),
  `count_false` (Map), `run_rev` (Segments: along heads of degree 2 the reversed darts are consecutive).
* Only `Segments.run_bound`/`corners_seven`, `Weak.no_leaf`, `FreeGroup.fold_boundary` are letter-specific.
Free products — what changes (DESIGN-DIAGRAMS §7), with findings from the analysis done at the gate:
1. Merging needs **subdivision**. Swap sequence (derived, types checked on the generic case): for an edge `a` and a
   ghost `h`: `attach h` at the corner before `φ a` (type E), then `swap (rev h) (φ a)` (φ-split, type A; `h` becomes a
   loop at `head a` with monogon `{rev h}`), then `swap (rev h) (rev a)` (φ-merge with the face of `rev a`, σ-split
   of the vertex `head a`, type B). Result: `a, h` consecutive in the face of `a`; `rev h, rev a` consecutive in the
   face of `rev a`. Special cases (`φ a = rev a`, face of `rev a` = face of `a`) need checking.
2. `Good` for syllable labels: candidate `Good l := ∀ k, nf (prodW (l.rotate k)) ∈ symmClosure rs` with
   `nf = CoprodI.Word.equiv` (Mathlib normal form; `equiv (prod w) = w`). Subdividing a syllable keeps `Good`
   (rotations inside the run give split words — this is why `symmClosure` has them).
3. Leaves are no longer impossible (`z₁ x x⁻¹ z₂` inside one `K`-run is Good): in `no_monogon` remove them by a spur
   fold (fewer live darts).
4. Cancelling pairs are now "the merged face has trivial cyclic normal form"; shutting it needs folds **and**
   merges (subdivide + fold: live darts unchanged, face length −1), so induct on (live darts, face length).
5. Segments: runs can contain many edges; either (a) minimal diagrams have no degree-2 vertex whose two darts are in
   one factor (un-subdivide = contract + relabel, fewer live darts), after which the window argument of
   `corners_seven` survives with `n_cons` in the run bound and the edge count in the covering; or (b) an explicit
   segmentation with `|r| ≤ Σ |nf sᵢ|` (careful: split rotations have length `N+1`; the inequality still closes
   because the segment starting at the base point uses the unsplit length).
6. `SCHyp.self` for the Lemma W relators: from window injectivity with `ε₁ ≠ ε₂`.
Estimate for free products: 1.5–2.5k lines (more than the 1.2–1.8k guessed earlier; the subdivision special cases
and items 4–5 are the bulk). Then M5 (~300–500), M6 (~1.5–2.5k, or Variant B ~1k).

## 2026-11-30 — free products started
- Design analysis: subdivision-merges have a termination problem when the merged dart is a bridge of the face; chosen instead: pinch (connect_diag split, product-1 K-runs cut off as K-faces), K-faces absorbed into relator faces (subdivided K-runs), block-level window corner count specialised to the Lemma W certificate. Details -> DESIGN §8.
- DESIGN §8 written. Writing SmallCancel/FreeProd/Labels.lean (Lbl, word, RelGood, KFace, innermost-pair lemma).
- build FreeProd.Labels
- Labels.lean builds (incl. pattern_of_mem_K). Corner count plan revised: minimal diagrams have no degree-2 vertex between consecutive K-darts (unsubdivide by removeEdge+relabel), so dart-level windows work (W = L). Writing FreeProd/Blocks.lean (word symbols vs strW windows, block-aligned values).
- build FreeProd.Blocks
- Blocks.lean builds (sym_window, val_rotate_block, rinv_rotate). Writing FreeProd/Corners.lean: FinalFP, run_bound_FP (window match -> same face contradiction or cancel data), corners >= 7.
- build Corners part 1
- writing window_match
- window_match builds. Writing cancel_of_match + no_long_run.
- helpers build; writing no_long_run (with cancel computation)
- no_long_run builds (window match + cancel computation). Writing corners_seven_FP.
- corners_seven_FP builds (FreeProd/Corners.lean): FinalFP (no K-faces, outer all-K, no leaf, no degree-2 vertex
  between consecutive K-darts (kdeg), no cancel along t-edges (red)) ⇒ every relator face has ≥ 7 corners.
  FreeProd so far: Labels 297, Blocks 248, Corners ~480 lines, no sorry.
### FP handoff checkpoint (remaining for the free-product milestone)
Main induction (on live darts) still to write, with reduction cases, in this order:
 C1 outer face has a t-letter: `pattern_of_mem_K` on the outer reading → pinch `Y` (split swap, `connect_diag`) +
    fold `t t` (`fold_outer`).
 C2 a K-face `Z`: across one of its edges is (a) a relator face → `deleteEdge_inv` + segment replacement (RelGood),
    (b) another K-face → merge, (c) the outer face → needs a `deleteEdge` variant into the outer face,
    (d) only `Z` itself → destroy by repeated `removeEdge` (new op).
 C3 leaf: spur fold (outer: `fold_outer`; relator: removeEdge/fold + segment replacement with `Q' = []`).
 C4 degree-2 vertex between consecutive K-darts `d₁ d₂` of a relator face: `removeEdge d₂` + relabel
    `d₁ := y₁y₂` (segment replacement in both faces at that vertex).
 C5 cancel along a t-edge: `deleteEdge_inv`, then shut the merged face (value 1) by pinch + fold until all-K
    (then it is a K-face).
 C6 otherwise `FinalFP` ⇒ `count_false` with `corners_seven_FP`.
New generic pieces needed: `removeEdge` (3 swaps: `swap a (φ a)`, `swap (rev a) (φ₁ (rev a))` — both φ-splits —
then `swap a (rev a)`, φ-merge of two fixed points with `σ₂ a = rev a`, type B), and the segment-replacement lemma
`RelGood (Q ++ S) → Q, Q' all-K → kval Q' = kval Q → RelGood (Q' ++ S)` (proof via the K-run-first rotation of
`word`; the rotation amount must be ≤ |κ| since `Q` starts with a K-letter and the t-block is nonempty).
- build FreeProd.Replace
- relGood_replace builds (FreeProd/Replace.lean). Writing Diagram/Remove.lean (removeEdge_spec, generic).
- removeEdge_spec builds (Diagram/Remove.lean). Writing FreeProd/Moves.lean part A (Valid, outer t t fold with pinch).
- writing split_face (generic split of an exempt face, with ghost preservation)
- Moves part A builds: outer_fold, split_face, move_outer_t (C1). FreeProd total ~1700 lines incl. Remove.
- writing Moves part B: rebase of all-K outer face, no t t in relator faces, C3 (leaves)
- rebase, relGood_no_tt build; writing move_leaf (C3)
- Moves.lean builds: outer_fold, split_face, move_outer_t (C1), rebase, relGood_no_tt (needs h reduced),
  inv_of_remove, live_remove, move_leaf (C3). Remaining: C4 move_kk (removeEdge d₂ + relabel d₁ := y₁y₂; cases
  g ≠ f / g = f (two replacements) / g = outer (rebase)), C2 K-face elimination, C5 cancel (deleteEdge_inv + shut
  via split_face/fold_inner), main induction + count_false.
- writing move_kk (C4)
- move_kk setup builds; writing cases
- move_kk case B builds; writing case A
- move_kk (C4) builds completely. Next: C2 (K-faces), C5 (cancel), main.
- Refactor: KFace := nonempty with value 1 (any letters) ("trivial face"), so a cancelling pair just leaves a trivial face; C2 eliminates trivial faces one step at a time (pinch+fold if a t-letter, else absorb/merge/destroy).
- refactor builds. Writing C2i inner_tt (t t inside a trivial face: pinch+fold_inner+unexempt)
- move_inner_t (C2i) builds. Next: C2ii absorb (relator / trivial / outer), destroy closed, then C5 + main.
- writing absorb moves (inner via deleteEdge_inv+unexempt, outer via new deleteEdge_outer)
- absorb moves build. Writing destroy (closed trivial face) + main induction no_valid.
- destroy_closed builds. Writing FreeProd/Main.lean (no_valid main induction + SC-Embed statement).
- Main.lean no_valid builds (weak Greendlinger over C2*C2*C2*K). Next: embed_K via vanKampen, then M5.
- writing embed_K, embed_K_relW

## 2026-11-30 — FREE-PRODUCT MILESTONE REACHED: report
**Result.** `SmallCancel/FreeProd/Main.lean`: **`embed_K_relW`** — for any group `K`, words `h : Fin W → List (Fin 3)`
satisfying the window certificate in the form `WinHyp h n L` (lengths `n > 0`, `L ≥ 2`, window injectivity as in
`C6_of_windowInj`, `6(L+1) < n+1`), `h j` reduced (`IsChain (· ≠ ·)`) and `g j ≠ 1`:
`ofK k ∈ normalClosure (range fun j => prodW (relW (h j) (g j))) → k = 1` in `CoprodI (Fac K)` (= C₂*C₂*C₂*K).
Also `embed_K` (relator readings), `no_valid` (weak Greendlinger). Axioms: propext, Classical.choice, Quot.sound
(`scratch-SC2/Axioms4.lean`). No sorry/axiom/native_decide.
**Files (new, uncommitted):** FreeProd/{Labels 297, Blocks 248, Corners 463, Replace 137, Moves 1088, Main 183},
Diagram/Remove 148 (removeEdge, generic). **Total 2,564 lines** (estimate was 1.5–2.5k).
**Design as built** (DESIGN §8): labels `t i | k y`; faces are relator readings (`K`-run subdivided) or trivial faces
(value 1); no subdivision operation — `t`-letters are cancelled by pinching the innermost trivial `K`-run
(`pattern_of_mem_K`, CoprodI normal forms) and folding; corner count at dart level using window injectivity directly
(`window_match`, `no_long_run`, `corners_seven_FP`), which needs minimal diagrams without degree-2 vertices inside
`K`-runs (`move_kk`: removeEdge + relabel). Reductions (each lowers the live-dart count): `move_outer_t`,
`move_inner_t`, `move_absorb_outer`, `move_merge_inner`, `destroy_closed`, `move_leaf`, `move_kk`.
**Note:** the hypothesis "no relator is a rotation of its own inverse" is not needed in this route: the same-face case
gives `ε = !ε` directly from window injectivity.

### Handoff for SC-M5 / SC-M6
* WinHyp for the certificates: `hCollatz_windows` gives pairwise `Nodup` of `winList2`; the injectivity statement is
  derived inside the proof of `C6_of_windows2` (Window.lean) — re-derive it as a lemma (copy ~10 lines) to build
  `WinHyp hCollatz 66 10` and `WinHyp hKLR 54 8`; `hCollatz_reduced`, `hKLR_reduced` give `hred`.
* M5 = Theorem J's hypothesis: the map `K → (C₂*C₂*C₂*K)/⟨⟨relW⟩⟩` is injective (from `embed_K_relW`), plus the Tietze
  identification with `J/⟨⟨r_j(h)⟩⟩` (BLUEPRINT §1.2). `g j ≠ 1` in `K = G * ⟨x⟩` must be proved for the Collatz/KLR
  generators (Collatz: HNN model `Collatz/Group.lean`; `x`: free factor).
* M6 per BLUEPRINT §5.1/§5.4 (rank-2 layer copy or Variant B).
- appending DESIGN §8 addendum (trivial faces, move list); grep for axiom/native_decide

## 2026-11-30 — coordinator: FP verified+committed. Next: WinHyp from certificates, SC-M5 (message when builds), SC-M6 Variant A.
- reading Window.lean C6_of_windows2 + Certificate statements
- writing FreeProd/Cert.lean (winHyp_of_windows2, collatz/klr WinHyp, embed theorems)
- Cert.lean builds (winHyp_collatz, winHyp_klr, embed_collatz, embed_klr). Reading BLUEPRINT §1.2/§5 for M5
- M5 design: Embed.lean generic: J=CoprodI C2^3, subst h, QJ=J/<<subst rels>>, kToQ : PresentedGroup rels ->* QJ injective (via Psi: QJ -> P and embed_K_relW), plus Tietze MulEquiv QJ = P. hg1 via concrete homs (perm reps) in M6 files.
- writing Embed.lean
- Embed.lean builds (kToQ_injective, subst_mem_iff). Adding Tietze MulEquiv.
- Tietze MulEquiv builds. Next: hg1 nontriviality via perm reps; evaluating klrRels to find reps (scratch)
- klrRels eval running in bg; meanwhile Python search for Collatz perm rep detecting a
- Collatz a-rep: p=5, a=x+1, t=s=2x, b=c=1. Writing SmallCancel/Instances.lean (liftRels, gen_ne_one_of_hom, collatz nontriviality, M5 instances)
- Instances.lean Collatz part builds (collatz_kToQ_injective). Checking KLR eval
- KLR: host gens D=0,S=1,Z=2. Z detected by exponent sum (C2). D: rep with S->1 (relators independent of F,E,P). S: depends on F_i,E_i data; investigating encodedF/encodedE
- KLR S-nontriviality is data dependent (rule 00101->100 kills abelian reps). Decision: for KLR use twisted generators y_j = g_j x (assign h to y_j and x, so g_j -> h_j h_x^-1); y_j, x != 1 via const-swap rep, generic, no data. Recorded in DESIGN. Killing klrRels eval.
- DESIGN §9 written. Writing twist part (generic) in Instances.lean
- writing SmallCancel/Twist.lean
- Twist.lean builds (twist_mem_iff, generic). Dedup Instances.lean, add KLR instance file

## 2026-11-30 — SC-M5 BUILDS
* `FreeProd/Cert.lean` (48): `winInj_of_windows2`, `winHyp_collatz : WinHyp hCollatz 66 10`, `winHyp_klr : WinHyp hKLR 54 8`,
  `embed_collatz`, `embed_klr`.
* `Embed.lean` (209): `kToQ_injective` (Theorem J's hypothesis, generic), `tietze : QJ ≃* P`, `subst_mem_iff`.
* `Twist.lean` (146): `liftRels`, `x_ne_one`, `twistRels`, `twist_gen_ne_one`, `tau` (automorphism), `twist_mem_iff`
  (for ψ = subst h ∘ tau: ψ w ∈ ⟨⟨ψ '' R⟩⟩ ↔ w ∈ ⟨⟨R⟩⟩, any G).
* `Instances.lean` (58): Collatz generators nontrivial (decide on perm reps), `collatz_kToQ_injective`,
  `collatz_subst_mem_iff`, `collatz_twist_mem_iff`. `InstanceKLR.lean` (23): `klr_twist_mem_iff`.
* Axioms: standard three (`scratch-SC2/Axioms5.lean`). Total M5 ≈ 484 lines.
* Next: message coordinator, then M6 (Tang side, Variant A).
- M5 reported to coordinator via SendMessage. Starting M6: reading BLUEPRINT §5 + Tang generic layer
- M6 plan: Tang/MembershipJ.lean (alphabet-generic copy of MembershipN, RepJ w/o span), SmallCancel/TheoremJ.lean (F2=FreeGroup(Fin 2), iota: alpha->t1t0, beta->t2t0, pairW, Theorem J generic in psi with Emb), span via z0=(1,0,1,-1): need W11-W01-W00 != 0 for one relator normal (Python check first)
- writing Tang/MembershipJ.lean (alphabet-generic copy of MembershipN + RepJ)
- MembershipJ builds first try. Writing SmallCancel/TheoremJ.lean (iota, pairW, substJ, TLJ, commJW, comm_last free-product lemma, theoremJ)
- TheoremJ: fixing forward direction, writing backward direction
- TheoremJ.lean builds sorry-free (theoremJ generic). Next: Tang/InstanceJ.lean: RepJ for F2 (gmatH 0, gmatH 1), generic instance theorem isTrivial_iff_mutEquivJ given span hyp; span check via I4 fold.
- writing SmallCancel/QuiverJ.lean (repF2, I4 fold, span_TLJ, twisted hF, isTrivial_iff_mutEquivJ)
- span_TLJ builds. Adding hFtw, iota_hFtw, main isTrivial_iff_mutEquivJ
- QuiverJ.lean builds (isTrivial_iff_mutEquivJ generic). Next: CollatzJ.lean: span check by decide +kernel on w4 (test speed), final collatz_quiverJ_iff with N=100
- writing CollatzJ.lean
- CollatzJ builds: collatz_quiverJ_iff N=100, std axioms. Testing klrRels.head? kernel reduction (scratch)
- klrRels.head? reduces by decide +kernel in ~5s. Writing SmallCancel/ComputJ.lean (primrec tgtJ, undecidable_quiverJ), then KLRJ.lean
- ComputJ builds (primrec_tgtJ, undecidable_quiverJ). Writing KLRJ.lean
- KLRJ.lean written; building

## 2026-12-01 — SC-M6 DONE (Variant A): Collatz 100, KLR 124
* `Tang/MembershipJ.lean` (379), `SmallCancel/{TheoremJ 297, QuiverJ 171, ComputJ 118, CollatzJ 45, KLRJ 72}` —
  1,082 lines (estimate 1.5–2.5k).
* `collatz_quiverJ_iff (n) : (∃ k, collatz^[k] n = 1) ↔ MutEquiv collatzSourceJ (collatzTargetJ n)` (`Mat 100`).
* `klr_quiverJ_iff`, `klrSourceJ_undecidable : IsSkew klrSourceJ ∧ ¬ ComputablePred (MutEquiv klrSourceJ ·)`
  (`Mat 124`), `exists_undecidable_quiver_124`.
* Axioms: propext, Classical.choice, Quot.sound only (`scratch-SC2/Axioms7.lean`); no sorry/axiom/native_decide.
* Both instances use the twisted generators (`h_{g_j} = h_j h_x⁻¹`), so no nontriviality facts about G are needed.
* Span check: one `decide +kernel` per instance on the first relator normal (mod nothing; integers ~330 digits),
  builds in seconds.

## 2026-12-01 — NEW TASK: van Kampen band/corridor argument (A_joint(u_n) >= 2Delta+2delta+1 for G_tern)
- reading prover-logs/collatz quiver.txt (~3042-4222) and docs/collatz/IDEAS.md
- read prover argument (lines 3400-3990). Writing my part of docs/collatz/BAND-BLUEPRINT.md
- blueprint written. Next: generic corridor layer. First: face-weight functional + monotonicity through vanKampen; corridor orbits.
- worked out a rigorous region-bound proof (excursion tree + free-kernel letter tracking; fixes a double-crossing gap in the log). Updating blueprint.
- appended §8 to BAND-BLUEPRINT.md (DIST agent had created the file with the interface). Starting generic layer: Corridor/Weight.lean
- writing Corridor/Genus.lean (Qv, A/B swaps nondecreasing, isolate, genus Qv<=0, Euler => Qv=0)
- Genus.lean builds: Qv_nonpos (genus>=0), Qv_eq_zero_of_euler. Next: bridge lemma (same face both sides => deletion disconnects).
- writing Corridor/Split.lean (comp helpers, split_spec: same-face deletion disconnects, via Qv)
- Split.lean builds (split_spec: bridge deletion disconnects). Next: converse van Kampen (Corridor/Converse.lean).
- Design decision (face counting): token invariant tok : darts → ℕ (constant on inner faces, injective across inner
  faces, face reading ~ entry tok). The vK diagram's tokens come from running the existing `bouquet` on a tagged
  alphabet `A × Option (ℕ × ℕ)` (relator letter p of entry i tagged (i,p)). A dart-counting argument shows that each
  tag occurs on exactly one inner dart (outer has one, tag classes are rev-closed hence even, inner darts total
  Σ|ρ_i|), so inner faces ↔ entries. This needs no change to VanKampen.lean.
- writing Corridor/Tok.lean (Inner, TokInv) and Corridor/VKTok.lean (tagged bouquet + counting)
- Tok.lean builds. Writing VKTok.lean part 1 (tagged lists + list counting lemmas)
- VKTok list lemmas build. Writing tag_count (dart counting => inner darts have distinct tags)
- tag_count builds. Writing bouquet_tok (assembly: tagged bouquet + counting + untag)
- VKTok.lean builds: bouquet_tok (van Kampen with face tokens) sorry-free. Next: folding the boundary with tokens.
- writing Corridor/FoldTok.lean (fold_outer_tok, fold_reduce_tok)
- fold_outer_tok builds. Writing fold_reduce_tok
- FoldTok.lean builds (fold_reduce_tok). Next: converse van Kampen with tokens (Converse.lean).
- writing Corridor/Converse.lean part 1: tree_trivial (rev-closed face reads 1)
- tree_trivial builds. Writing converse_tok (merge-induction)
- coordinator: DIST agent takes diagram-free parts (affine c-bound, |b_n|_H, K-structure + descent + l_X bound, deltaW_le_ext); interface will be §8a in BAND-BLUEPRINT.md. I keep: weights, genus, corridors, cutting, converse vK, CL, excursion tree, final assembly.
- Converse.lean builds (converse_tok). Next: Corridor/Cut.lean: outer_merge_tok, split_pieces_tok, then cut_corridor (walk: merge corridor faces into outer, split at the end).
- outer_merge_tok builds. Writing comptok_of + split_pieces_tok
- §8a interface published (Collatz/Tern/{Britton,CUses,KStruct}.lean). My target: 2*DeltaW n <= D.countP (charged && !isCRel). Continue corridor layer.
- Cut.lean part 2 builds (split_pieces_tok). Next: cut_corridor (the walk).
- KEY DESIGN for the region bound (resolves the descent formalization): keep the special segment s = B_n fixed and
  only pinch inside τ (linear innermost pinch). Invariant: every τ-segment lies in K and every K-letter b_γ of its
  reduced form satisfies Area(w) + dist_ext(γ,1) ≤ Area(w₀). A pinch step adds ≤ edge weight ≤ |v| to the letters of
  θ(v) while Area drops by |v|. At the end τ_f = B_n⁻¹ forces Area(w₀) ≥ dist_ext(n,1) ≥ DeltaW n. No double counting
  (a max-type bound per letter, never summed).
- Generic tools still needed: cut_corridor (walk + pieces), reglue identity, linear innermost pinch CL.
- writing cut_corridor in Cut.lean
- cut_corridor builds (walk + pieces as derivations).
- Region-bound recursion refined: state = reduced word ω starting at the special segment Sp; invariant: every
  non-special segment lies in ⟨b_γ : γ ∈ Cert⟩, Sp ∈ ⟨Cert⟩ b_{a^n} ⟨Cert⟩, where
  Cert = {γ | dist(γ,1) + Area(ω) ≤ Area(w₀)}. Free reduction is harmless, so each round rebuilds the diagram by
  vK + fold.
- CL_linear needs a recursion into the Z₁ piece *diagram* (exact boundary sideB ++ P₁). To get a clean TD for the
  piece: destroy the other component (isolate swaps keep Euler; S closed under φ and rev). Then reglue
  algebraically.
- writing Corridor/Destroy.lean (destroy_set)
- destroy_set builds. DIST done: bandLower_of_ts in Collatz/Tern/BandSplit.lean; my target: ts-count >= 2*DeltaW n. Reading §8a.
- §8a read: side_cost_ge counts sideGen letters (a^M, p, b_c); corridor faces give one sideGen letter each. Plan: walk_corridor (merge phase, returns final diagram), reglue, pinch_linear, CL_alg, RC, top-level.
- writing Corridor/Walk.lean (walk_corridor)
- walk_corridor builds. Writing reglue + final_split (Walk.lean)
- reglue builds. Writing tokinv_of, Cyc.of_agree, final_split
- final_split builds. Writing Corridor/Pinch.lean (pinch_linear)
- pinch_linear skeleton builds; filling token bookkeeping (case A then B)
- Pinch.lean builds: pinch_linear (corridor lemma, linear form) sorry-free.
- Corridor-lemma milestone reported to coordinator (SendMessage).
- INSTANCE PLAN (Band/*.lean):
  Basic: c-free relators, stable st = t/s, wt, B3-value `valB` of base words, DIST-derivation → lollipop list, cost.
  Faces: syntactic rotation table (decide) ⇒ each corridor face side = sideGen letters; corridor sides lemma:
    val sideA = evalW (sideGen M c) w, val sideB = (evalW (sideGen M' c') w)⁻¹, |w| = #faces,
    with (M,c,M',c') ∈ {(2,0,1,0),(1,0,2,0),(2,1,6,4),(6,4,2,1)} by entry letter t⁻¹,t,s⁻¹,s.
  Seg: segs (split at stable letters), SegOK C β ω (middle segs ∈ ⟨C⟩, wrap ∈ ⟨C⟩β⟨C⟩), preserved by
    Red.Step and by pinch replacement.
  Region: loop on stable count using pinch_linear; Cert R = {level-0 γ | EWWithin wt w γ, w ≤ R};
    conclusion DeltaW n ≤ R + cost L via deltaW_le_ext.
  Top: c-cut (cut_corridor, st = c) on u_n, c-kill, two regions ⇒ ts-count ≥ 2·DeltaW.
- writing Band/Basic.lean
- Band/Basic builds. Writing Band/Faces.lean (rotation table by decide, side values)
- face_table passes by decide (15s). Writing face_struct + corridor_sides
- Band/Faces builds (face_struct, corridor_sides). Next Band/Seg.lean; checking Mathlib splitOnP lemmas
- writing Band/Seg.lean (segs, segs_join, KC/SpOK/SpOKc, SegV, transitions)
- Seg foundations build. Writing segV_replace, segOK under Red
- segV_replace builds. Adding SegOK, Red preservation, word-level replacement
- Band/Seg builds (SegOK, replacement, Red). Next Band/Region.lean; checking Graph.lean (Cext, parity)
- writing Band/Region.lean helpers (wtE, Cert, cert_step per datum, integrality)
- Region: wtE needs classical decidability; fixing
- reviewing Faces.lean statements for cert step
- checking cRels3 / gT6 / evalW_gT6_rel to settle valuation of inner faces
- plan: inner faces valued via gT6 (kills c-free rels); reading theta3/eaff/side_cost_ge/EWWithin defs
- reading PinchTok/TokOK defs and ExtWalk mono lemma
- adding cert lemmas (KC_transfer, wt_le, cert_side) to Region.lean
- cert_side builds. Region loop design: induction on stable count; reading bouquet_tok/fold_reduce_tok/TD signatures
- checking Mathlib names (Subperm sum, subperm_of_subset, rotate split, countP_rotated)
- writing Band/Loop.lean part 1 (FaceR facts, gT6 kills, cost lemma, chain_ts, segOK_mid)
- Loop part1 fixes (rename FaceR.rinv->flip, IsRotated.rinv explicit, nil rotation)
- Loop part1 builds. Checking FreeGroup.IsReduced/reduce lemma names for region loop
- writing region_bound (Loop.lean part 2)
- region_bound builds! Next: Top.lean (c-cut on ternWord n). Reading cut_corridor statement + Tang.dval
- Top design: c-cut, CPiece table, c-kill filter, region_bound x2; grepping ternWord/ternBn/dval/aΓ
- reading bandLower_of_ts hypothesis + DeltaW + bb3_aΓ_pow statements
- writing Band/CCut.lean part 1: ternWord reduced
- CCut part1 (ternWord reduced) builds. Writing part 2: cface_table, c_chain, segs_pieces, init SegOK, c-kill
- CCut part2 builds. Next part 3: c-kill (kappa), cost lemmas; then Top
- writing CCut part 3 (kappa kill, cost lemmas)
- CCut builds fully. Writing Band/Top.lean (lol0, split_unique, ts_bound headline)
- Top.lean written; building
- Top.lean BUILDS (ts_bound, band_lower, tern_distance_lower). Checking sorry/axioms
- axioms OK (propext, choice, Quot.sound). Adding stop-time corollary
- appending status to BAND-BLUEPRINT §8, then message coordinator
- BAND-BLUEPRINT 8.9 status appended. Loading SendMessage to report milestone
- DONE: area-bound milestone reported to coordinator (band_lower, tern_distance_lower, _stop)
