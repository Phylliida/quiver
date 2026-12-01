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
