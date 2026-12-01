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
