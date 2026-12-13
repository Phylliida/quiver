# SDESC journal

## Goal
Phase 1: self-contained proof `docs/adjacent-descent/simple-poly/SDESC-PROOF.md` of the simple root-descent rule
(ONE-WAY or LAZY): (i) termination + correctness (obtuse root basis or correct rejection), (ii) explicit polynomial
update bound, (iii) polynomial bit sizes. Exact-arithmetic random test script (ranks 3-8, affine + indefinite).
Status message to main after Phase 1.
Phase 2: Lean in `lean/QuiverMutation/SimpleDesc/`: computable rule on integer matrices, correctness in library
root-system language, update bound, Costed cost bound; stretch: `decidePolySimple` like `E2E/A_XN6.lean`.
`SimpleDesc/CheckAxioms.lean`.

## Current state (2026-12-12, end of session; HANDOFF below)
Phase 1 DONE (SDESC-PROOF.md, sdesc_check.py, status sent). Phase 2 started: `SimpleDesc/{Rule,Basic,Step,
CheckAxioms}.lean` build (644 lines, no sorry; axioms = propext/Classical.choice/Quot.sound).
Build: `lake build QuiverMutation.SimpleDesc.CheckAxioms`.

## HANDOFF (precise next steps for a successor)
Files: Rule.lean (definitions: Kc, capC, symA, ev, isCand, cands, better, argBest, choosePair, elig, stepZ,
searchLoop, search, shiftK, colOp (= updateCol of 1), pdivMat, Out, kOf, betaOf, aOf, hNew, stepPair, step, act,
Res, loop, signMat, descend). Basic.lean (argBest_mem/min, choosePair_spec, choosePair_none, lower_obtuse = L1.3,
bilE, pr (+ algebra lemmas), col, congr_apply: (MᵀEM) i j = bilE E (col M i) (col M j), symA_congr).
Step.lean (UnitDiag, stepZ_some, searchLoop_induct, ZInv (norm 2, ≥0, support ⊆ V), search_spec, betaOf_none/some,
pr_beta_self, col_colOp, col_pdiv, pr_refl_self, choosePair_ne, diag_step = L1.1, heights_step = L1.2 positivity).
NEXT, in order (paper refs to SDESC-PROOF.md):
M2 Frame.lean (Theorem item 2 / Lemma 2.2 in library language): invariant `MoveInv S γ` (Moves.lean, needs
  `IsCartanLike S`, S = U+Uᵀ) for the ghost frame γ_j = img(col M_tot j), img γ v = Σ_c v c • γ c, with
  hG: symA E i j = bil S (γ i) (γ j). Needed lemmas: (a) MoveInv invariant under column negation (IsWgen depends
  only on reflMat S (±γ j); reflMat_neg) and under column swap; (b) `WordOther S γ y` = products of reflMat S (γ j),
  j ≠ y; MoveInv γ → WordOther P → MoveInv (update γ y (P *ᵥ γ y)) by MoveInv.move with ε=1; (c) conjugation
  reflMat S (W v) = W * reflMat S v * W⁻¹ for WordOther W (isometry; cf. Weyl.reflMat_mulVec_conj which assumes
  IsW); (d) search: img γ z = P *ᵥ γ j₀ with P WordOther (each addition is reflMat S (γ j), pr E z (ev j) = −1,
  eligible j ≠ y since 2h_j ≤ h_y, h > 0); (e) string: s_{f_{m+1}} = s_{f_m} s_{f_{m−1}} s_{f_m}, so reflMat S β̂ is
  WordOther; reflection step = (b) + negation; (f) pair division = j+1 alternating moves along f_m = y + m(x−y)
  (slots hold (f_odd, f_even)), then swap if j odd, then negate y. Then induct over `loop`; start frame =
  columns of signMat (negations of `simple`; for n = 1 there is no pair, handle directly or use the negation lemma
  proved from MoveInv fields, not from moves).
M3 Valid.lean (items 3): valid ⇒ never rejects (Lemma 2.5 via UserImpl.pair_pos_of_obtuse; check its hypotheses)
  and output = simples up to order (dyer_simple_system with w = 1).
M4 Count (items 1): Lemma 1.2 monotonicity (needs kOf ≥ 0 and 2a ≥ R from shiftK: k ≤ R/(2L) floor), §3 affine
  lemmas (reuse Affine.AffData, card_classes_le), §4 bins/runs/stretches, §5-8 (pattern_lemma, play_length_sq),
  §9 assembly: `loop (N n H₀ + 1)` never returns outOfFuel. §10 bits, Costed cost. This is the bulk (≈5k lines).
Testing note: #eval of `loop` is very slow in the interpreter (closure matrices; searchLoop recomputes z ᵥ* A);
materialize via Arrays for tests (see /tmp/sdesc_test.lean pattern: matz/vecz). Two small cases (3×3, 4×4) agreed
with Python; job sdesc-lean-x2 (6 small n≤4 cases, /tmp/sdesc_x2.lean) produced no output in ~30 min and was
stopped (interpreter cost, not a proof issue). A successor wanting a runtime cross-check should add an Array-based
executable copy of `step` and prove it equal to `step`.

## Older state
2026-12-12: started. Read COMMON.md and the six notes (LOCAL, STATELESS, GRAM, PARTNER, LAZY, ONE-WAY).

## Plan
1. Analyse the ONE-WAY rule + LAZY's sharper count; find gaps.
2. Write SDESC-PROOF.md, test script.
3. Status message.

## Design decisions (Phase 1)
- Rule = ONE-WAY partner descent with three repairs: (a) **radical check**: accept partner z only if
  (x+z, e_j) <= 0 for all eligible j (then supp(x+z) is affine and x+z is its null vector); this reduces the
  count to GRAM's argument (no crossing estimates, no 231 bound needed); (b) **cap** CAP=2(n+1)^3 additions in the
  search (classification-free termination); (c) eligibility threshold K=2(n+1)^3+1 instead of 6n
  (classification-free: ||d||_1 <= 2(s+1)^3+1 via the search chain + library `card_classes_le`).
- Stretches via quarter-bit bins beta(h)=floor(log2 h^4): small step = no bin changes. #large <= 4n(l+1).
- Indefinite path estimate via library `pattern_lemma` (witness <=10 nodes, entries <=231).
- PD chunk bound via library `play_length_sq` (4n^2).
- Correctness on valid inputs: library `pair_pos_of_obtuse` (discriminant), `dyer_simple_system`.
- Bound: O(n^15 Z^2) classification-free (O(n^8 Z^2) with classification marks<=6 and K=2n+30).

## Log
- 2026-12-12 start. Checked GRAM analysis in detail: sound once shifts use radical null vectors.
- Wrote `docs/adjacent-descent/simple-poly/sdesc_check.py` (rule + proof-quantity checks). Runs 40x(3 fam)x(n=3..8)
  seed 7: all pass (14713 steps, 11943 shifts, stretch max 1318, kind-2 intervals checked). Job sdesc-check-60 running.
- Bound derived: N <= 1.3e5 n^6 (n+1)^9 Z^2, Z = bitlen(H0). Writing SDESC-PROOF.md next.
- Wrote SDESC-PROOF.md (§0-12).
- Job sdesc-check-60 (seed 11) FAILED 'shift component not affine': SCRIPT BUG, not a gap. Instance: n=5, family
  affine, seed 11 run order (see /tmp/sdesc_repro.py logic), step 14: pivot 0, C={0,1,2,4} = triangle A2~ {0,1,2}
  plus pendant 4 (indefinite), supp delta={0,1,2} affine, delta=(1,1,1,0,0), (delta,e_4)=-1 <= 0 so the radical
  check passes. This is exactly Lemma 3.4 (supp delta affine, C may be larger/indefinite; kind I has priority).
  The stress check wrongly assumed C affine for every shift. Fixed: kind-2 stress uses shifts with PSD C only; added
  checks of Lemma 3.4 (supp delta affine with null vector delta) and Lemma 3.3 (PSD C => C = supp delta) at every shift.
  Rerun as job sdesc-check-60b (seeds 11, 12): all checks pass both seeds (shift_indefC 63/12, intervals2 6114/5443,
  maxratio 1.27e-13). Affine max updates/Z = 0.43..5.8 for n=3..8 (1660 updates, Z=288 at n=7 vs bound 3.9e22).
  Added explicit paragraph on shifts with indefinite C after Lemma 3.4, and §12 results.
- PHASE 1 DONE. Next: status message, then Phase 2 (Lean).

- Status message sent (Phase 1). Phase 2 started.
- SimpleDesc/Rule.lean builds: computable `step`, `loop`, `descend` (argBest instead of List.argmin: the Lex ℤ×ℤ
  order instance is noncomputable). #eval note: matrices are closures; materialize (Array) for testing; `lake env
  lean` can block on the lake lock when other agents build (timings unreliable). Cross-check job sdesc-lean-xcheck.
- SimpleDesc/Basic.lean builds: choosePair_spec/none, lower_obtuse (L1.3), bilE/pr calculus, congr_apply, symA_congr.

- Rule.lean restructured: step = match choosePair → stepPair (helpers kOf, betaOf, aOf, hNew); colOp = updateCol.
- Step.lean builds: stepZ_some, searchLoop_induct, ZInv, search_spec, pr_beta_self, col_colOp, col_pdiv,
  diag_step (unit diagonal preserved).
- KEY LIBRARY HOOK: `Moves.lean` `Reachable S γ` (frames from the standard basis by moves γ_i ↦ ±s_{γ_j}γ_i) +
  `Reachable.moveInv` (real roots, IsWgen ↔ IsW, e_k = ±Mγ_l) = item 2 of the theorem in library language.
  Plan M2: prove final ghost frame (columns of M_tot, S = U+Uᵀ) is Reachable: each SDESC reflection = word of
  moves (s_β = w s_x w⁻¹, w in ⟨s_{γ_j}: j≠y⟩); pair division = j+1 alternating moves along the string.

## Phase 2 plan (Lean, lean/QuiverMutation/SimpleDesc/)
1. Rule.lean: computable `step`/`run` on (E : Mat n, h : Vec n) with fuel; pair choice via List.argmin on Lex key.
2. Basic.lean: step matrix Ms, E' = Msᵀ E Ms, h' = h ᵥ* Ms, det = ±1, unit diagonal, heights positive/nonincreasing.
3. Roots.lean: strings (Lemma 2.1), W/Φ preservation (2.2).
4. Valid.lean: Lemmas 2.4-2.6 via `pair_pos_of_obtuse`, `dyer_simple_system`.
5. Affine.lean: Lemmas 3.1-3.5 (reuse AffData, card_classes_le).
6. Stretch/Chunk/Bound: §4-9 (pattern_lemma, play_length_sq). 7. Cost.lean, CheckAxioms.lean.

## SDESC2 (successor, started 2026-12-12)
### Goal
Targets: (1) soundness Thm 0.3 item 2 via MoveInv; (2) valid inputs (item 3); (3) termination + update bound,
parametric in eligibility constant K and mark bound; classification-free instance; (4) bit sizes / Costed.
### Plan (target 1, file SimpleDesc/Frame.lean)
- Frame invariant `FInv U h₀ E h Mt`: E = Mtᵀ U Mt, h = h₀ ᵥ* Mt, heights > 0, MoveInv S (col Mt ·), S = U+Uᵀ.
- MoveInv lemmas: signs (γ' i = ±γ i), swap (γ ∘ swap p q), word (update γ i (P *ᵥ γ i), P ∈ IsWgen S (update γ i 0)).
- refl conj identity s_{s_u v} = s_u s_v s_u (bil u u = 2, S symmetric), string f m = f0 + m d (all pairings 2):
  s_{f m} ∈ G for all m : ℤ (Int.induction_on); pair division via L(m) (move + swap) then swap + neg.
- search chain: reflMat S (Mt z) ∈ G (each addition is a simple reflection s_{γ_j}, j eligible ⇒ j ≠ y).
- det Mt = ±1 at the end from simple_eq (e_k in ℤ-span of the columns).
### Log
- TARGET 1 DONE: Frame.lean (MoveInv.signs/comp_perm/word/isWgen_iff/pdiv_string, reflMat_conj, string_mem) and
  Sound.lean (FInv, search_refl, beta_refl, frame_step, det_of_moveInv, loop_frame, finv_init, `descend_sound`).
  Axioms clean. Hypothesis only `∀ i, U i i = 1`.
- Shift.lean builds: shiftK_facts, kOf_nonneg, two_hbeta_le, hx_le_hbeta, R_le_two_a, one_le_a, betaOf_supp, betaOf_y.
- Target 2 plan (Valid.lean): `Valid U h₀ P` := MoveInv S (col P) ∧ obtuse ∧ h₀ > 0 on Π (Def 2.3; includes Π ⊂ Φ(e),
  implicit in "root system"; basis follows from det_of_moveInv). Transport to C = PᵀSP, B0 skew with cartan B0 = C;
  own pair_pos (copy of UserImpl.pair_pos_of_obtuse tail: Accel.chain_not_allpos, rec_pos), Kac.realRoot_sign for
  heights ≠ 0; step_ne_reject (flip guard arithmetic), output via dyer_simple_system (w = 1).
- TARGET 2 DONE: Valid.lean (gcmQuiver, pair_pos_std [Lemma 2.4 std coords], `Valid` = Def 2.3 via MoveInv,
  transport trW/trRoot/root_sign/height_ne/Valid.pair_pos) + ValidRun.lean (string_root, search_root, beta_root,
  flip_arith1/2, step_ne_reject [L2.5], loop_ne_rejected, output_simple [L2.6 via dyer_simple_system],
  `descend_valid` [item 3]). Axioms clean. NOTE: `Valid` includes "π_a are real roots of S" (MoveInv.root), implicit
  in Def 2.3's "root system"; basis property derived (det_of_moveInv).
- REFACTOR: rule now parametric: `structure Cfg (K : ℤ) (cap : ℕ)`, `Cfg.free n = ⟨Kc n, capC n⟩`; all of
  elig/search/kOf/betaOf/aOf/hNew/stepPair/step/loop/descend take `κ : Cfg` first. Items 2, 3 proved for every κ.
  Lemmas whose explicit args don't mention κ need `(κ := κ)` at call sites (kOf_nonneg, R_le_two_a, one_le_a,
  hx_le_hbeta, betaOf_supp, betaOf_y, beta_refl, beta_root). Backup of pre-refactor files: /tmp/sdesc2_bak.
### Target 3 plan (SDESC2)
Modules: Mono.lean (L1.2: slotwise h nonincreasing, target strictly decreasing, step shapes) → Bins.lean (§4: bins,
large ≤ Σ bins, small = unflipped refl with a·h(β) < H/4, runs/stretches: #stretches ≤ (n+1)(#large+1)) →
Affine (§3, general ι: L3.1–3.3; L3.4/3.5 concrete with card_classes_le) → Stretch (§5, S1–S4) → abstract marks
(§6–8, general ι; Lemma 6.1 via LinN.play_length_sq, 7.1 via UGPattern.pattern_lemma) → assembly §9.
Parametric: hypothesis `AffBound κ` (every affine block on ≤ n nodes: ‖d‖₁ ≤ K, ‖d‖₁ − 2 < cap) + mark bound μ.
