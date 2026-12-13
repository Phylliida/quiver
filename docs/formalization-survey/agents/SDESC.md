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
- 2026-12-12 (after harness restart): build checked OK (8461 jobs). Starting target 3.
#### Target 3 design (SDESC2)
- Trace: `Run κ s L` (s : ℕ → Mat n × Vec n, ∀ τ < L, step = next M_τ, s (τ+1) = act). `loop κ (N+1)` = outOfFuel ⇒
  Run of length N+1 (easy induction). Final: Run length ≤ N(n, H₀).
- bin v = Nat.log 2 (v.toNat^4); Φ = Σ bins; large step lowers Φ (slot heights nonincreasing). Small step = no bin
  change ⇒ unflipped reflection (pdiv j=0 included: β=e_x, a=2), new col y = e_y − aβ, others unchanged, 4·a·h(β) < H,
  all used columns have 2h_c ≤ H.
- Runs/stretches: #stretch starts ≤ #large + 1 + #(target changes inside runs); change times τ ↦ (#large before τ,
  target τ) injective (Lemma 4.2(b), needs "equal heights ⇒ reject").
- Stretch (fixed y, S = {c≠y : bin c < bin y}): p_τ c = A_τ y c, G = A restricted off y (fixed), p' = p − G t,
  t = a e_i + a k δ; facts F1..F6 (see SDESC-PROOF §5).
- Connectivity: own `Conn G J` (cut property) + tree certificate (dep/par; dep distinguishes grandparent ⇒ no
  nodup lists) for Lemma 7.1 / 7.3(b) path bounds; components via ReflTransGen. Kind III J := minimal non-PD subset
  of fired set (cut-connected by 2-partition argument) instead of a component.
- Parametric: AffBound κ μ: every affine block (≤ n nodes) has primitive null d with Σd ≤ K, Σd ≤ cap+1, d_j ≤ μ.
- Mono.lean (bins, step_shape, heights_le, small_step, eq_height_reject), Trace.lean (Run, Small, tgt, Phi,
  small_facts, card_large_le, factA, no_return = L4.2(b)), Count.lean (chg/starts counting, IsStretch,
  `Run.length_le`: L ≤ Φ + (1+Φ+(Φ+1)(n+1))·B given every stretch ≤ B; `run_of_loop`) all BUILD.
#### Inner part plan (stretch bound), files in order
Graph (Conn = cut-connected; tree certificate par/anc with anc v = insert v (anc (par v)), v ∉ anc (par v);
comp via ReflTransGen; minimal non-PD set is Conn) → Aff (PSD null ⇒ kernel; L3.2 primitive generator d; L3.3;
SOS identity zᵀGz = −½Σ G_jl d_j d_l (y_j−y_l)², y = z/d) → Path (L7.1 via pattern_lemma + tree bound
T_v ≤ (dep+1)T_u + b·dep(dep+1)/2; L7.3 via tree Cauchy–Schwarz y_v² ≤ dep·Σ_anc Δ²) → SData (abstract stretch:
S, G (global GCM: A on S×S, identity-like elsewhere), w, p, H, piv, ok, δ, k, a; facts; E0, L7.2) → Marks (chunks
4n²+1, kinds, keys, per-key bounds) → Bridge (concrete → SData; L3.4, L3.5) → FreeBound (card_classes_le) → Final.
Constants (mine): Kind I m ≤ 1+4P(K+1), P = 2310n+n²; III-indef m ≤ 2+4P; II m ≤ 1+224nD²·c; III-aff 2+O(nD²μ).
- Graph.lean (CutConn, Tree + exists_tree + Tree.induction, comp/comp_cutConn/subset_comp, PDon,
  exists_conn_nonPD) and Aff.lean (gv, PSDJ, AffB, rowsum_zero_of_psd, kernel_sign, exists_affB = L3.2,
  affB_eq_of_psd = L3.3) BUILD. Next: Path.lean (L7.1 path_bound, L7.3 affine_bound over ℝ).
- Path.lean BUILDS: gv_le_one/two, Tree.par_par_ne, `path_bound` (L7.1: T ≤ (2310|J|+|J|²)b), sos_identity (L3.1),
  `affine_bound` (L7.3 core: c = min T/d, 0 ≤ T_j − c d_j ≤ d_j √(2|J|F)).
#### Abstract stretch model (next: SData.lean, Kinds.lean) — precise math (N = card ι)
SD fields: S G w K p H piv ok δ k a; R=p(piv); V=S.filter(2w≤H ∧ −K R≤p); C=comp G V piv; t=a•(e_piv+k•δ);
g=Σδw; L=−Σ p δ. SF facts (ρ<ℓ): GCM G; w≥1 on S; piv∈S; R>0; p≤R on S; k≥0; k=0→a=R; R≤2a;
k≥1→ a=R−kL ∧ 0<L ∧ R<2(k+1)L ∧ δ≥0 ∧ supp δ⊆C ∧ δ_piv≥1 ∧ Gδ≤0 on S; 4a(w_piv+k g)<H; pstep on S;
Hstep; bin H const, H≥1; srch: piv∈V → AffB G (C ρ) d → [2(w_i+Σdw)≤H → (L_d≤0 ∨ 2L_d≤R) → k≥1] ∧ (k≥1 → δ=d);
affb: AffB G J d → J⊆S → Σd ≤ K ∧ d ≤ μ.
Derived: 16a(R−a) ≥ 3R² at shifts (x=kL ∈ [R/4,R/2]); qmono (p+G·T' nondecreasing on J ⇒ E0); L7.2 F+2P ≤ 2Σ q T.
Kinds per full chunk (Ch=4N²+1): I ∃¬PSD C; II ¬I ∧ ∃k≥1; III else (F=pivots not PD by play_length_sq,
J = exists_conn_nonPD, σ = max-R step with piv∈J). Key (kind, piv σ, log2 R σ), ≤ 3NZ keys.
Per key m marks: I: m ≤ 1+4(2310N+N²)(K+1) [b=2(K+1)r]; III-indef: m ≤ 2+4(2310N+N²) [b=4r, last firing p=−R];
II: J=C σ1 affine (Q(δ)≤0, PSD) δ=d; F/2+2P+2cL* ≤ 4N Qp², Qp ≤ 5rD, |L*|<2rD, (G) g≥H*/4 ⇒ c<1 [loss ≥ c g,
4(w−v)<v from bins], (L) else L*>0 [J ⊆ V σm ⇒ J = C σm ⇒ srch shift δ=d ⇒ L>0]; 2P ≤ 104ND²r², P ≥ (m−1)3r²/16.
III-aff: Qp ≤ 4rD, (L) ⇒ L*>R*/2 ⇒ c ≤ 64ND²r; T_i ≤ cμ+17μNDr; m ≤ 2+81μND².
- SData.lean BUILDS: SD/SF (abstract stretch), gv_add/smul/single, SF.{a_pos,t_nonneg,t_supp,wt_eq,H_succ,H_lt,
  H_anti,R_lt_H,shift_quad,Tv_*,Pv_succ,qmono (E0),lemma72,loss_ge}. pstep form: p(ρ+1) c = p ρ c − gv G (t ρ) c.
- Next: Kinds.lean (mark_sum, chunk marks injective, Lemma 6.1 via LinN.play_length_sq on subtype, E3,
  kind I and kind III-indef bounds), KindsAff.lean (kind II, III-aff), Stretch.lean (assembly).
- Kinds.lean BUILDS: a_le_R, mark_sum(P), ord_self/other, last_fire (E3), lemma61 (play_length_sq on subtype),
  chunk_lt, marks_card, `kindI_bound` (≤ 1+4(2310N+N²)(K+1)), structure KIII + kindIII_setup + `kindIII_indef_bound`
  (≤ 2+4(2310N+N²)). Next KindsAff.lean: drop', shift_affine, forced_shift ((L)), affine_interval (reals, (a),(b)),
  c_lt_one ((G)), kindII_bound (≤ 1+278NK²), kindIII_aff_bound (≤ 2+81μNK²).
- KindsAff.lean part 1 BUILDS: drop_lt_of_bin_eq', piv_mem_V_of_C, C_sub_S, shift_affine, forced_shift ((L)),
  sum_gv_d, affine_interval (L7.3 on interval, ∃ c, Qp with Qp ≤ dᵀp(s₁) + Σ_J d[−p(s₀)]_+, L*≤L₀, quad ineq),
  c_lt_one ((G)). Writing kindII_bound / kindIII_aff_bound next.
- KindsAff.lean BUILDS (all per-kind bounds): kII_arith, kindII_bound (≤ 1+278NK²), kIII_arith (reals),
  kindIII_aff_bound (≤ 2+81μNK²), dp_le. Heartbeat lesson: keep big lemmas' arithmetic in separate small lemmas,
  use linarith with explicit ring identities; positivity cannot use hypotheses.
- Next: Stretch.lean = assembly (choose kind/σ/J per chunk; fibres by key; ℓ ≤ (4N²+1)(3NZ·Mk+1)).
- Stretch.lean BUILDS: MarkP, chunk_mark (§6 incl. Lemma 6.1 contradiction), `SF.stretch_bound`:
  ℓ ≤ (4N²+1)(3NZ·Mk+1), Mk = 2+4(2310N+N²)(K+1)+278NK²+81μNK², hyps H0 < 2^Z, μ ≥ 1, K ≥ 1. NO SORRY.
- Remaining for target 3: Bridge (concrete stretch → SF, incl. L3.4 facts + L3.5 search on affine component),
  FreeBound (affb for Cfg.free via card_classes_le), Final (loop terminates within N(n,H₀)).

### SDESC2 HANDOFF (keep current)
Build: `lake build QuiverMutation.SimpleDesc.CheckAxioms` (CheckAxioms imports ValidRun only; add Stretch etc.).
DONE (no sorry): targets 1, 2 (descend_sound, descend_valid); target 3 outer count (Count.lean `Run.length_le`,
`run_of_loop`) and abstract stretch bound (Stretch.lean `SF.stretch_bound`).
TODO target 3 (in order):
(B1) DONE (Search35.lean `search_affine`). [was: Lemma 3.5 concrete: for state (E,h) with pair (x,y), V = elig, C = comp (symA E) V x affine
  (AffB on symA-restricted GCM) with primitive d, Σd ≤ cap+1 ⇒ search κ E h x y = some (d − e_x).
  Proof plan: refined stepZ_some (if chosen j = x then no other minimizer); invariant Inv z := ZInv ∧ 0 ≤ z ≤ d−e_x
  ∧ supp z ⊆ C; key step: Cauchy–Schwarz (z,e_j) ≥ −2 for PSD (use Q(z ± e_j)·…, or (z+e_j) norm ≥ 0 ⇒
  (z,e_j) ≥ −2), "= −2 ⇒ z = d − e_x" via AffB.gen, else min = −1 and chosen j keeps z+e_j ≤ d−e_x
  (w = d−z, (w,e_j)=1 ≤ 2w_j; only-x case w_x ≥ 2); fuel induction: Inv z ∧ D−1−Σz ≤ m ⇒ searchLoop m z = d−e_x.
  Also search connectivity invariant: supp z ⊆ comp (each added j has a neighbour in supp z).
(B2) Bridge.lean — concrete stretch [α,β) of a Run ↦ SD (S = {c≠y : bin c < bin y}, G = symA(E α) on S×S, 2/0
  elsewhere, w = h α, p ρ' = symA(E(α+ρ')) y, H = h y, piv = x, δ = e_x + z, k = kOf, a = aOf) and SF facts
  (see list in SDESC2 design notes: shift facts from shiftK maximality + smallness; Gδ ≤ 0 via radical check +
  lower_obtuse; pstep via symA_congr/colOp; srch from B1; affb from hypothesis AffBound κ μ).
(B3) DONE: FreeBound.lean (AffBound def, chain_exists, sum_null_le, `affBound_free`). [was: AffBound for Cfg.free: Σd ≤ 2(|J|+1)³+1 via Affine.card_classes_le on subtype (D−1
  pairwise incongruent norm-2 vectors 0 ≤ z ≤ d−e_x from the greedy chain of B1 without cap).
(B4) Final.lean — combine: Run.length_le with B = (4n²+1)(3nZ·Mk+1) and Φ ≤ n·bin H₀ ⇒
  `descend (Cfg.free n) U h₀ (N+1) ≠ outOfFuel`, N = Φ + (1+Φ+(Φ+1)(n+1))·B; parametric version with AffBound.
Item 4 (bit sizes, Costed) not started.
- (B1) DONE: Search35.lean builds: stepZ_spec/of/none, SInv, Q_add_ev, gv_out, gv_d_out, ge_neg_two,
  affine_step, final_state, vecMul_eq_gv, `search_affine` (Lemma 3.5: search = some (d − e_x) if C affine,
  Σd ≤ cap+1; G any GCM agreeing with symA E on eligible labels).
- Next (B3) FreeBound.lean: chain_exists via affine_step (X := J, comp G J x = J), transport to subtype ↥J,
  AffData (proper via gen), Affine.card_classes_le ⇒ Σd ≤ 2(|J|+1)³+1. Then (B2) Bridge, (B4) Final.
- (B3) DONE FreeBound.lean. Now (B2) Bridge: files Bridge1.lean (stretch invariants I1–I3 by induction from α:
  h ρ c = h α c, symA(E ρ) c c' = symA(E α) c c' for c,c' ≠ y, bins const; elig ↔ D.V; GCM of G := symA(E α) on S×S
  (2/0 elsewhere); search_supp: supp z ⊆ comp G X x [if j ∉ comp all terms z_c A_cj vanish ⇒ ≠ −1]),
  Bridge2.lean (SD instance `stretchSD`, SF proof; shift facts: k = kh impossible by smallness since
  2(h_x+(k+1)g) ≤ 4(h_x+kg) < H, so L > 0 ∧ k = kp ⇒ R < 2(k+1)L (Int.lt_ediv_add_one_mul_self)).
- Bridge1.lean BUILDS (search_supp, stS, stG, Run.stretch_pair, stretch_inv, stS_lt, stG_gcm, elig_iff).
  Next Bridge2.lean: pivAt, stretchSD, shiftK_bind (arith: k=kh impossible by smallness), gv_stG, betaOf_eq,
  `Run.stretch_SF`; then Final.lean.
- COORDINATOR NOTE (AFFCLASS): keep SF.affb shape (`AffB G J d → J ⊆ S → J.Nonempty → Σd ≤ K ∧ ∀c, d c ≤ μ`;
  extra J ⊆ S is only a weaker requirement) and AffBound def stable; expose final bound as function of (K, μ)
  (Mk N K μ). AFFCLASS will supply K = 2|J|+12, μ = 6.
- (B2) DONE: Bridge2.lean builds, NO SORRY: pivAt, stretchSD, betaOf_eq, shiftK_bind, shiftK_ge_one, gv_stG,
  setup, V_eq, `Run.stretch_SF` (every concrete stretch gives SF (stretchSD ..) μ (β−α) under AffBound n κ μ).
- Next (B4) Final.lean: stretch length via SF.stretch_bound (D.H 0 = h α y ≤ H₀ < 2^Z), Run.length_le,
  Φ ≤ n·bin H₀ < 4nZ, run_of_loop ⇒ descend κ U h₀ (N+1) ≠ outOfFuel. Parametric + free instance.
- (B4) DONE: Final.lean builds: Bst, Nbound, bin_lt_four, Run.heights_anti, `Run.length_bound`,
  `descend_terminates` (parametric in AffBound n κ μ, K ≥ 1, μ ≥ 1, |h₀| < 2^Z, fuel > Nbound n Z K μ ⇒ not
  outOfFuel), `descend_terminates_free` (K = μ = Kc n). TARGET 3 COMPLETE. All headlines in CheckAxioms: axioms
  propext/Classical.choice/Quot.sound only. Total SimpleDesc ≈ 7.3k lines, no sorry.
### HANDOFF update (after target 3)
Remaining: (i) optional formal `Nbound n Z (Kc n) (Kc n) ≤ C·(n+1)^15·Z²` (currently explicit polynomial only);
(ii) item 4 (bit sizes: |E| ≤ s(25H₀²)^N, heights in [1,H₀]) and Costed cost — not started.
- Final.lean additions: Mk_free_le, Bst_free_le, `Nbound_free_le` (≤ 10⁷(n+1)¹⁵Z², maxHeartbeats 2M),
  `descend_terminates_free_poly` (fuel 10⁷(n+1)¹⁵Z²+1 suffices), Run.heights_range (item 4 heights part).
### FINAL HANDOFF (SDESC2 end of session, 2026-12-12)
Build: `lake build QuiverMutation.SimpleDesc.CheckAxioms` (8487 jobs) — all headlines propext/choice/Quot.sound.
Files (6434 lines total, no sorry): Rule Basic Step (pre-existing) Frame Sound Shift Valid ValidRun Mono Trace Count
Graph Aff Path SData Kinds KindsAff Stretch Search35 FreeBound Bridge1 Bridge2 Final CheckAxioms.
DONE: items 1 (descend_terminates, _free, _free_poly), 2 (descend_sound), 3 (descend_valid); item 4 heights only.
NOT DONE: item 4 entry-size bound |E| ≤ s(25H₀²)^N and temporaries; Costed cost model. Plan: per step only
row/col y change (reflection: E'_{yc} = ±(E_{yc} − aΣβ_{c'}E_{c'c}), a‖β‖₁ ≤ a·h(β) ≤ 3H/2 via flip guard
[unflipped a·h(β) < H; flipped a·h(β) = H + |H'| ≤ 3H/2]); pair division columns ℓ₁ ≤ 2H₀+3 ⇒ factor (2H₀+3)²;
induct with Run.length_bound. AFFCLASS instance: prove AffBound n ⟨2n+12, 2n+12⟩ 6 from their Σd ≤ 2|J|+12,
d ≤ 6, then descend_terminates gives Nbound n Z (2n+12) 6 = O(n⁸Z²) (a poly lemma like Nbound_free_le needed).
