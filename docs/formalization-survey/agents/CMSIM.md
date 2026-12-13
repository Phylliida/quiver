# CMSIM journal

## Goal
P6 theorem (docs/prover-prompts-2026-12-08/P6-PROOF.md) in Lean, dir `lean/QuiverMutation/CounterSim/`.
For every counter machine M: computable C ↦ B(C), N ≤ 5m+930s+239, all-even, skew;
(i) MutEquiv (B C) (B C_*) ↔ halts; (ii) distance = 368·T(C); (iii) trace extraction; (iv) memory (later).

## Current state
Session 1 (2026-12-12). Built: Machine.lean (defs, UWalk.haltsIn), Lift.lean (uniform split,
enc, BrD tests, Lemma 1 = BrD.tval_enc), Branch.lean (brD, tv/dsp/Fm, Fm_enc, exists_Fm_of_lstep),
Gates.lean (Legal (7), Lemma 4 = blocks_of_legal, Lemma 2 = gate_word_AB/BA).
SiteMove.lean DONE: Phi, corr_pair, Msite (physical labels + flips), smove_Msite (formula (6),
needs W skew), fireList_Msite (pairwise non-adjacent list), fireList_dbl (mirror: W unchanged).
Next: Construction.lean (E, rows, B) with local sites LSite = Fin 3 × Fin 4 ⊕ Fin 11
(signals (g,pos); others k=0..10 = paper sites 13..23), then GateAlgebra.lean (Lemmas 3, 5).

## Plan
(1) machine defs + Lemma 1 + Lemma 2 + state splitting §1.1
(2) construction §2 as Lean defs
(3) §3 upper bound
(4) §4 extraction
(5) §5 Lemma 9 + Lemma 4

## Log
- 2026-12-12 session 1: start; surveying library (Basic, ReflClass, Tang/GMat, Tang/Normalize, ConnMut).

## Architecture (decided session 1)
- Uniform state split: lifted states `LState s = Option (Fin s × Bool)` (none = HALT^0); every branch
  q^e → p^{!e} (or → HALT). Branches `Br s = Option (Fin s × Bool × Bool)` (none = global dummy;
  INC states' second slot = dummy). J = 4s+1 always ⇒ N = 5(46J+m+2s+1)+4 = 5m+930s+239 exactly.
  ≥ 2 gates always (needed in Lemma 9).
- Coordinates `Coord = Fin m ⊕ LState s`. Gates `Br × Bool` (false=A). Sites `(Gate × Fin 23) ⊕ Coord`.
- KEY ABSTRACTION (physical labels, no permutations): single-copy matrix `Msite E s x y Y` on
  `S × Bool ⊕ O`: principal s_a s_b σ_γ σ_ν E_ab, mixed (o,(a,γ)) = x_o a + s_a σ_γ y_o a, outside Y.
  Site move at a (mutate (a,0),(a,1)) ↦ Msite E (s flipped at a) x' y' (Y + drift), with (6):
  x'_a=-x_a, y'_a=y_a, x'_b=x_b+|E_ab|x_a, y'_b=y_b+E_ab Φ(x_a,y_a)  (y-update independent of s!).
- Doubled system = single-copy system over sites Bool × S with E' = diag(E,-E), rows (x,-x),(y,-y),
  guard = extra outside row with zero mixed entries. Drift of + gate cancels drift of - gate.
- Lower bound chain: rowGcd ⇒ π fixes outside; normalize (full vector, LOCAL copy with length bound)
  ⇒ no outside letters; guard parity; cross-copy block stays 0 ⇒ split W=W+ ++ W-; π maps copies to
  copies (B_* copies connected, cross block 0); per copy: normalize_strict + pairing induction
  (invariant: fixed involution m on copy, opposite principal rows, equal v; uses crit_pair /
  pull_last) ⇒ pair word; marker supports invariant ⇒ m = physical mates; markers ⇒ π = sign perm,
  copy exchange impossible ⇒ exact (x,y) target. Then single-copy (x,y) site-word analysis:
  syllable normal form (push-reduce), Lemma 9, Lemma 4, Lemma 2/3/5 ⇒ valid walk, 184 letters/word.
- Machine graph lemma: undirected walk (with stutters) of length n from C to C_* ⇒ HaltsIn C t, t ≤ n.

## Construction design (session 1)
- LSite = Fin 3 × Fin 4 ⊕ Fin 11. h: sig 1; oth [1,1,2,1,1,2,2,1,1,2,26]. c: sig 1, oth k<10: 1, k=10: -1.
  v: sig f_pos, oth0 1, oth1 -1, else 0. l: oth 2,3 χη; 4,5 τη; 6,7 2ρη; 8,9 2εη (η by parity).
- D: D(sig(g,p),oth0)=D(oth0,sig)=-2f_p; D(oth0,oth0)=22; D(oth1,oth1)=-2; phase diag -2 on
  {4,5} if same type, {6,7} if partners, {8,9} always; R bordered by row sums at oth10.
- canon i j := (A,B) or (same type ∧ brIdx i < brIdx j). E(i,x)(j,y) = σ·L if canon, else -(σ·L)^T.
- σ: oth-oth +1; one signal: alt(pos) (+,-,+,-); sig-sig same type +1; A_r→B_t group g→g':
  g'=0: U(λ_rg, sgn b)[p][q]; g'=1: U(λ_rg, b - sgn b); g'=2: +1, b = ℓ_rg(d_t).
- readout: E(i,x)(ro a) = H h_x · (if i=B_t, x=sig(0,p), d_t a ≠ 0 then -d_t(a) w_p else 1).
- Rows: O = Option (Fin 3 ⊕ Site) (none = guard; inl 0/1/2 = data/ctrl/phase; inr a = marker a).
  scales g = 2(1+26j), data j=1, ctrl 2, phase 3, marker 4+idx(a).
- brIdx none=0, some(q,e,k)=1+4q+2e+k (< J=4s+1); coordIdx inl i=i, inr none=m, inr some(q,e)=m+1+2q+e.

## HANDOFF (2026-12-12, paused by coordinator for harness restart)
State: 7 files in lean/QuiverMutation/CounterSim/ (1761 lines), ALL BUILD, no sorry/native_decide:
Machine, Lift, Branch, Gates, SiteMove, Local, Construction. No CheckAxioms.lean yet (create it next).
- Construction.lean (just completed, builds): Site/Row/Vtx types, brIdx (+injective), canon
  (+asymm/total), Lmag, bco, sgnC, Egg, sgnR, Esite (+Esite_skew), xrow, yrow, lIdx/coordIdx/siteIdx/
  rowIdx, gsc, Xs, Ys, Wg (+skew), flipS, Bst, Bmat. NOTE: needed explicit instances
  `instDecEqGL`, `instDecEqSite` (DecidableEq (Site m s) is NOT found by inferInstance — synth fails).
- Local.lean: all local identities proved by `decide` (fast, ~15 s): R_c, R_v, R_l, hc_zero, hv_zero,
  hl_eq, abs_Rl_le, Rl_symm, hl_pos, Dl_diag_ll, Umat_col/row (4), abs_Umat, sum_fv, sum_wv_fv,
  alt_group_zero.
NEXT STEP: GateAlgebra.lean = Lemma 3 + Lemma 5 in the form
  fireList (dblList (gateList i)) (Bst M z u N) = Bst M z' u' (tog N i)   [Legal N i],
  (z',u') = gstep (M.tv) (M.dsp) per (1). Via fireList_dbl reduce to
  (a) fireF U (flipS N) = flipS (tog N i); (b) fireX (Esite M) U (Xs N) = Xs (tog N i) (Lemma 3);
  (c) fireY (Esite M) U (Xs N) (Ys M z u) = Ys M z' u' (Lemma 5). Needed helper lemmas:
  |Egg i j x y| = Lmag i j x y (i≠j; Lmag ≥ H-22 > 0, |sgnC|=1 needs λ, sgn b, b - sgn b ∈ {-1,0,1},
  i.e. |ℓ_rg(d_t)| ≤ 2 and d_t entries ∈ {-1,0,1}); tog lemmas for eps/chi/tau/rho;
  Phi_of_unit for data row; gateList i := lsites.map (inl (i,·)) with explicit lsites list
  (Nodup + complete by decide). Detailed case analysis of the sums is in this journal's design notes
  and P6-PROOF §3.2–3.3 (A_r→B_t uses Umat_col; B_t→A_r uses Umat_row; readout uses sum_wv_fv;
  nonsignal receivers use alt_group_zero; same type uses sum_fv).
Then: Upper.lean (compile run, 368 letters/step), then lower bound per Architecture section.

## Session 2 (2026-12-12, after restart)
- Created CheckAxioms.lean (all headlines: only propext/Classical.choice/Quot.sound).
- GateBasics.lean: lsites/gateList/sum_gate; tog lemmas (eps/chi/tau/rho); lam_cases, abs_dsp_le,
  abs_ell_le, abs_bco_le; abs_sgnC, Lmag_pos/symm, abs_Egg, abs_sgnR, Esite_gate_self.
  NOTE: needed `instDecEqLSite` explicit instance too.
- GateAlgebra.lean: **Lemma 3** = fireX_xrow (per-row lemmas fireX_data/ctrl/phase via generic
  fireX_self/other/ro); **Lemma 5** = fireY_yrow (grp lemmas grp_AB/BA/same/nonsig/ro; sum_phi_data;
  fireY_data_A/B).
- Upper.lean: wordOf/gmutateSeq_wordOf, fireX_Xs/fireY_Ys (scaling), gate_fire (92 letters),
  gates_fire, blockWord (368 letters), block_word, **upper_bound**: HaltsIn C T → ∃ ks,
  |ks| = 368 T ∧ gmutateSeq ks (Bmat M C) = Bmat M terminal (identity relabelling).
- Perf lessons: never `simp` goals containing `(gateList i).toFinset` membership (whnf timeout) — use
  split_ifs / mem_gateList; avoid `congr 1` on big Msite terms (use funext + rw or congrArg₂).
NEXT: lower bound. Order: (L1) local normalize with length bound (copy of Tang.normalize adding
|ks'| ≤ |ks|); (L2) Lemma 7 row gcds ⇒ π fixes outside+guard; guard/outside-letter elimination;
(L3) components; (L4) Lemma 8 pairing; (L5) single-copy (x,y) site-word analysis: syllables,
Lemma 9, Lemma 4 ⇒ walk. Consider doing (L5) first (pure combinatorics on x-rows, self-contained).

### Session 2, lower bound started
- Persist.lean (builds): fireA (=(9) on one row; equals fireX with A=|Esite|), negMass, Persist,
  persist_step (Lemma 9 persistence), fireAs/SylOK/persist_list, fireA_neg/fireAs_neg (overall sign),
  persist_block_pos (endpoint contradiction).
- NormLen.lean (builds): normalize_len, normalize_strict_len (Tang.normalize + |ks'| ≤ |ks|).

## HANDOFF (lower bound plan, precise; update as pieces land)
Remaining files to write (suggested names), in order of independence:
(a) Pairing.lean — Lemma 8 abstract (on Tang.St, act = one copy): given Good act s0, v0 > 0 on act,
    SInc at s0 for all act, StrictPath w from s0, and a fixed involution m on act (m i ≠ i, act (m i))
    such that at the END state σ: (∀ i k, act i → act k → σ.B (m i) k = -σ.B i k) and
    σ.v (m i) = σ.v i: then ∃ w'' = concatenation of pairs [j, m j], σ0.run w'' = σ, |w''| = |w|.
    Proof: strong induction on |w|; last letter i strictly decreasing at σ (reverse of SInc), mate j
    also (equal v, equal budget: budget via kernel eq + opposite rows); B i j = 0; undo i (zero edge
    keeps j decreasing), then Tang.pull_last on prefix gives prefix = w''' ++ [j]; invariant (opposite
    rows within act, equal v) preserved by the double step at a mate pair (compute with
    gmutate_pair_eq from SiteMove.lean). Plus marker-support invariance along pair words.
(b) Single-copy state words: sm a (f,X,Y) = (update f a (!f a), Xmv E a X, Ymv E a X Y);
    foldl smove w (Msite E f X Y W) = Msite E f_w X_w Y_w W_w (induction, W skew via drift_skew_of).
    Syllable reduction (push-reduce into List (block × Finset site), consecutive blocks distinct)
    preserving state action (moves in one block commute; double move = identity at state level).
(c) Lemma9.lean — instantiate Persist with blk : Site → Option Gate (inl (i,_) ↦ some i, inr ↦ none),
    A = |Esite M| (0 within block: Esite_gate_self / readout 0; ≥ 2 between: Lmag ≥ H-22, H h ≥ H).
    Initial Persist: (A) first non-complete syllable U: control row x = xrow N ctrl (fireX_ctrl needs no
    legality); proper subset of gate i: Σ_{a∈U} h_a c_a ≠ 0 (one negative entry -26 = sum of all
    positive h on the 22 others); sign σ; bounds -1 + H - 23·22 = 517 ≥ 23; readout subset d:
    -1 + H d ≥ d. (B) first illegal complete gate: phase row = l(N); S = χ-τ+2ρ-2ε ∈ {±2,±4,±6};
    bound -2 + 2H - 23·22·2 = 1034 ≥ 46. Endpoint: target control row c and phase row l(∅) have
    both signs on every gate block; ≥ 2 gates (dummy none gives (none,false),(none,true)).
    Then Lemma 4 (blocks_of_legal) + final control row ⇒ N = ∅; iterate gate_fire-style state
    lemmas (fireX_xrow/fireY_yrow) + block dynamics ⇒ LWalk n c lterminal, 92 n ≤ #site moves.
(d) Extract.lean — Lemma 7: rowGcd (Tang.rowGcd_of_gmutateSeq_eq) ⇒ π fixes each outside row & guard
    (needs gcd computation of Bmat rows: outside g_j, guard 4, active 2); normalize_len with act = all,
    v = 1 on active ⇒ outside coords stay 0 (guard charge Σ 2g_j v_j = 0) ⇒ no outside letters;
    guard letters commute out, parity even ⇒ cancel. Components: cross-copy block stays 0, letters of
    different copies commute ⇒ W = W+ ++ W-; π maps copy to copy (B_* copies connected: |E| > 0
    between blocks). Then (a) per copy + markers ⇒ π on copy = flip permutation, copy exchange
    impossible (E ≠ 0) ⇒ exact (X,Y) of the single copy = target (unscale by gsc > 0).
(e) Main.lean — combine: MutEquiv ↔ halts, distance = 368 T (upper_bound + lower), reindex to Fin N
    via an explicit computable equiv (mutEquiv_reindex_iff, reindex_gmutateSeq in Tang/GMat.lean).

### Session 2, later
- Pairing.lean (builds, no sorry): PairInv (opposite rows on act + equal coords), IsMate
  (fixed-point-free involution of act), entry_mate_zero, budget_mate, pairInv_pair (double step at a
  mate pair keeps PairInv; uses gmutate_pair_eq), PairWord (snoc of [j, m j]), **pairing** (Lemma 8
  backward pairing: StrictPath w from s0 + PairInv at end ⇒ PairWord w' same endpoint/length).
  Hypotheses: Good act s0, v ≥ 0, Inc at s0 for act, IsMate. Uses Tang.pull_last.
- CheckAxioms: 27 headlines, all standard axioms.
HANDOFF status: (a) DONE except marker-support invariance (needed to identify m with the physical
pairing). Next: (b) single-copy state words + syllable reduction, (c) Lemma9 instantiation,
(d) Extract (Lemma 7, components, marker step), (e) Main.

### Session 2, end of context (HANDOFF — resume here)
Files (15, ~2970 lines, all build, 0 sorry; CheckAxioms: 30 headlines, standard axioms only):
Machine, Lift, Branch, Gates, SiteMove, Local, Construction, GateBasics, GateAlgebra, Upper,
Persist, NormLen, Pairing, StateWord, CheckAxioms.
- StateWord.lean: SSt = (flips, X, Y); smS E st a (formula (6) on states); foldl_smove_Msite
  (matrix word of site moves = Msite of state word, W' skew carried along); smS_smS (involution, needs
  E a a = 0); smS_comm (zero mutual entries ⇒ commute).
NEXT (in order):
 (b2) state-level block firing: for a nodup list U in one block (pairwise E = 0),
      U.foldl (smS E) (f,X,Y) = (fireF U f, fireX E U X, fireY E U X Y) — copy the X/Y parts of
      fireList_Msite's proof (SiteMove.lean) at state level; then push-reduce a site word into
      syllables List (Option Gate × Finset Site) with SylOK, same state action, Σ|U| ≤ |w|.
 (c) Lemma9: instantiate Persist (blk, A = |Esite M|, fireA = fireX row) as in the plan above.
 (c2) assemble single-copy walk theorem: word w on states from (flips 0, Xs ∅, Ys (enc c) 0) to
      (·, Xs ∅, Ys (enc c*) 0) ⇒ ∃ n, 92 n ≤ |w| ∧ LWalk n c c*.
 (d) Extract: Lemma 7 (rowGcd), outside/guard letter elimination (normalize_len, act = all),
      components, pairing per copy + marker supports ⇒ physical pairs ⇒ site words; copy exchange
      impossible ⇒ exact target state.
 (e) Main: MutEquiv ↔ Halts, exact distance 368 T, reindex to Fin N (N = 5m+930s+239).
- (b2) DONE: StateWord.foldl_smS_block (state-level block firing = fireF/fireX/fireY);
  Syllable.lean: fireS, pushH, reduceW, actRev (reversed: head = last syllable), RevOK (nonempty,
  in-block, consecutive distinct), sizeR, **reduceW_spec**: RevOK ∧ same action ∧ size ≤ |w|
  (hyps: E a b = 0 within a block, E a a = 0). For Persist use the forward list (reduceW w).reverse;
  relate RevOK to Persist.SylOK (not yet written). NEXT: (c) Lemma9 instantiation.

## CMSIM2 (successor, 2026-12-12)
### Goal
Lower bound + main theorem (MutEquiv ↔ halts, every connecting word ≥ 368 T, Fin N statement),
then trace extraction if context allows. Start from HANDOFF items (c), (d), (e).
### Plan (decided at start)
(c) Lemma9.lean: blkS (inl (i,_) ↦ some i, inr ↦ none); forward syllables F = (reduceW w).reverse
    with IsChain (fst ≠); Lemma 9 by induction on F generalizing N with ctrl/phase rows = xrow N;
    bad syllable ⇒ Persist (cases: readout subset / proper gate subset via ctrl row; illegal full gate
    via phase row) ⇒ persist_list ⇒ contradiction with final ctrl/phase row on a gate ≠ final block.
    Then blocks_of_legal + gate_word_AB/BA + Fm_enc ⇒ LWalk; 92 n ≤ |w|. Work on UNSCALED rows.
(d) Extract.lean: rowGcd (Tang/QuiverReduction) ⇒ π fixes outside+guard (active row gcd | 2 via
    ctrl entry ±106 and a readout/data entry; outside gcd = gsc; guard gcd divisible by 4).
    normalize_len (act = all, v = 1 on active) ⇒ no outside letters (guard row kernel eq).
    IDEA: no guard elimination needed — guard letters do not change active rows/columns while guard
    has zero active incidence; prove "active restriction" lemma by induction instead of commuting.
    Copies: cross entries stay 0; per-copy restriction depends only on that copy's letters.
    π maps copies to copies: only needs connectivity of each copy of B_* (complete multipartite
    blocks, ≥ 2 blocks) + zero cross block at the end (no persistence of connectivity needed).
    Per copy: normalize_strict_len (act = copy) + pairing with m := π⁻¹ ∘ swap ∘ π; marker supports
    invariant under mate double steps ⇒ m physical; then markers (X=0,Y=e_a fixed) ⇒ copy exchange
    impossible, exact (X,Y).
(e) Main.lean.
### Log
- start: read COMMON, HANDOFF, P6-PROOF §§4–5.
- (c) DONE: Lemma9.lean (FOK/fwdS forward syllables, blkS/hS/absE, absE_gate_approx, two_le_absE,
  persist_gate, persist_ro, ctrl_sum_ne (8), bad_syllable, no_persist, **lemma9**) and Walk.lean
  (fwd_gates, walk_blocks, chain_of_FOK, **walk_of_states**: unscaled single-copy word from
  (f, xrow ∅, yrow (enc c) 0) to (·, xrow ∅, yrow (enc c') 0) ⇒ ∃ n, 92 n ≤ |w| ∧ LWalk n c c').
  Both in CheckAxioms, standard axioms. Pitfall: `rfl` on fwdS of `gsyl i` timed out (whnf of
  toFinset) — use fwdS_cons/gsyl_snd/fireS_mk rewrites. Distinct `match` lambdas in two statements
  are not syntactically equal (ring fails) — use a named def (cS).
NEXT: (d) Extract.
- Labels.lean DONE (builds): rowIdx/siteIdx/coordIdx/lIdx injective, gsc_ge/gsc_mod, Bst_aa/oa/ao/oo
  (entries at u=0, N=∅), exists_unit, rg_out (= gsc), rg_guard (4 ∣, > 0), rg_act (∣ 2, Bezout with
  ctrl entry 106 and |E a b| ∈ {1024, 2048, 26624}), **perm_fix_out**.
- Lemma9: big_absE (1002 ≤ |E| between blocks; for SInc > 2 in per-copy normalization).
- NEXT Outside.lean: normalize_len (act = all, v0 = 1 on active) ⇒ ks'; guard kernel at end ⇒ outside
  coords 0 throughout; OutInv (guard-active 0, outside rows nonzero on active, v_guard = 0) along
  prefixes ⇒ no outside letters; act_restrict (guard letters do not change active rows); copy_restrict
  (cross zero, per-copy rows depend only on own letters); target-copy connectivity ⇒ π maps copy c
  into copy (xor c d). Deliverable `extract_copies` (see plan in head).
- Outside.lean DONE (builds): v0, other/blk_other, sum_vtx, Rl_even, Esite_even, Bst_skew,
  Bst_even, Bst_ker, budget_act_ge (≥ 1002 for any v ≥ 0 that is 1 on both members of site
  `other a` in the copy), OutInv/outInv_mut/out_contra/outInv_init, **out_free**: connecting word ⇒
  ks' with no outside letters (only active/guard), same endpoint, |ks'| ≤ |ks|.
- NEXT Copies.lean: act_restrict (guard letters irrelevant for active rows), copy_restrict, cross zero,
  connectivity ⇒ π(copy c) ⊆ copy (xor c d); deliverable extract_copies.
- Copies.lean DONE (builds): isA/cpy/srcCopy, act_restrict, CrossZero/cross_mut/cross_seq,
  copy_restrict, length_filter_copies, crossZero_Bst, Bst_act_ne, col_const, copy_perm,
  **extract_copies** (u c copy words, Σ|u c| ≤ |ks|, rows of copy c of gmutateSeq (u c) B0 =
  B1 (π x) (π j), π maps copy c into copy xor c d). Pitfall: `simp_all` with matrix hyps times out;
  use `revert h; cases ..; decide` for Bool facts. Avoid `set` in big proofs.
- NEXT: PairMore.lean (generic: MarkQ, markQ_pair, dstep involution, pair_back along PairWord), then
  PerCopy.lean: strict normalization on copy c (v = indicator), m := π⁻¹∘swapM∘π (IsMate, PairInv via
  marker charge), pairing, MarkQ back to start ⇒ m physical, PairWord ⇒ smove list L (commute within
  pair via Msite zero diagonal), copy projection of doubled state (sg c · gsc o scaling), compare with
  target via markers ⇒ site-preserving, d = false (copy exchange ⇒ E a (other a) = 0), exact X, Y ⇒
  walk_of_states ⇒ |u c| ≥ 184 n_c.
- PairMore.lean DONE: dstep, MarkQ, markQ_pair, dstep_invol, back_one, **pair_back**.
- CopyPairs.lean DONE: swapM, actC, vC, mkV, Bst_mk, good_copy, charge_mk, symm_copy, mateOf,
  isMate_mateOf, pairword_sites, **copy_pairs**: copy word u (rows end at π-pullback) ⇒ site list L of
  copy c with 2|L| ≤ |u| and gmutateSeq u B0 = L.foldl smove B0.
- NEXT CopyWalk.lean: Proj (doubled ↔ single state, sg c · gsc scaling), marker rows fixed, compare
  with target ⇒ site-preserving, exclude exchange, exact X,Y ⇒ walk_of_states; then Main.lean.
- CopyWalk.lean DONE: Phi_sg, Proj/proj_smS/proj_foldl, zero_row_foldl, **copy_final** (markers ⇒ π
  site-preserving; copy exchange ⇒ E_{a,other a} = 0 contradiction; exact unscaled rows),
  **copy_walk**: ∃ n, 184 n ≤ |u c| ∧ LWalk n (liftC C) (liftC C').
- NEXT Main.lean: lower_bound, gmutEquiv_iff_halts, exact distance, Fin N reindex (FinEnum.equiv?).
- Main.lean DONE (builds): **lower_bound**, **gmutEquiv_iff_halts**, **distance_eq** (natural type),
  FinEnum Bool instance, card_vtx (= 5m+930s+239), vtxEquiv (computable, FinEnum.equiv + finCongr),
  BN, **BN_skew**, **BN_even**, **P6_mutEquiv_iff**, **P6_distance**. CheckAxioms: all standard.
  Goals (1) and (2) COMPLETE, unconditional.
- NEXT (3) trace extraction: trace_walk (∃ n, 368 n ≤ L ∧ UWalk n C C_*), then list-valued walks
  containing the forward run (Sublist argument: stutter / forward / backward step cases).
- Trace.lean DONE: Machine.FwdRun, fwdRun_of_haltsIn, fwdRun_unique, fwdRun_sublist (every undirected
  walk list from C to C_* contains the forward run as a sublist), UWalk.toList, **trace_extraction**
  (word of length L ⇒ walk C → C_* with ≤ L/368 edges containing the whole forward run, T and run list).
### CMSIM2 final state (2026-12-13)
Goals (1) equivalence, (2) exact distance 368 T, (3) trace extraction (existential form): DONE,
unconditional, standard axioms only (CheckAxioms: 50+ headlines). New files (2447 lines): Lemma9, Walk,
Labels, Outside, Copies, PairMore, CopyPairs, CopyWalk, Main, Trace. Build:
`lake build QuiverMutation.CounterSim.CheckAxioms`.
NOT done: (a) the §5.2 decoder as an explicit computable function (we prove existence of the walk);
(b) §6 memory/bit-length bounds S(C) ≤ σ ≤ S(C)+c'_0; (c) primitive recursiveness of C ↦ B(C)
(Lean has a computable `def`; no Primrec proof); (d) the remark that loop erasure yields exactly the
forward run (we prove the forward run is a sublist of every walk).
