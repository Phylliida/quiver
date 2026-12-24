# LEVICT4b (Theorem 7.7: incidences of large sorts; started 2026-12-23)

## Goal (coordinator)
Formalize `LEVICT-PROOF.md` §7: Lemmas 7.1–7.6 and **Theorem 7.7** — on a valid input (unit diagonal,
`Valid U h₀ P`, `|h₀ j| < 2^Z`, `1 ≤ Z`, `AdmGood F n` as in LEVICT3's `descendEv_counts_le`), the sum `I` of `|J_σ|`
over all continuing large folds `σ` of a `descendEv` run (large: `‖λ‖₂² > 256mL²` for the coordinates `λ` of `p_J`
just after the entrant's firing; only components of the unbounded affine types `Ã_{m−1}`, `D̃_{m−1}`) satisfies
`I ≤ ¼(869 + 477b + 45b²)n³Z` (`b = ⌈log₂(2n)⌉`); state it as `I ≤ 348·b²·n³·Z` (or the exact form) with an explicit
definition of the counted quantity on the run (a function of `descendEv`'s trace, like `descendEvCnt`).
Then the incidence-limited variant: extend LEVICT3's `descendEvL` with the incidence limit `N_inc = 4096·b²·n³·Z`
(reject when a large continuing fold would push the sum over `N_inc`; §8.3), prove it equals `descendEv` on valid
inputs and that the counted sum stays `≤ N_inc` on every input (pattern `descendEvL_valid`, `descendEvL_cnt_le`).

Reuse: LEVICT3's e-copies of the LPB layer (EvictTrace, EvictPay, EvictSeg, EvictGroups, EvictCausal, EvictRatio,
EvictProp, EvictBfs, EvictCountTotal: groups `G`, anchors, `M_G`, `D_G`, `s_G`, segment counts and their sums
`Σ s_G`, `Σ D_G`, `Σ log₂ M_G`); §6 facts from LEVICT4a's files `EvictCoordBasic/Models/ModelsD/Proc.lean`
(read-only: `coord_fire` = Lemma 6.1, `tot_aff`/`normId` = Lemma 6.4, models). If you need Theorem 6.3
(`‖λ'‖∞ ≤ L` for the final coordinates) and LEVICT4a has not proved it yet, prove it in your own file from the
definitions, and tell the coordinator.
Files: new `lean/QuiverMutation/SimpleDesc/EvictInc*.lean` only (+ `EvictIncCheckAxioms.lean`). Do not edit any
existing file: Evict* (LEVICT3, committed) and EvictCoord* (LEVICT4a, still running) are read-only for you.

## Current state
- 2026-12-23: **HANDOFF completed by LEVICT4b2** (R6, R7 done; see "# LEVICT4b2" below).
- 2026-12-23 **STOPPED with HANDOFF (context budget).** 13 new files EvictInc*.lean (3681 lines), all build, no
  sorry/admit/axiom/native_decide; EvictIncCheckAxioms.lean builds, every headline [propext, Classical.choice,
  Quot.sound]. Build: `lake build QuiverMutation.SimpleDesc.EvictIncCheckAxioms`.
  Proved: counted quantity + incidence-limited rule (`descendEvInc`, `descendEvL3Run_fit`, `descendEvL3_cnt_le`),
  Lemma 7.2 (`fold_large`), 7.3 (`valid_pe_anti`, `valid_imag_anti`), 7.5 (`FoldW.deficit`), 7.6(a)(b)
  (`consec_ab`), 7.6(c) (`consec_c`), chain count of Thm 7.7 (`chain_count`). NOT done: R6 (groups/segments sums for
  fold items, a mechanical copy of LEVICT3's EvictGroups/Causal/Ratio/Prop parts), R7 (L7.4, assembly of Thm 7.7
  `descendEv_inc_le`, `descendEvL3_valid`). Line counts: Defs 322, Quad 397, Large 388, Root 168, Items 274,
  Fold 237, Deficit 194, Pay 452, Consec 371, Count 165, Play 272, Win 411, CheckAxioms 30.
- 2026-12-23: read COMMON, LEVICT3/4a sections, LEVICT-PROOF §5-§8, EvictRule/Count/Pay/Groups (parts),
  Lin28 LocalPE (`pe_core` needs only v ≥ 0, v ≠ 0, Gv ≤ 0 — so Lemma 7.3 is available for δ), Affine/Roots
  (`sign_coherent_aff`, `refl_mem_aff`, `Nset`), PhaseFold `fold_endTot`. Design below.
- DONE (build, no sorry): **EvictIncDefs.lean** (321 l): `cnorm`, `IsLarge`, `foldInc`, `incN`, `selCnt3`,
  `evCnt3`(+`_eq`, `_fst`), `evLoopL3`, `Fits3`, `stepEvCnt3/L3`, `loopEvCnt3/L3`, `descendEvCnt3`(+`_fst` = LEVICT3
  counts), **`descendEvInc`** (the incidence sum I), `descendEvL3Run`, `descendEvL3`, **`descendEvL3Run_fit`**,
  **`descendEvL3_cnt_le`**. **EvictIncQuad.lean** (~395 l): `qf/bf/ax/eterm`, `qf_sos`, `qf_add_delta`,
  `adjG`, `reach_aff` (AffData ⇒ connected), `walk_cs`, `path_eterm_le`, **`path_bound`**, `bf_le` (C–S),
  `qf_sub_ge` (Minkowski), **`core_bound`**. **EvictIncLarge.lean** (~386 l): `playG_eq`, `Q_regG` (norm id),
  `qf_cast`, **`large_tot`** (Lemma 7.2 abstract: t_i > 64 m L), `InBox/BoxLe`, `boxLe_fire`, `boxLe_add`,
  `boxLe_nonpos`, `posDef_F`, `posPlay_F_le`, `exists_F_sort`, `play_carry`, **`box_norm`** (Lemma 7.6(c) bound:
  BoxLe p M ⇒ yᵀAy ≤ (m−1)(M − δᵀp)²).
- DONE (build, no sorry): **EvictIncRoot.lean** (168 l, namespace Phase): `Anti G K v` (v ≥ 0, ≠ 0,
  Σ v_i G_ij ≤ 0), `pe_anti_W/std`, `imag_anti_std`, **`valid_pe_anti`** (L7.3a), **`valid_imag_anti`**,
  `valid_imag_int_anti` (L7.3b). **EvictIncItems.lean** (~270 l): `fW1`, `fC`, `IsFold c F s A b W'` (fields
  ex/pr/ck/aff/pos/lev/large/corr/ck'), `incN_pos`, `IsFold.sel`, `lt_admCnt`, `IsFold.lt_nadm`, `IsFold.esq_succ`,
  `loopEvCnt3_eq_sum`, `stepEvCnt3_eq`, `finc`, **`FIs F s B`** (fold items (τ, α)), `mem_FIs`, `evCnt3_inc`,
  **`loopEvCnt3_le_FIs`** (incidence sum of the run ≤ Σ_{R∈FIs} finc R, B = Phi+1). **EvictIncFold.lean** (~240 l):
  `regG_nonneg`, `cnorm_coords` (cnorm = yᵀGy), `fold_aff`, **`fold_large`** (Lemma 7.2 on the run: hI : CI,
  IsFold ⇒ ∀ a ∈ fC, 64·|C|·L < W' a − fW1 a).
- DONE (build): **EvictIncDeficit.lean** (~195 l, ns Phase): `NullW c C d`, `nb`, `nb_nonneg`, `nb_one`,
  `score_add_null`, `gain_nonneg`, `keep_null`, `anti_null`, `tall_null` (31h_a < 16h(u) ⇒ (u,δ) < 4m),
  `flip_null`. **EvictIncPay.lean** (~450 l): `VdefN`, `VtN`, `pdiv_y_arithK`, `FoldW F s τ α C d`, `ebN`,
  `FoldW.transfer/at_call/other_step`, `etrace_tall_null`, `etrace_null`, `eend_null`, `payN`, `FoldW.call_facts`,
  `FoldW.col_le`, **`FoldW.deficit`** (Lemma 7.5 along the run: V(τ₁,φ₁) + Σ_{φ∈[φs,φ₁)} payN ≤ V(τ₀,φ₀) and
  V(τ₁,φ₁) > 0, for τ₁ a call on ℓ within survival, lexicographically later).
- DONE (build): **EvictIncConsec.lean** (~370 l): `fAb`, `fold_unique`, fold-item data `fK/fd/fL/fnu` (component,
  marks, level, recorded value), `fis_fold`, `fold_nullW`, `fold_score` (P = −L after the fold), `marks_unique`,
  `sum_sub_block`, `aff_not_sub`, `aff_cut`, `fis_local` (FoldW at (τ, α+1), AffData, node with mark 1,
  fnu = h(8m+L), h > 0, L > 0, ΔW_a > 64 m L on the block, block ⊆ S), **`consec_ab`** (Lemma 7.6(a),(b) on the
  run: R, R' ∈ FIs, same slot, R' later, fK R survives to R'.1, common label ⇒ fnu R' ≤ fnu R ∧ (fK R' ≠ fK R ⇒
  64 fnu R' < 9 fnu R)).
- DONE (build): **EvictIncCount.lean** (~165 l, ns EvictInc): `Step` (piece/supp/bdry), **`chain_count`**
  (abstract per-(G,i) count: N ≤ (s + Λ)(1 + c/4), Λ = log₂ν_0 − log₂ν_{N−1}, c ≥ log₂(1+8n); potential
  Ψ_k = ¼log₂(h_k L_k/ν_k)). Sharper than the note (no extra Λ/4).
- DONE (build): **EvictIncPlay.lean** (~330 l): `PlayC c W ks W'`, `PlayC.append`, `corrLoop_play`, `pdSort_play`,
  `pdEv_play`, `subPlay` (subtype PosPlay ⇒ Ctx play), **`affOp_play`** (fold via fold_endTot; fallback cannot
  continue — copied from aff_e), **`adm_play`** (sel c F s = .next s' with CI ⇒ ∃ ks, PlayC c s.W ks s'.W).
- DONE (build): **EvictIncWin.lean** (~420 l): `box_fire_ctx`, `lev_playC`, `box_playC`, `call_win`, `psiB`,
  `nodrop_col`, `surv_cols`, `blk_at`, `run_win`, `evG_qW_score`, **`consec_c`** (Lemma 7.6(c) on the run: R, R' ∈
  FIs, same slot, R' later, fK R survives to R'.1, ENoDrop ℓ R.1 R'.1, fK R' = fK R ⇒ 16·fL R' < fL R).
- So far: 13 files EvictInc*.lean, ~3650 lines, all build, no sorry. **Lemmas 7.2, 7.3, 7.5, 7.6(a)(b)(c) are
  proved on the run; the abstract chain count is proved.** Remaining: R6 (groups for fold items) and R7 (L7.4 +
  assembly of Theorem 7.7 + descendEvL3_valid + EvictIncCheckAxioms). See HANDOFF below.

## HANDOFF plan (LEVICT4b, remaining) — updated
Build: `lake build QuiverMutation.SimpleDesc.EvictIncWin` (imports all other EvictInc files except EvictIncCount,
EvictIncDefs is imported via EvictIncItems). Key interfaces for the rest:
- items `FIs F s B` (EvictIncItems), weight `finc F s R = (fK F s R).card` (fis_fold), incidence sum bound
  `loopEvCnt3_le_FIs` (B = Phi+1); per item: `fK` (block), `fd`, `fL` (level ≥ 1), `fnu = h(ξ_{α+1})(8m + L)`,
  `fis_local` (FoldW at (τ,α+1), AffData, h>0, L>0, ΔW_a > 64mL on the block, block ⊆ S).
- `consec_ab` (L7.6 a,b), `consec_c` (L7.6 c) need: same slot, lex-later, ESurv of fK R from R.1 to R'.1
  (+ ENoDrop for (c)); both with `hr : ERunOK`.
- `chain_count` (EvictIncCount, ns EvictInc): N ≤ (s + Λ)(1 + c/4).
R6 **groups for fold items** (new file EvictIncGroups.lean): generic copies of EvictGroups (elslot, ELst, eref,
 EGrp, efirst, eanchor/EFailA, eoverlap_le/sum), EvictCausal (eanchor_causal, ecausal_hyp), EvictRatio (elater, enxt,
 elam, eDl, emu, eanchor_ratio, esum_Dl, esum_lam, elast_card), EvictProp (ekap, ESeg, eseg_nodrop), EvictBfs EDd
 and the drop sum used in EvictCountTotal.eslot_sum, with `ERs F s B` → `FIs F s B` and `d.K R` → `fK F s R`.
 Needed facts per item: call at R.1 (mem_FIs), R.1 < B, block ⊆ S (fis_local), nonempty, connected (aff_cut /
 reach_aff on AffData). EWOK fields are replaced by these. Then: G1 (members of a group: later ones in the
 tracking range = ESurvR up to the reference time ≥ R'.1), anchors with h_ℓ(s_G) ≤ 2^{μ_G} h_a (eanchor_ratio),
 Σ_G D_G ≤ (n−1)log₂h_ℓ(0) per slot, Σ λ ≤ A(0) ≤ nZ, segment count per group ≤ EDd + 1 with Σ EDd bounded by drops
 (edrops_le, 22(n−1)Z per slot) — exactly the LEVICT3 sums, so reuse their final numeric combination pattern
 (EvictCountTotal.eslot_sum/ers_bound).
R7 **assembly**: L7.4: anchor a of R (a ∈ fK R by eanchor_mem; x_a constant on [R.1, t_G]):
 64·m·L·h_a < ΔW_a·h_a ≤ ht(W1) − ht(W') < ht(W1) ≤ H = h_ℓ(R.1) ≤ h_ℓ(s_G) ≤ 2^{μ_G} h_a ⇒ L < 2^{μ_G}/64.
 Per (G, i): members of G containing i sorted by ekey; kinds: supp if fK changes, bdry if ekap changes, piece
 otherwise; hypotheses of chain_count from consec_ab/consec_c (ESurv from group membership; ENoDrop from same ekap
 via eseg_nodrop), ν_0 ≤ h_ℓ(s_G)(8n + 2^{μ_G}/64), ν_{N−1} ≥ 9h' > 9·(31/32)h_ℓ(t_G); Λ ≤ D_G + μ_G + b.
 Sum over i (≤ n) and groups: I ≤ n·Σ_G (s_G + Λ_G)(7+b)/4 with Σ s_G ≤ 67n²Z, ΣΛ ≤ (50+45b)n²Z ⇒
 I ≤ ¼(869+477b+45b²)n³Z ≤ 348b²n³Z. Headline `descendEv_inc_le` (hyps as descendEv_counts_le), then
 `descendEvL3_valid` (Ne = 2^25n³Z, Na = 2^28n³Z, Ni = 4096b²n³Z; via descendEvL3Run_fit, descendEvCnt3_fst,
 descendEv_counts_le) and EvictIncCheckAxioms.lean (#print axioms of descendEvL3_cnt_le, descendEvL3Run_fit,
 fold_large, consec_ab, consec_c, chain_count, descendEv_inc_le, descendEvL3_valid).

## Log (LEVICT4b)
- 2026-12-23: design switched to model-free coordinates (cnorm = p_Fᵀ G_FF⁻¹ p_F with PHASE's node1; all affine
  types counted). Files built in order Defs → Quad → Large → Root → Items → Fold → Deficit → Pay → Consec → Count →
  Play → Win → CheckAxioms. Note for successor: in proofs about fold items, avoid `set c := ectxAt …` before
  unfolding fK/fd (atoms then differ for omega/rw); use `change` to align `fC …`/`fK` forms.
- 2026-12-23: journal moved to this file (LEVICT4b.md) per coordinator; LEVICT.md no longer edited. Note: my
  earlier journal updates to LEVICT.md were python read-modify-write of the whole file, which can clobber concurrent
  edits by other agents — possibly the cause of the lost LEVICT4c/4d sections. From now on only in-place Edit here.

# LEVICT4b2 (successor; started 2026-12-23)

## Goal
Finish LEVICT4b per HANDOFF: R6 (groups/segments for fold items), R7 (L7.4, `descendEv_inc_le`,
`descendEvL3_valid`), headlines in EvictIncCheckAxioms.lean.

## Current state
- 2026-12-23 **LEVICT4b DONE (LEVICT4b2).** All 16 EvictInc*.lean files build (4932 lines; new: EvictIncGroups 533,
  EvictIncChain 378, EvictIncTotal 323; edited: EvictIncCount 165 (hhm only at piece steps), EvictIncCheckAxioms 47).
  No sorry/admit/axiom/native_decide. Build: `lake build QuiverMutation.SimpleDesc.EvictIncCheckAxioms`; every
  headline prints [propext, Classical.choice, Quot.sound]. Headlines (EvictIncTotal):
  `descendEv_inc_le` (hyps of descendEv_counts_le ⇒ descendEvInc F U h₀ fuel ≤ 348 * incB n ^ 2 * n ^ 3 * Z),
  `descendEv_inc_le_exact` (4·I ≤ (826 + 440b + 46b²)n³Z; note's form is 869 + 477b + 45b²; ours is smaller for
  b ≤ 38, the b² coefficient is 46 because #groups ≤ B ≤ 46n²Z), `descendEvL3_valid` (budgets 2^25n³Z, 2^28n³Z,
  4096 b²n³Z: descendEvL3Run = (descendEv, descendEvCnt3) and descendEvL3 = descendEv), `incB n = Nat.clog 2 (2n)`.
- 2026-12-23: read COMMON, LEVICT4b journal, LEVICT-PROOF §5, §7, §8.3, LEVICT.md#LEVICT3, EvictGroups/Ratio/
  CountTotal (full), Prop/Bfs/Causal (parts). Plan below. Next: EvictIncGroups.lean.

## Plan (LEVICT4b2)
1. **EvictIncGroups.lean** — *generic* copy of EvictGroups/Ratio/Prop/Bfs-EDd with items `I : Finset (ℕ×ℕ)` and
   tracked sets `K : ℕ×ℕ → Finset (Fin n)` as parameters (prefix `g`: gLst, gref, gGrp, gfirst, ganchor, glater,
   gnxt, glam, gDl, gmu, gkap, gDd), hypothesis `GOK F s B I K` (R.1 < B, call, R.2 < F.adm*n, K R nonempty,
   K R ⊆ S). Theorems: goverlap_le/sum, ganchor_ratio, gsum_Dl, gsum_lam, glast_card, gseg_nodrop, gkap_mono,
   gkap_le, gsum_Dd (≤ (n−1)22Z per slot). Reuses generic EApot/eanchor_causal/edrops_le/bin22_lt_Z.
2. **EvictIncCount.lean** edit: `chain_count` hhm only for piece steps (only use).
3. **EvictIncTotal.lean** — instantiate I = FIs F s B, K = fK F s (GOK from mem_FIs/fis_local); heights
   antitone under ENoDrop (ht in call via ewsq_mono; across calls via nodrop_col + hanti); L7.4
   (64|K|L·h_a < ΔW_a h_a ≤ H ≤ h_ℓ(s) ≤ 2^μ h_a); per (t,i) chain via `orderEmbOfFin` on ekey-image,
   kinds supp/bdry/piece; ν ≤ h_ℓ(s)(8n+2^μ/64), ν > (279/32)h_ℓ(t) ⇒ Λ ≤ D+μ+b; sums ⇒
   I ≤ ¼(812+438b+46b²)n³Z ≤ 324b²n³Z ≤ 348b²n³Z (b = Nat.clog 2 (2n), #groups ≤ B ≤ 46n²Z).
   Then descendEv_inc_le, descendEvL3_valid, CheckAxioms.

## Log (LEVICT4b2)
- 2026-12-23: **EvictIncGroups.lean** (533 l) builds: GOK, gSurv, gLst, gref, gGrp, gtransfer, ganchor(_mem,_fail),
  gfirst(_spec,_le), goverlap_le/sum, glater/gnxt/glam/gDl/gmu (+nonneg), ganchor_ratio, gsum_Dl, gsum_lam,
  glast_card, gkap, gDd, gseg_nodrop, gkap_mono, gkap_le, gsum_Dd. Note gnxt default is 0 (unused).
- chain_count (EvictIncCount) now needs `hhm` only at piece steps (builds).
- **EvictIncChain.lean** (~195 l) builds: `fht`, `fis_gok`, `ht_anti_W`, `ht_le_H`, `fht_anti` (heights under
  ENoDrop), **`fnu_upper`** (L7.4: 64|J|L < 2^μ_t and ν ≤ h_ℓ(s_t)(8n + 2^μ/64)), `fnu_lower` (279 h_ℓ(t) < 32ν).
  Next: per-(t,i) chain count (orderEmbOfFin on ekey image) in EvictIncChain, then EvictIncTotal (sums, headline).
- EvictIncChain.lean (~375 l) builds with `exists_sorted` and **`grp_label_count`** (members of group t containing
  i ≤ (gDd t + 1 + gDl t + gmu t + b)(1 + (b+3)/4), any b with 2n ≤ 2^b). Lesson: `positivity` on `set` vars
  whose bodies mention `etraj` timed out (whnf) — use explicit mul_pos. Next: EvictIncTotal.lean.
- **EvictIncTotal.lean** (~323 l) builds: gsum_split, gslot_bound (generic per-slot sum ≤ (2+b)#T + 26nZ),
  fis_inc_le, incB (= Nat.clog 2 (2n)), incB_spec, incB_pos, loopEvCnt3_zero_dim, **descendEv_inc_le_exact**
  (4I ≤ (826+440b+46b²)n³Z), **descendEv_inc_le** (I ≤ 348 b² n³ Z), **descendEvL3_valid**. Next: CheckAxioms.
- EvictIncCheckAxioms.lean now imports EvictIncTotal; 29 #print axioms, all [propext, Classical.choice, Quot.sound].
  Lint warnings in new files fixed. DONE.

