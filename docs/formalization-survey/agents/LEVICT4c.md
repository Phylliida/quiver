# LEVICT4c (step-5 oracle: sorts of actual blocks with costs; started 2026-12-23)

(Section re-written 2026-12-23 after the file was overwritten by a concurrent writer; earlier text lost.)

## Goal (coordinator)
Package step 5 of LEVICT (`LEVICT-PROOF.md` §6, §8.1, Lemma 8.1) as a costed oracle on actual blocks for LEVICT4d:
identification of blocks with the models A/D/Ã/D̃ (walk + transport of item 4), D coordinates in O(m), merge sort
O(m log 2m) for affine folds, oracle `sortBlockC` with value = sortJ before its height check and cost O(m) (PD) /
O(m log 2m) (affine). Files: `lean/QuiverMutation/SimpleDesc/EvictSort5*.lean` only.

## Interface (agreed with coordinator, amendments A6 + hY + frame hyps), namespace `QuiverMutation.SimpleDesc.EvictSort5`
- `bulkJ c F C b W : Option (Vec n)` (sortJ before the check), `sortJ_eq_bulk` (Defs).
- `BlkOK c C W Cl nb pv` (nodup, mem, nbr, nbNodup, pv) (Defs).
- `sortBlockC (c) (F) (C) (b W) (Cl) (nb) (pv) (hY : ℤ) : Costed (Option (Vec n))` (Oracle).
- `sortBlockC_val` (hU, hFr : FInv U h₀ c.E c.h Mt, hcp : choosePair …, hgi : GI c A b, hj : j ∈ A,
  hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv, hhY : hY = c.ht W, hF : 4n² < F.pd ∧ 96n² < F.corr) :
  `(sortBlockC c F (Phase.comp c.G A j) b W Cl nb pv hY).val = bulkJ c F (Phase.comp c.G A j) b W`. **PROVED.**
- Promised (not yet proved): `sortBlockC_cost` (H) ≤ sort5K·(m(log₂ m + 1) + 1); `sortBlockC_cost_pd` (H, PD,
  #pos ≤ 4) ≤ sort5K·(m + 1).

## Current state
Files (all build, no sorry; `lake build QuiverMutation.SimpleDesc.EvictSort5CheckAxioms`; axioms clean):
- Defs: bulkJ, sortJ_eq_bulk, BlkOK, msortC (+perm/sorted/ofFn, msortC_cost ≤ 2r(log₂ r + 1)).
- Verify: *_comp transport lemmas, endTot_transport, VChk, NbOK, MnbOK, vchk_sound, vEquiv, endTot_of_vchk.
- Corr: Phase.fold_corr_bound_card (copy of fold_corr_bound with 96|C|²).
- Gen: leastPos (+ eq_find?), corrL (local corrLoop) + corrL_val, corrLoop_pd_some, corrLoop_fold_some.
- Model: walks (pathW, walkA/D/At/Dt, finishFork), tryModelC + tryModelC_some, model neighbour lists + _ok,
  lev_of_vchk, specA/D/At/Dt.
- Coord: costed totals totAC/totDC/totAtC/totDtC + _val; sortSelC (desc ≤ 4 ? run merge : msort); lamD_list_eq (D
  coordinates by running differences).
- Local: gbL, delL, foldTLC, addP, reflWL with equality lemmas.
- Oracle: pdModelsC/affModelsC (+_some), sortBlockC, **sortBlockC_val**.
- Deg: deg_le_four (PHASE Lemma 2.6), blk_deg_le_four.
- CheckAxioms: all [propext, Classical.choice, Quot.sound].

## HANDOFF (remaining = costs)
1. EvictSort5Cost.lean: per-piece cost lemmas (pathW length ≤ fuel; tryModelC ≤ 12|L|+12+tot; sortSelC via
   sortRunsC_cost/msortC_cost; stepDC_cost; corrL k ≤ k(|Cl|+13) with degrees ≤ 4; foldTLC ≤ 3m³+…; gsolveC
   cost_gsolveC_le), crude bound ≤ K₀(m+1)³ under H, refined bounds under an explicit identification hypothesis
   (m ≤ 9 or the model branch returns some) until completeness is proved — report it, don't hide it.
2. Completeness (m ≥ 10 ⇒ walks pass VChk): PD via AffClass `isDynOrient_of_posDef` (A_m/D_m), affine via
   `affine_of_psd`/`affB_classify` (Ã/D̃); pathW follows the unique unvisited neighbour; marks = δ∘σ.
Lean tips: inside namespace EvictSort5 write `Phase.comp`; simp with ∀-hyps rewrites conclusions — use
`rw [if_pos h]`, `if_pos (decide_eq_true h)`; omega: state fuel facts with the `set` variable `C`.

- EvictSort5Cost.lean (builds): pathW/walk lengths (≤ m+4), finishFork_length, tryModelC_cost, sortSelC_cost(_small),
  suffix_length, totAC_cost(_small), lamD_list_length, totDC_cost(_small), totAtC_cost, totDtC_cost, corrL_cost
  (≤ k(|Cl|+13) with degrees ≤ 4), delL_length, foldTLC_cost (≤ 3m³+4m²+13m+13).
- NEXT: EvictSort5Bound.lean: master case analysis of sortBlockC cost (Cl = d₀ :: rest), pdModelsC/affModelsC cost
  (tryModelC_cost' restricted to passing candidates for the #pos ≤ 4 case), crude bound K0·(m+1)³ (K0 = 2000),
  IdOK predicate (m ≤ 9 ∨ model branch returns some) and refined bounds; then completeness.

- 2026-12-23 COSTS DONE modulo identification: EvictSort5Bound.lean (nlg, TB, tot*_le, tryModelC_cost',
  pd/affModelsC_cost, pos_comp_le, pdModelsC_cost_small, GP, GA, sum_nb_le, sortBlockC_cost_master,
  **sortBlockC_cost_branch** (only the taken branch charged), IdOK, sort5K = 400000, TB/GP/GA_le_nine, nlg_two_le,
  **sortBlockC_cost_of**, **sortBlockC_cost_pd_of**); EvictSort5Final.lean (blk_length, gbtest_eq,
  **sortBlockC_cost** (CtxOK, GI, j ∈ A, BlkOK, IdOK ⇒ ≤ sort5K·(m(log₂m+1)+1)), **sortBlockC_cost_pd** (+ PD,
  #pos ≤ 4 ⇒ ≤ sort5K·(m+1))). CheckAxioms: all 19 headlines [propext, Classical.choice, Quot.sound] (one only
  [propext, Quot.sound]). Total 14 files.

## HANDOFF (2026-12-23, final for LEVICT4c) — the only open item: prove `IdOK` under the run hypotheses
Goal: `theorem idOK_of_run (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv)
  : IdOK c (Phase.comp c.G A j) b Cl nb pv` (then the cost headlines become unconditional; for the affine part the
level hypothesis inside IdOK is available). Plan:
1. Classification input: PD component (¬ all gb = 0, `pd_of_GI`) ⇒ via AffClass `isDynOrient_of_posDef` on a skew
   quiver B with cartan B = G_C (AffClass `blockQ G J` used in `affB_classify`, Bound.lean) ⇒ for m ≥ 10 the graph
   is the path A_m or the fork D_m (DynkinFamily quivers FPSTData.dynA/dynD; E has ≤ 8 nodes). Affine component ⇒
   `AffClass.affB_classify` ⇒ for m ≥ 10 cycle (Ã, `CKFin.cycQ`) or D̃ (`AffFamily.dt`), marks = δ∘σ.
2. Walk lemmas: on a graph isomorphic to a path, `pathW nb m s s` from a leaf `s` lists the path in order (induction:
   the next node is the unique neighbour ≠ prev; nb lists are exact by BlkOK.nbr); cycle from any node; D: from the
   far leaf (the unique leaf whose neighbour has degree 2, m ≥ 5) then `finishFork`; D̃ via walkDt.
3. Show VChk passes for π i = L[idx i], pos = idxOf?: card, pos∘π = some, diagonal 2, degrees = model degrees, listed
   neighbours are model neighbours with G entries −1 (model grams: gram_A, gram_D', gram_At_*, gram_Dt_none_some);
   affine marks check: b(π i) = dX i (radical = ℤδ (affine_of_psd) and d has entry 1 ⇒ d = δ).
Estimated 600–900 lines. Everything else (value theorem, costs given IdOK) is done.

## Log

## Log (LEVICT4b)
- 2026-12-23: design switched to model-free coordinates (cnorm = p_Fᵀ G_FF⁻¹ p_F with PHASE's node1; all affine
  types counted). Files built in order Defs → Quad → Large → Root → Items → Fold → Deficit → Pay → Consec → Count →
  Play → Win → CheckAxioms. Note for successor: in proofs about fold items, avoid `set c := ectxAt …` before
  unfolding fK/fd (atoms then differ for omega/rw); use `change` to align `fC …`/`fK` forms.

