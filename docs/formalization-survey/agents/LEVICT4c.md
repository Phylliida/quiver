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

## Log

## Log (LEVICT4b)
- 2026-12-23: design switched to model-free coordinates (cnorm = p_Fᵀ G_FF⁻¹ p_F with PHASE's node1; all affine
  types counted). Files built in order Defs → Quad → Large → Root → Items → Fold → Deficit → Pay → Consec → Count →
  Play → Win → CheckAxioms. Note for successor: in proofs about fold items, avoid `set c := ectxAt …` before
  unfolding fK/fd (atoms then differ for omega/rw); use `change` to align `fC …`/`fK` forms.

