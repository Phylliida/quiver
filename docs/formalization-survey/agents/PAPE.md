# PAPE journal — Remark 8.4 (rem:cost) entry/contact bounds

## Goal
Formalize the mathematical content of Remark 8.4 of the paper (draft 4):
- `rem_8_4`: in the good run of Thm 6.3 (frame (E′,L′) of its proof), every vector v of Algorithm 5.2 has
  L′v a positive real root of E′ of height ≤ |w_j| ≤ 3𝓗^{4n+6}; entries ≤ 3n𝓗^{4n+6}; contacts O(Z) bits explicit.
- optional `rem_8_4_elem`: under (H) with frame (E,L): contact ≤ 2 h_x h_y, entries ≤ n! h̄ⁿ.
- `Paper/Remark84/{Index,CheckAxioms}.lean`; update `Paper/Main/{Index,CheckAxioms}.lean`.

## Current state
DONE (2026-12-18). All files build; `#print axioms` = [propext, Classical.choice, Quot.sound] for every headline.
Build: `lake build QuiverMutation.Paper.Remark84.CheckAxioms QuiverMutation.Paper.Main.CheckAxioms`.
Files: `Paper/Heights/Thm63Frame.lean` (425), `Paper/Remark84/{Core 167, Rem84 235, Elem 130, Index 37,
CheckAxioms 12}.lean`; edits to `Paper/Main/{Index,CheckAxioms}.lean` (import Remark84.Index, §8.3 entries).
Scratch files in `lean/old/Remark84/` (outside build glob).
Notes for coordinator: (1) paper's 3n𝓗^{4n+6} is correct but loose (argument gives 3𝓗^{4n+6}:
`rem_8_4_entry_sharp`); (2) for σ = sgn κ = -1 the literal L′ = F⁻¹L of the proof gives L′v a NEGATIVE root;
the remark holds for the frame (E′, σL′) (= §5.3 normalization w = ψL), which is what `rem_8_4` states.
(3) `hypH_of_free_frame` copies PAPC's proof and needs `set_option maxHeartbeats 400000`.

## Math notes
- Paper's argument: r = L'v ≥ 0 real root, ψ(r) = h(v) ≤ hbar(w_j) ≤ 3𝓗^{4n+6}; ψ_i ≥ 𝓗^{2n+3} ⇒ Σr_i ≤ 3𝓗^{2n+3};
  |L'⁻¹| ≤ 𝓗^{2n+3} ⇒ |v_k| ≤ 𝓗^{2n+3}·Σr_i ≤ 3𝓗^{4n+6}. So the paper's 3n𝓗^{4n+6} is correct but loose by n
  (sum, not max, of r). Not wrong ⇒ no message needed; prove paper constant, note sharp one.
- In Lean proof of thm 6.3: L'⁻¹ = L⁻¹P, entries V ℓ (τ a), |V| ≤ D·R·D = 2D²𝓗^{2n+2}; 2D² ≤ (nD)² ≤ 𝓗 ⇒ ≤ 𝓗^{2n+3}.
  ψ_a = 𝓜p + err, 𝓜p ≥ 𝓗^{2n+4}, |err| ≤ n·DRD = 2nD²𝓗^{2n+2} ≤ 𝓗^{2n+3} ⇒ ψ ≥ 𝓗^{2n+4}-𝓗^{2n+3} ≥ 𝓗^{2n+3}.
- Sign: w_j = σψL'. Normalize L'' = σL' (frame (E', -L') ok: IsRealRoot.neg), so w_j = ψL'' (paper "may assume w=ψL").
- Contacts: c = (L''v, L''v')_{E'}, |E'| ≤ D (simpleBasis_arrows_le_D) ⇒ |c| ≤ 2D(Σr)(Σr') ≤ 2D(3𝓗^{2n+3})².
  Bits: Z = 2+(4n+6)K (K = 2n²(n+1)(size n+size β+2), 𝓗 ≤ 2^K); entries ≤ Z+size n ≤ 2Z; contacts ≤ Z+K+3 ≤ 2Z.
- Candidates: under (H) crossing_ok ⇒ crossCand is the next state, hence reached.
- Elementary: ψ = wL⁻¹ integer ⇒ ψ_i ≥ 1; c = Σ r_i G_ik r'_k ≤ 2Σ r_i r'_i ≤ 2 h h'. Entries: Cramer
  det L·v_k = det(L.updateCol k r), all entries ≤ h̄ (cols of L: sign-coherent, Σ|L_iℓ| ≤ |w_ℓ|; r_i ≤ h ≤ h̄),
  Matrix.det_le ⇒ ≤ n!h̄ⁿ.

## Plan
1. `Paper/Heights/Thm63Frame.lean`: `hypH_of_free_frame`, `thm_6_3_frame` (∃ j, frame E' L', ψ ≥ 𝓗^{2n+3},
   w_j = ψL', |L'⁻¹| ≤ 𝓗^{2n+3}, |E'| ≤ D).
2. `Paper/Remark84/Core.lean`: generic run lemmas under positive frame (roots, heights ≤ hbar, candidates reached,
   Σr ≤ hbar/m, entry ≤ Λ·Σr, contact bounds).
3. `Paper/Remark84/Rem84.lean`: `rem_8_4` (+ bits). `Paper/Remark84/Elem.lean`: `rem_8_4_elem`.
4. Index/CheckAxioms; Main Index/CheckAxioms edits.

## Log
- 2026-12-18: read COMMON, blueprint, paper (rem:cost, §6.3, appendix proof Thm 6.3), Lean Thm63Main/Final,
  Descent Defs/Complete/Thm58.
- 2026-12-18: `Paper/Heights/Thm63Frame.lean` builds (`hypH_of_free_frame`, `thm_6_3_frame`, `isFrame_neg_L`,
  `two_n_D_sq_le`). Copy of PAPC's proof needs `set_option maxHeartbeats 400000` (300000 suffices; the copied
  proof was near the 200000 budget). Next: Remark84/Core.lean.
- 2026-12-18: `Paper/Remark84/Core.lean` builds (hypH_pos, mul_sum_le_ev, abs_entry_le_of_inv, abs_pair_le,
  pair_le_two_sum, sum_mul_le_sum_mul_sum, abs_entry_le_cramer, run_valid, cand_reached). Next: Rem84.lean
  (`Z63`, size lemmas, `rem_8_4`), then Elem.lean.
- 2026-12-18: `Remark84/Rem84.lean` (Z63, size lemmas, rsum_le, entry_le, con_le, `rem_8_4`,
  `rem_8_4_entry_sharp`) and `Remark84/Elem.lean` (psi_eq_int, one_le_psi, col_sum_le, rsum_le_ht,
  `rem_8_4_elem_frame`, `rem_8_4_elem`) build. Next: Index/CheckAxioms, Main edits, axiom check, warnings cleanup.
- 2026-12-18: Index/CheckAxioms for Remark84; Main/Index (import + §8.3 entries; cost claims stay PENDING) and
  Main/CheckAxioms (4 new lines) edited; renamed generic Rem84 lemmas with `rem84_` prefix (collision safety).
  Full check build OK. Task complete.
