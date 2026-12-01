# Lin28 (prover log 28, linear accelerated descent bound) — journal (local layer, helper 2)

## 2026-11-30 start
- Task: blueprint docs/lean-ug/LIN28-BLUEPRINT.md first (commit early, message main), then Lin28/Local*.lean
  (log 28 §1, §3, §4, §5.1–5.4). Other agent: Lin28/Causal, Strategy, Count, Final.
- Reading order: prover-logs-28.txt, PROVER-PROMPT-DESCENT-V12.md (§2, §3, §6), prover-logs-27.txt, Lean infra
  (UGPattern, UGRel, AccelReduce*, AccelPoly, AccelUG).
- Read log 28 §1–§9, V12 §1–§2.4, §6.10, §6.17, §6.18. Log 27 does not contain the P_K monotonicity statement
  (it is elementary: firing at σ ∉ K obtuse to K changes P_K by −a⟨σ,z_K⟩ ≥ 0; at σ_j ∈ K by ≥ a).
- Lean survey: UGCharge (fire, L = P_K, Witness, L_fire_ge, L_fire_ge_add, Play, Dn), UGRel (Step/Run),
  UGPattern.pattern_lemma, Accel.St/Valid (DInv states), Accel.macroNew (Euclidean macro-move), AccelReduce (affM).
  NOT in Lean: V12 §6.18 dominance lemma (y ≥ μ_p x in target coords), V12 §6.10 Lemma PE(i), the dihedral
  rescaled-limit fact of log 28 §5.2. Local layer will take their conclusions as explicit inputs.
- Citation note: log 28 §3 applies PE(i) with λ = h∘s_y, but members σ_i of K with ⟨y,σ_i⟩ > 0 are λ-negative,
  so V12's PE(i) hypothesis "all σ positive at the current frame" fails as stated; the conclusion holds via the
  imaginary-cone form (z_K antidominant for W_K, so s_y z_K is in the imaginary cone, h > 0 there).
- Blueprint committed (6fb5467), main messaged. Now writing Lin28/Local.lean (KRun, PK monotonicity, reset
  contraction, amp_le_neighbors, amplitude_propagation) and Lin28/LocalHeights.lean (§1, §5.2 analytic, §5.3,
  §5.4). Simplification: P_end ≥ −2310·T (|K| ≤ 10, v ≤ 231, last amplitude ≤ T) instead of −231T; contraction
  factor 1 + 1/9240 still gives ≥ 1/7200 (log(1+1/9240) ≥ 1/9241 > log 2/7200).
- Lin28/Local.lean builds: PatOK, PK, defK, FK, KRun, ampK, exists_last/first, PK_sub_smul, PK_step, PK_run (§5.1),
  pair_fire_self, pair_step_ge, pair_mono, pair_ge_last, logb_ratio_ge, reset_contraction, phase_reset_contraction
  (§3), amp_le_neighbors, PropData, amplitude_propagation, defK_after_central, FK_after_central (§4).
  Note coordinator's labels: I1 = dominance, I2 = PE (imaginary-cone form), I3 = dihedral limit (my blueprint used
  I1 = PE, I2 = dominance; to be harmonized in the blueprint).
- Lin28/LocalHeights.lean builds: muP, muP_ge, muP_mul, sign_reversal_height, same_bin_pairing, within_bin_halving,
  compression_height (§1), limit_pairing_nonpos (§5.2 analytic), defK_anti, FK_anti, FK_sign_reversal (§5.3),
  FK_compression_short, defK_mul_le, FK_compression_tall (§5.4). Closure 3 modules. Root imports
  Lin28.LocalHeights; Axioms5 +14 lines; part 5: 87 reports, 0 problems.
- Next (coordinator order): I1 dominance and I3 dihedral rescaled limit; then survey Lean for I2 (imaginary cone /
  reflection subgroups) and estimate.
