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
