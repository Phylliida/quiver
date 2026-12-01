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
- I1/I3 plan (found existing infrastructure!): AccelRoots.lean (namespace QuiverMutation.Accel, section vars
  (hB : IsSkew B) {φ} {w0} (hw0 : IsW (cartan B) w0) (hP : PosSys B φ = WPos B w0)) has `chain α y x`
  (f0 = y, f1 = x, f(k+2) = α f(k+1) − f k), `useq`, `chain_props` (real roots, pairing α), `chain_not_allpos`
  (the two chains through a positive pair cannot both stay in P — replaces Dyer), `f2_bound` (= log 28 §1 sign
  reversal, h(αx − y) ≤ h(y)/4, no dominance needed), `heights_ne`.
  * I1 (dominance in heights, μ_α h(x) ≤ h(y)): discrete proof — if μ c₁ > c₀ for heights c_k of chain α y x then
    c_{k+1} > μ⁻¹ c_k > 0 for all k (c_{k+2} = α c_{k+1} − c_k > (α − μ)c_{k+1} = μ⁻¹c_{k+1}), so chain α y x ⊆ P;
    chain α x y ⊆ P anyway (heights increase); contradiction with chain_not_allpos.
  * I3: chain α v u (k+1) = useq(k+1)•u − useq k•v; eventually ∉ P, then −(·) ∈ P with heights ≥ some g>0
    increasing; useq(k+1)/useq k → μ (E_k = useq(k+1) − μ useq k = μ^{-k}); apply limit_pairing_nonpos with the
    PE bound (I2) for z = z_K.
  * I2 survey: Axioms/Dyer.lean (no axioms; canonical simple systems for bases, `dyer_simple_system`), NoStuck
    `posSys_inv_finite`; no imaginary-cone theory in Lean ("imaginary" only in comments). Estimate below.
- Lin28/LocalDihedral.lean builds (closure 42 modules, --strict clean): useq_ge, muP_pos, useq_err
  (useq(k+1) − μ useq k = μ^{-k}), useq_ratio (→ μ), chain_eq_useq, dominance_height (I1), imaginary_direction
  (I3, from the PE bound for z). Hypotheses are the Accel framework's standing ones (IsSkew B, target chamber
  hw0/hP, Generic B φ for I3). Root import switched to Lin28.LocalDihedral; Axioms5 +3; part 5: 90 reports, 0 problems.
- Remaining: I2 (PE bound, imaginary-cone form h(s_ρ z_K) > 0) — survey: no imaginary-cone theory in Lean;
  Axioms/Dyer.lean has canonical simple systems only for bases (dyer_simple_system); NoStuck.posSys_inv_finite.

### I2 elementary route (proposed; not started) — estimate 300–400 lines
Goal (our use): K ⊆ P obtuse, linearly independent (part of a state basis), Gram G (GCM), witness v ≥ 1 with
Gv ≤ −1; z_K = Σ v_i σ_i. For every ρ ∈ P: h(s_ρ z_K) > 0, i.e. ⟨ρ, z_K⟩ h(ρ) < h(z_K) (hypothesis hPE of
`imaginary_direction`; for §3 take ρ = y with h(y) ≥ max_K h to get P_K(y) < Σ v_i ≤ 2310).
1. Abstract lemma (★) for a symmetric GCM G on Fin r (write G = cartan B_K): if μ : ℝ-functional on ℤ^r is generic on
   IsRealRoot G and I(μ) = {α real root of G, α ≥ 0, μ α < 0} is finite, and v ≥ 0, v ≠ 0, Gv ≤ −1 (or ≤ 0 with
   connected support — not needed), then μ(v) > 0.
   Proof by induction on |I(μ)|: if I(μ) = ∅ all simple roots are μ-positive, so μ(v) > 0. Otherwise some simple α_i
   has μ(α_i) < 0; μ' = μ∘s_i has I(μ') = s_i(I(μ) ∖ {α_i}) (s_i permutes positive real roots ≠ α_i: such β has a
   positive coordinate j ≠ i, kept by s_i, then sign coherence `Kac.realRoot_sign`), so |I(μ')| = |I(μ)| − 1; and
   μ(v) = μ'(s_i v) = μ'(v) + |(Gv)_i|·(−μ(α_i)) > μ'(v) > 0 (same v!).
2. Transfer: L : ℤ^K → ℤⁿ, α_i ↦ σ_i, is injective (K independent), preserves forms, intertwines reflections, so it
   maps real roots of G to real roots, and positive ones to nonneg combinations of K ⊆ P, hence into P (h > 0).
   With μ = h ∘ s_ρ ∘ L: genericity from genericity of h; I(μ) injects into {β ∈ P : s_ρ β ∉ P}, finite by
   `NoStuck.posSys_inv_finite` (needs the target chamber hw0/hP and IsW s_ρ = `IsRealRoot.reflMat_isW`).
3. Conclude h(s_ρ z_K) = μ(v) > 0, i.e. h(z_K) − ⟨ρ,z_K⟩h(ρ) > 0.
Existing Lean: Kac.realRoot_sign (sign coherence for IsCartanLike with nonpositive off-diagonal), IsRealRoot.reflMat_isW,
posSys_inv_finite, Axioms/Dyer.lean (bases only), no imaginary cone. The Dyer/imaginary-cone route would be
1500–3000 lines; the route above avoids it.

## I2 agent (2026-11-30)
- Task: formalize I2 (PE bound, h(g z_K) > 0) in new Lin28/LocalPE.lean, then Lin28/LocalWired.lean with the local
  lemmas' I1–I3 hypotheses discharged. Own only Lin28/LocalPE.lean, Lin28/LocalWired.lean (+ new Local*.lean).
- Read blueprint, journal, LocalDihedral/Local/LocalHeights, log 28 §3, §5.2–5.4, Functional.lean (`tits`,
  `invSet_precomp`, `posSys_eq_of_invSet_empty`, `generic_precomp`), NoStuck.posSys_inv_finite, Weyl.lean.
- Plan / simplifications vs. the route:
  * Abstract lemma reuses Functional.lean's InvSet machinery by writing the Gram matrix G' as `cartan B'` with the
    skew `B' = skewOf G'` (any symmetric GCM is `cartan` of a skew matrix); induction exactly as in `tits`.
    Needs only `G'v ≤ 0`, `v ≥ 0`, `v ≠ 0` (so `K` nonempty is required: for `K = ∅` the bound `0 < 0` fails).
  * L injectivity / linear independence of K NOT needed: InvSet(μ∘L) ⊆ {α ≥ 0 : L α ∈ F}, F finite
    (posSys_inv_finite), and α ≥ 0 with h(Lα) ≤ C lies in a box (h(σ_i) > 0).
  * Statement generalized from s_ρ to any g ∈ W: h(g z_K) > 0. Genericity derived from the chamber (hP).
- Lin28/LocalPE.lean compiles clean (no warnings): generic_of_chamber, ev_pos_of_antidominant (abstract lemma),
  skewOf/skewOf_isSkew/cartan_skewOf, comb/gram (transfer), comb_isRealRoot, pe_core (Fin r, any g ∈ W),
  zK, pairs, PK_pairs, ev_zK, pe_bound_W, pe_bound (I2), PK_lt_of_tall (§3: P_K(y) < 2310).
- Next: Lin28/LocalWired.lean — PatRoots (pattern realized by roots), PK_lt_wired, phase_reset_contraction_wired,
  imaginary_direction_wired (PK form), sign_reversal_height_wired, same_bin_pairing_wired (I1),
  FK_sign_reversal_wired (I3 with q = p²−2), FK_compression_short_wired (I3 with q = 2).
- Lin28/LocalWired.lean compiles clean (first try after instance cleanup). Next: rebuild via lake, root import
  (QuiverMutation.lean: + Lin28.LocalWired), Axioms5 lines, check_axioms.sh, check_closure --strict, commit.
- Verified: `lake build QuiverMutation` OK (root imports Lin28.LocalWired); check_axioms.sh all parts OK
  (part 5: 103 reports, 0 problems; +13 lines); check_closure --strict Lin28.LocalWired: 44 modules, forbidden [].
- I2 is DONE; no Local/LocalHeights/LocalDihedral edits were needed. Committing LocalPE, LocalWired, root import,
  Axioms5 lines, this journal section.
