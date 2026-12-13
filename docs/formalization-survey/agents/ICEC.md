# ICEC journal

## Goal
Formalize ICE.md (orbit/): effective P ↦ B(P) (one forbidden index f, all others mutable,
arbitrary target) with labelled ice orbit Turing-equivalent to WP(P); then Σ⁰₃ corollary.
Phase 1: self-contained proof `docs/mutation-equivalence/orbit/ICEC-PROOF.md`, status msg to main.
Phase 2: Lean in `lean/QuiverMutation/IceComp/`, `CheckAxioms.lean`.

## Current state
2026-12-12: PHASE 1 DONE. `docs/mutation-equivalence/orbit/ICEC-PROOF.md` (515 lines, §§0-10) complete;
`check_icec.py` Parts A-E pass (Part B now checks (c1)-(c7) exactly as in the doc, L = 2e18(V+1)).
Status message sent to main. Phase 2 in progress: 939 Lean lines build, axioms clean (see HANDOFF below).

## Plan
Phase 2 module plan in ICEC-PROOF.md §10 (Defs, Block, Gram, Eval, Tree, Escape, Compress, Refl, Amalgam,
Ext, Oracle, Main; ~12k lines). Lower bound first (needs all but growth/(I4)/search bound/WP(J) algorithm).

## Log
- Read Lean context: `Tang/IceSlice.lean` defines `IceReach f B C` (reuse). CEFam: `chiP`, `Sigma3`,
  `Sigma3Complete`, `reducible_one_query`. Tang lower-bound machinery: `Tang/Membership.lean`
  (`isTrivial_iff_mem_N`, `mem_N_iff_mem_M`, `mem_M_iff_refl`), arbitrary alphabet `Tang/MembershipJ.lean`.
  Mathlib: `Monoid.PushoutI` normal forms (`Reduced.eq_empty_of_mem_range`), TuringDegree.
- KEY FINDING (group side): Tang's Lean T (`TW`: gens, subst relators, gen·relator, a_i=t_i s_i) gives
  E/Z = <Gen | r~, θ(r~)>, NOT G*free; its WP need not be ≤_T WP(G). Upper bound needs ICE's involution
  presentation J (θ trivial on involution letters). My variant: B = G × Z^{k+2}, J = B amalgamated with
  D∞ over <d> for d ∈ {(1,e0),(1,e0'),(1,e_i),(a_i,e_i)}; x := s_{d0} s_{d0'} (no free x letter);
  E/Z = J; WP(E) ≤ WP(J) by central-extension + fixed lattice; WP(J) ≤ WP(G) by amalgam normal forms.
- §3 escape argument re-derived and checked by hand (invariants: goodness, homogeneity of non-apex packets,
  Cond(q): b_{z y}>0 for movers y/stayers z in different arms, apex cross-sign constant, both-signs).
  Case analysis complete; see ICEC-PROOF.md once written.
- check_icec.py written; Parts A-E pass (150 random runs, 705 later packet moves, all invariants).
- 2026-12-12 (after harness restart): writing ICEC-PROOF.md in chunks. Decisions: J = B0 + involutions s_d,
  B0 = G x Z^{k+2}, x = s_{d0}s_{d0'} in J (no free letter); E/Z = J (theta trivial on J since letters are
  involutions: theta(t)t == t^2 == 1 in J). Lattice Lambda hard-coded; parity subgroup Pi_X hard-coded.
  Ping-pong decoding: |phi(w)d|_1 >= prod(4|n_l|-1) >= |w| (exact proof, sets X_j = {|pc_j v|<|v_1|}).
  Evaluation lemma: E_i(z) = lam*Phi_i(z) w - Psi_i(z) u~ EXACTLY (rank-2 blocks); invariant (A) |z|_1<=C kappa,
  (B) |phi_t|>=kappa/2, |psi_t|<=delta*lam*|phi_t|. delta=1/(100H), C=32(H+1), L=2e18(V+1).
  Cond after first move is vacuous (all outsiders of a half-block lie in the arm towards H_i).
  Sigma3 corollary needs Boone's uniform degree construction: NOT in repo -> out of reach.
- Phase 2 estimate: very large (~15k lines; escape theorem + amalgam WP + central ext + oracle plumbing).
- Phase 2 started. `IceComp/Defs.lean` (eps/uu/hh, M4/Mv, baseM on Idx m = Option (Fin m × Fin 8),
  PairHyp, IsOrient, togg, rx, blk) and `IceComp/Block.lean` (gmutateSeq_indep for any ι, two_corr,
  block sums, **block_move** = Lemma 3.1) BUILD. Next: Gram.lean (Lemma 1.1, configurations).
- Lean design notes: final statement on Fin (8m+1) via `reindex_gmutateSeq` (Tang/GMat) and
  `Tang.instPrimcodableMat`; internal index Idx m. Use `4E = (4L+2)Φ w − Ψ4 ũ` (all-integer form of (4.1),
  Ψ4 := Σ_{j≠i} o_ij A_ij ũᵀz_j) for the evaluation lemma. Free product Γ: Mathlib `Monoid.CoprodI` over
  `Multiplicative (Fin 8 → ℤ)`, normal forms `CoprodI.Word`.
- `IceComp/Gram.lean` (omega, gram, Lemma 1.1 `gram_gmutate`, `prin`, `prin_gmutateSeq`) and
  `IceComp/Eval.lean` (Vec, wv, ut, P0, ev, Phi, Psi4, **four_ev** = (4.1) integer form, tv = T_i(n),
  ev_tv, tv_tv, tv_zero) BUILD. Total 564 lines.

## HANDOFF (2026-12-12, end of session 1) — precise next steps
Build: `lake build QuiverMutation.IceComp.CheckAxioms` (imports Defs, Block, Gram, Eval, Lin, EvalLemma).
DONE: Lemma 3.1 `block_move`; Lemma 1.1 `gram_gmutate`; `prin_gmutateSeq`; (4.1) `four_ev`; `tv` algebra;
`Lin.lean` (norm1, lin, onBlock, Phi/Psi4 as lin, tv_eq_add); **Lemma 4.1** `inv_base`, `inv_step`,
`ev_sign` (EvalLemma.lean; hyps `PairHyp A L`, `IsOrient o`, `Big A L V` := |A|≤V ∧ 2e18(V+1) ≤ L).
Axioms: propext, Classical.choice, Quot.sound only.
1. (DONE — kept for reference) **Lemma 4.1** (integer form). Hyps: `PairHyp A L`, `IsOrient o`, `∀ i j, |A i j| ≤ V`,
   `2*10^18*(V+1) ≤ L`. Define `norm1 z = Σ|z q|`, `mu n = Σ n_a hh_a^2`, `nu n = Σ n_a hh_a uu_a`,
   `Good n := n ≠ 0 ∧ Σ|n_a| ≤ 8|mu n|`, H=1017, C=32576 and
   `Inv ζ τ κ := 0<κ ∧ norm1 ζ ≤ C κ ∧ ∀ t ≠ τ, κ ≤ 2|Phi t ζ| ∧ 50 H |Psi4 t ζ| ≤ (2L+1)|Phi t ζ|`.
   `inv_base : Inv (Pi.single (j,b) 1) j (hh b)`; `inv_step : Inv ζ τ κ → t ≠ τ → Good n →
   Inv (tv t n ζ) t |Σ_b wv b * (tv t n ζ - ζ)(t,b)|`. Key identities: 4wᵀΔ = (4L+2)φ·mu n − ψ·nu n,
   4ũᵀΔ = (4L+2)φ·nu n − ψ·Σn, Phi_{t'}(ζ') = Phi_{t'} ζ + o t' t·wᵀΔ (t'≠t), same for Psi4 with A t' t.
   Numbers: κ' ≥ 0.42(2L+1)|φ||μ|; ‖Δ‖₁ ≤ 9.53(H+1)κ'; need 2L+1 ≥ 1e9·V and ≥ 3.2e8 (ok).
   Then the sign corollary: for i ≠ τ, sign(ev i ζ a) = sign(Phi i ζ)·eps a, ev ≠ 0.
   NEXT: iterate inv_base/inv_step along a good reduced word (foldr of tv) -> `Inv (act ws e_v) τ κ`.
2. **Pairing (Lemma 4.2)**: with ζ_y, ζ_z invariants at node i: ω(ζ_y, tv i n ζ_z) = ω(ζ_y,ζ_z) −
   Σ n_a ev(ζ_z)_a ev(ζ_y)_a; residual |ω(ζ_y,ζ_z)| ≤ p_max‖ζ_y‖‖ζ_z‖ needs λ ≥ 1600 C² H² ≈ 1.75e18.
3. **Tree layer** (largest design choice): recommended custom reduced words `List (Fin m × (Fin 8 → ℤ))`
   (Chain' types differ, syllables ≠ 0, Good letters) with `act ws z = ws.foldr (fun s z => tv s.1 s.2 z) z`;
   configuration = (s_v, g_v word); locations = g_v with trailing type(v) syllable stripped. Needed facts
   F1–F7 are listed in ICEC-PROOF.md §5 proof (rigidity, arms at the fired node, vacuity B2/B3, first move).
   Alternative: Mathlib `Monoid.CoprodI` + `CoprodI.Word` (heavier API).
4. Then Escape (Thm 5.1), Compress (6.1/6.2), Refl (§7, reuse Tang.Lam/refl/PingPong), Amalgam (8.1-8.3,
   iterated `Monoid.PushoutI`), Ext (8.4), Oracle (use-principle lemma), Main. Plan in ICEC-PROOF.md §10.
