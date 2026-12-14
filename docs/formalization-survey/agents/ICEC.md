# ICEC journal

## Goal
Formalize ICE.md (orbit/): effective P ↦ B(P) (one forbidden index f, all others mutable,
arbitrary target) with labelled ice orbit Turing-equivalent to WP(P); then Σ⁰₃ corollary.
Phase 1: self-contained proof `docs/mutation-equivalence/orbit/ICEC-PROOF.md`, status msg to main.
Phase 2: Lean in `lean/QuiverMutation/IceComp/`, `CheckAxioms.lean`.

## Current state
2026-12-12: PHASE 1 DONE. `docs/mutation-equivalence/orbit/ICEC-PROOF.md` (515 lines, §§0-10) complete;
`check_icec.py` Parts A-E pass (Part B now checks (c1)-(c7) exactly as in the doc, L = 2e18(V+1)).
Status message sent to main. Phase 2 in progress: after ICEC2, 3436 Lean lines build, axioms clean; the
dynamics half of the lower bound (Thm 5.1, Thm 6.1, base_blockReach) is done (see the ICEC2 HANDOFF at the end).
After ICEC3 (+1682 lines, 8 files): the LOWER BOUND of Theorem A is complete and unconditional
(`wp_le_iceReach`, bundle `theoremA_lower`); see the ICEC3 HANDOFF at the end.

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

## ICEC2 (session 2, 2026-12-12)
### Goal (this session)
Iterate Lemma 4.1 along words; Lemma 4.2 (pairing); free-product tree layer (§4); escape theorem (§5) as far
as possible; prioritize the lower bound WP ≤_T IceReach.
### Current state
- Start: CheckAxioms builds (Defs, Block, Gram, Eval, Lin, EvalLemma; axioms clean).
- End: + Tree, Pair, Config, Fire, Escape, First, Chain, Compress (2478 new lines); 26 headlines clean.
### Log
- Idea (lower bound, group side): Lemma 8.3 (`u ≠ 1 ⇒ [x, ι(u)] ≠ 1 in J`) WITHOUT amalgam normal forms, via a
  permutation representation J → Perm(B₀), B₀ = G × ℤ^Ω: d ↦ left mult L_d, s_d ↦ "reflection in each right
  coset of ⟨d⟩" (s_d(d^n y) = d^{-n} y, coset reps chosen); for d_{0'} choose reps with v_{0'} = c(g),
  c(1)=0, c(g)=1 else. Then the commutator moves (1,0) to (1,∓2e_{0'}). Saves Amalgam for the lower bound.
- Idea (escape, lower bound only): Cor 5.2 needs only "two vertices of one half-split block stay at different
  locations" (no counting): different old locations ⇒ different new locations is preserved by a move.
- DESIGN (escape, formal). Files: `Tree.lean` (Γ = Mathlib `CoprodI (fun _ : Fin m => Multiplicative (Fin 8→ℤ))`,
  `ofi i n`, `act : Γ →* Perm (Vec m)` = lift of `tv`, syllable lists `List (Fin m × (Fin 8→ℤ))` with `lp`
  (product), `Red`, `ft`/`lt'` (first/last type), `linv`; **`lp_inj`** (normal-form uniqueness from
  `Word.equiv.symm.injective`); views `Vw g g' i j n x h :⟺ Red x ∧ ft x ≠ some i ∧ lt x ≠ some j ∧ (x=[]→j≠i) ∧
  g⁻¹g' = ofi i n * lp x * ofi j h` (arm n, chord x, tail h) + **view uniqueness**; `omega_act` isometry;
  `inv_word` = Lemma 4.1 along a good reduced word). `Pair.lean`: Lemma 4.2 sign form for vectors
  (`sign ω(ζ, tv i N ζ') = −sign Φζ · sign Φζ' · sign μ(N)`). `Config.lean`: `Cfg` = (s, g), `vec v = s_v •
  act(g_v) e_v`, `mat = gram P0 vec`, `step` (g_w ↦ g_k ofi(1_a) g_k⁻¹ g_w if mat k w > 0), `mat_run =
  gmutateSeq`; `SL` (same location), `View c p v := Vw (g p) (g v) p.1 v.1`, `I1 := ∀ p v, ¬SL p v → ∃ good
  view`; (Z); packet sign law PSL: SL v v' → ¬SL v k → sign B_vk·r_v = sign B_v'k·r_v' (r = s·ε); germ c p y :=
  sign(B_py)·r_p; firing lemma (fire S ⊆ packet q: g_w ↦ g_q ofi(1_{S_w}) g_q⁻¹ g_w). `Escape.lean`:
  EInv c ap ρ₀ := signs ±1 ∧ I1 ∧ homogeneity off apex ∧ Cond(a) off apex [Cond a := ∀ y z outsiders,
  DiffArm a y z → B_ay>0 → B_za>0 → B_zy>0] ∧ ApexCond [∀ outsiders y z of ap, germ y = ρ₀ → germ z = −ρ₀ →
  B_zy > 0] (UNIFORM: first move has ρ₀ = σ = sign Σ_S ε h²; then (A1) needs no special first-move case).
  Case split for new Cond(q'): A1 (rigid; old Cond, or old apex: ρ'=ρ₀ ApexCond, ρ'=−ρ₀ contradiction via
  k∈S), A2 (one in S), B1 (mover/stayer, from new ApexCond), B2/B3 (seen through q: same arm = −tail of a's
  view from q, by the chord-through-node lemma V3). Lower bound needs only: separation persists +
  (Z) ⇒ after a nonempty escape sequence some within-block entry ≠ 0 ⇒ not a base matrix.
- `Tree.lean` (lp_inj, vw_unique, act, omega_act, inv_word, inv_of_vw) and `Pair.lean` (**pair_sign** =
  Lemma 4.2 sign form, residual bound via `abs_P0_le`: |P0| ≤ (L+1)H²+V) BUILD.
- `Config.lean` BUILDS: Cfg, vec, mat, step, run, **mat_run** (mat (run c ks) = gmutateSeq ks (mat c)), mat_c0,
  SL (equivalence), View (= Vw on g's), I1, View.not_SL/transport/shift, vec_of_view, mat_view,
  mat_eq_zero_of_SL, mat_ne_zero (Z), **psl**, germ, germ_view, **cfg_pair** (Lemma 4.2 on configurations).
- NEXT (planned proof of the move, all cases worked out): Fire.lean (run_fire: firing residents S of q gives
  s flipped on S, g_w ↦ g_q ofi(nS) g_q⁻¹ g_w), Tree additions vw_through (chord through node: views (n,x,h),
  (n',x',h') from gH_i, n≠n' ⇒ Vw gy gz j l (−h) (linv x ++ (i,n'−n)::x') h') and vw_back (resident:
  Vw ga (g·ofi i hv) j i (−h) (linv x) (hv−n)). Escape step: new apex vertex := q itself, ρ₀' := rr c q.
  Groups: M = outsiders of q with mat q w > 0, St = < 0, R = SL q. Facts N1–N9 (see ICEC2 notes in head):
  new hom follows from psl alone; new Cond by cases (S,S)/(S,R): same loc; (S,G(a)): A2; (G(a)∪R∖S)²: A1
  (old Cond or old apex: rr a = ρ₀ → ApexCond; rr a = −ρ₀ → contradiction with k ∈ S); mover/stayer pair: B1
  via new ApexCond; G' with G'∪R: B2/B3 same arm (−tail of a's view from q).
- Tree additions (vw_through, vw_back, good_neg, goodL_through) and `Fire.lean` (run_fire, nS_of_SL, sign_res,
  nS_out, `Rigid` with hvec/hmat/SL_iff/view/view', oneS bounds, good_oneS, good_sub_oneS) BUILD.
- NOW: `Escape.lean` = DiffArm, Cond, EInv, MoveHyp, facts F_tri..F_cond', theorem einv_move.
- **MILESTONE**: `Escape.lean` BUILDS with **einv_move** (Theorem 5.1 inductive step: EInv preserved by a
  packet move at a non-apex packet; new apex q, value rr c q; all cases A1/A2/B1/B2/B3 + old-apex). Axioms clean.
  Also: same_arm, a1_old, a_part, cond', hom', apex', i1', germ_q, cross, new_letter, old_letter.
- NEXT: First.lean (first move: c0, fire S ⊊ block i: EInv (run c0 S) k σ, σ = sign Σ_S ε h², needs (P)),
  separation persistence (¬SL c v w → ¬SL c' v w under a move), escape sequences, Cor 5.2
  (after nonempty escape sequence some within-block entry ≠ 0), then Thm 6.1 compression.
- **MILESTONE**: `First.lean` (propP by decide, star configurations, first_cfg, **einv_first**, first_sep) and
  `Chain.lean` (Mov, cfgE, Ev = valid escape sequences latest-first, MoveHyp.sep, **ev_inv** = Thm 5.1
  invariant, ev_sep, **ev_offblock** = Cor 5.2 lower-bound part, **ev_ne_P0**) BUILD; axioms clean.
  IceComp total 3212 lines.

- **MILESTONE**: `Compress.lean` BUILDS: gmutateSeq_perm, flatE, bw/bst (block words, orientation/data after
  β, bw_base), cfgE_eq_run, prin_flat, **compress** (Thm 6.1), **base_blockReach** (Cor 6.2 base case: if
  prin(μ_ks(baseM A L o x)) = P0 A L o'' then μ_ks(baseM) = μ_{bw β}(baseM) for some β; needs 1 < m).
  IceComp total 3436 lines (2478 new this session). Axioms clean for all 26 headlines in CheckAxioms.

## HANDOFF (end of ICEC2, 2026-12-12)
Build: `lake build QuiverMutation.IceComp.CheckAxioms` (imports Compress → Chain → First → Escape → Fire →
Config → Pair → Tree → EvalLemma → Lin → Eval → Gram → Block → Defs). All hypotheses in headlines are the
problem-setting ones: `PairHyp A L`, `IsOrient o`, `Big A L V`, `1 < m` (discharged once B_P is defined).
DONE in Lean: §1 (gram_gmutate), §3 (block_move), §4 (inv_word, pair_sign, cfg_pair; free product Γ =
Mathlib CoprodI with lp_inj/vw_unique/vw_through/vw_back), §5 Thm 5.1 without (I4)/growth (einv_first,
einv_move, ev_inv) + Cor 5.2 lower-bound form (ev_ne_P0), §6 Thm 6.1 (compress) + base case of Cor 6.2
(base_blockReach). So the "dynamics" half of the LOWER bound is complete.
NOT done (lower bound), in recommended order:
1. `Construct.lean`: the concrete data of §2: letters (4k+4 involutions σ_d, σ'_d, d ∈ D), R_J, T, the
   SL₂ images γ_j = U^jVU^{-j} (Tang.gmat), normals g_0 = 1, g_l = φ(T_l), A_ij = tr(adj g_i · g_j), L =
   2e18(V+1), x⁰_i = β(X, g_i), B_P := baseM A L o⁰ x⁰ (o⁰_ij = 1 for i<j), reindexed to Fin (8m+1)
   (Tang.reindex_gmutateSeq). Prove PairHyp A L (A_ii = 2, A_ij ≡ 2 mod 16 from Γ(4), symmetric, M4 > 0
   from (c7)), Big A L V, IsOrient o⁰, 1 < m. Check Tang/IceSlice, Tang/Membership, Tang.Lam/refl for
   reusable pieces (Tang's T is a different list; its abstract M/N lemmas may be generic in T).
2. `Refl.lean` (§7): ev Z := (β(Z,g_i))_i; rx A (ev Z) i = ev (r_{g_i} Z) with r_g Z = Z − β(Z,g)g =
   −g adj(Z) g; W·X = {φ(a)Xφ(b)⁻¹ : (a,b) ∈ M} (7.1); ev injective (4×4 invertibility, g_0..g_3);
   trivial stabilizer of X in φ(F)×φ(F) (ping-pong 7.3). Then BlockReach(Base(o', ev Z)) ⇒ Z = r_β X.
3. Group side, LOWER bound only — NO amalgam normal forms needed: (⟸) take ρ : F → Perm(G × (Ω → ℤ)),
   σ_d ↦ s_d (reflection in each right coset of ⟨d⟩, coset reps chosen with v_{0'} = c(g), c(1)=0, c(g≠1)=1),
   σ'_d ↦ s_d∘L_d. Then ρ∘θ = ρ (letters ↦ involutions), ρ(R_J) = 1, hence ρ(θ(t)t) = 1 ∀ t ∈ T, so
   M ⊆ {(a,b) : θ(a)⁻¹b ∈ N} ⊆ {(a,b) : ρa = ρb}; and ρ([x,ι(u)]) moves (1,0) to (1,±2e_{0'}) if u ≠ 1.
   (⟹) u = 1 ⇒ ([x,ι(u)],1) ∈ M: formal (Lemma 8.4 (a),(c),(d) ⊇).
4. Oracle: `wp_le_iceReach`: u ↦ the 2^m targets Base(o⁰⊙τ(π), ev Z_u); needs a finite-OR-of-queries
   reduction lemma (check CEFam for `reducible_one_query` generalizations) + Computable of the target map.
Upper bound afterwards: (I4)/growth (Theorem 5.1 rest), search bound (Cor 6.2 general), Amalgam (8.1-8.2),
Ext (8.4 e), Oracle.
REUSE NOTE for steps 2–3: `Tang/Membership.lean` has, specialized to Tang's `Gen k`/`TW rels`: `theta`
(l.34), `Nsub`/`Msub` (l.56–62), `gen_mem_Msub`, `Msub_swap`, `diag_mem_Msub`, **mem_N_iff_mem_M** (l.95;
proof likely generic in the list T as long as letters ∈ T), and the §7 machinery on M₂(ℤ) ≅ ℤ⁴:
`vec2`, `Smat`, `Lam_mul`, `Smat_Lam_Smat`, **refl_vec2** (r_g = −g adj(·) g), `Lhat` (l.408–470).
Recommended: copy-generalize these to an arbitrary letter type and list T inside IceComp (read-only rule).

## ICEC3 (session 3, 2026-12-12)
### Goal
Lower bound fully assembled and unconditional: for every `P = (k, R)`,
`TuringReducible (CEFam.chiP (IsTrivial R)) (CEFam.chiP (IceReach (Fin.last _) (BP k R)))`, `BP k R : Mat (8m+1)`.
### Plan (design decided after reading Tang/MembershipJ, Tang/RowOrbit, Tang/PingPong)
- REUSE Tang/MembershipJ generic layer: `thetaA`, `TsetJ`, `NsubJ`, `MsubJ`, `HasGensJ`, `mem_NJ_iff_mem_MJ`,
  `RepJ A` (mat, det, inj, gamma4), `wmat`, `vJ G i = vec2 (wmat (G.get i))`, `prod_mem_OmegaJ`
  (product of refls = Lhat m or Lhat m * Smat, m ∈ M), `mem_NJ_iff_refl`. Normals = `[] :: TL` = our g_0 = 1, g_l.
  `Tang.refl_mulVec`, `bil` (= β on V4), `rowRefl` = our `rx`.
- Letters `Ltr k := DI k × Bool`, `DI k := Fin (k+2) ⊕ Fin k` (inl ω = d_ω, inr i = d'_i = (a_i, e_{i+2})),
  false = σ_d, true = σ'_d; idx: (inl ω,b) ↦ 2ω+b+1, (inr i,b) ↦ 2k+5+2i+b (first three letters idx 1,2,3).
- `Ping.lean`: own ping-pong decoding (per-letter invariant Y_{j,ε}: p≠0, εpv₁>0, |v₁|≥3|p|, p = v₀−4jv₁)
  ⇒ `φ(a)d = c·d ⇒ a = 1`; gives RepJ.inj too (kernel trivial).
- `Construct.lean`: T = letters ++ R_J ++ [q·r]; A = bil-Gram of vJ; V := Σ|A|; L := 2e18(V+1);
  o⁰ i j = 1 (i<j), −1 (j<i), 0 diag; x⁰ = ev X; PairHyp/IsOrient/Big/1<m.
- `GroupSide.lean`: perm rep on G × (Fin (k+2) → ℤ), s_d(y) = L_d^{2κ(y)−2y_ω}(y), κ = [g≠1] only for d_{0'};
  N ≤ ker ρ; ρ([x,ιu]) ≠ 1 if u ≠ 1; R_J central in F/N ⇒ (u=1 ⇒ [x,ιu] ∈ N).
- `Oracle.lean`: finite-OR-of-queries ⇒ TuringReducible (prec over query index).
- `Lower.lean`: targets = `baseM A L (oπ π) (ev Z_u)` reindexed, π over all of Fin m → Bool; assembly.
### Log
- `IceComp/Ping.lean` BUILDS (own ping-pong decoding: py_word, lw_ne_smul, prep : RepJ, **stab_dv**).
- `IceComp/Construct.lean` BUILDS: DI/Ltr/lidx, Rk, dw/commA/alw/subst/xw/allD/allL, RJ, TL, hasGens, mP, nv,
  AP, VP, LP, oP, Xm, evP, xP, BI, eqv, **BP**; four_le_allL, one_lt_mP, **span** (Lemma 7.1), frame,
  **pairHyp**, **big**, **isOrient_oP**, ev_refl, bst_append, ev_prod, evP_injective, oπ, togg_oπ, bst_oπ.
- NEXT: Orbit.lean (reach_of_N, N_of_reach via prod_mem_OmegaJ + stab_X), GroupSide.lean, Lower.lean, Oracle.
- `IceComp/Orbit.lean` BUILDS: Lam_mulVec, Smat_X, stab_X, **reach_of_N** (w ∈ N ⇒ ∃β, bst data = ev(φ(w)X)),
  **N_of_reach** (converse; prod_mem_OmegaJ + evP_injective + stab_X + stab_dv).
- NOW: GroupSide.lean: (1) u = 1 ⇒ mk(commA xw (subst u)) ∈ N (RJ central in F/N); (2) converse via perm rep
  on G × (Fin (k+2) → ℤ): shf h ω κ (g,v) = (h^c g, v + c e_ω), c = 2κ(g) − 2v_ω; κ = [g≠1] only for inl 1.
- `IceComp/GroupSide.lean` BUILDS: mk_commA, iota, mk_subst, **RJ_central** (8.4a), nc_RJ_central, iota_mem_nc,
  **N_of_trivial** (8.4f ⟹); lperm, shf/sperm (coset reflection), sperm_lperm, GP, YP, dg, dom, kap, Ld, Sd, rq, rho,
  rho_theta, rho_dw, gperm, rho_alw, rho_subst, rho_RJ, rho_TL_sq, **N_le_ker**, **trivial_of_N** (8.3/8.4f ⟸).
- NOW: Lower.lean: allBits, tgtI/tgt/queries, **trivial_iff_reach** (u = 1 ⟺ some query is ice-reachable).
- `IceComp/Lower.lean` BUILDS: allBits, wu, Zu, tgtI, tgt, queries, iceReach_reindex, data_of_baseM_eq,
  **trivial_iff_reach** (IsTrivial R u ↔ ∃ C ∈ queries R u, IceReach (Fin.last _) (BP R) C). MATH CORE DONE.
- NOW: Oracle.lean (generic: Computable qs, p a ↔ ∃ b ∈ qs a, r b ⇒ chiP p ≤ᵀ chiP r; via Nat.RecursiveIn.prec with
  oracle calls in the step), then Comp.lean (Primrec (queries R) via fin_curry + list_foldl over Mat 2), Main.
- `IceComp/Oracle.lean` BUILDS: oacc, recIn_oacc (prec with oracle call in the step), oacc_or, **turing_of_or**
  (Primrec qs, p a ↔ ∃ b ∈ qs a, r b ⇒ chiP p ≤ᵀ chiP r).
- NOW: Main.lean: primrec_finFun, Mat 2 primrec helpers, Mu (foldl), primrec Zu/evP/tgt/queries, **wp_le_iceReach**.
- **MILESTONE (ICEC3)**: `IceComp/Main.lean` BUILDS: primrec_finFun, pr_mul/pr_adj2, Bl, Mu (foldl), Zu_eq,
  primrec_Zu/ev/tgt, **primrec_queries**, **wp_le_iceReach** (∀ k R, chiP (IsTrivial R) ≤ᵀ
  chiP (IceReach (Fin.last (8 * mP R)) (BP R))). CheckAxioms (now imports Main) 42 headlines, all ⊆
  [propext, Classical.choice, Quot.sound]. LOWER BOUND DONE, unconditional.
- NEXT: IsSkew (BP R); uniform primrec of P ↦ B_P (flattened, letters coded by lidx) if context allows.
- `isSkew_BP` (+ baseM_skew) added to Construct.lean, builds.
- NOW: PrimBP.lean = R ↦ B_P primrec for fixed k (flattened `BPf R t1 t2`): gl R = normals' matrices
  (1 :: Tm R, Tm via RJm R = fixed ++ R.map Mu), Aat/xn via list_getD, Vn via list sums, entries via
  baseN (ℕ-indexed Base: t ↦ (t/8, t%8), t = 8m frozen), Mv via toNat/4 (M4 > 0). Uniform-in-k: NOT planned now.
- `IceComp/PrimBP.lean` BUILDS: gl/RJm/Tm/gl_eq, **primrec_mP**, Aat/xn/VP_eq, primrec_VP/LP, epsn/uun/hhn,
  Mvn (Mv = (M4)₊/4), baseN, BPf, eqv_symm_lt/eq, BP_eq, **primrec_BPf**, **theoremA_lower** (bundle: primrec
  m_P and B_P in R for each k, IsSkew, wp_le_iceReach). CheckAxioms imports PrimBP; all headlines clean.

## HANDOFF (end of ICEC3, 2026-12-12)
Build: `lake build QuiverMutation.IceComp.CheckAxioms` (imports PrimBP → Main → {Lower, Oracle} → {Orbit, GroupSide}
→ Construct → {Ping, Compress, …}). 46 headlines, axioms ⊆ [propext, Classical.choice, Quot.sound].
DONE (lower bound of Theorem A, unconditional): `wp_le_iceReach k R : chiP (IsTrivial R) ≤ᵀ
chiP (IceReach (Fin.last (8 * mP R)) (BP R))`; bundle `theoremA_lower k` (+ Primrec of `R ↦ mP R` and of the
flattened `BPf`, `IsSkew (BP R)`). Construction = ICEC-PROOF §2 except: V := Σ_{i,j}|A_ij| (doc: max_{i≠j});
letters `DI k × Bool` with `lidx` = 1..4k+4 in list order (so allL ↦ γ_1..γ_{4k+4}); o⁰ has zero diagonal.
Lower-bound route (differs from doc §8, simpler): N ≤ ker ρ for the permutation rep ρ on G × ℤ^{k+2}
(`GroupSide.lean`), no amalgam normal forms; §7 via Tang/MembershipJ (`prod_mem_OmegaJ`, `mem_NJ_iff_refl`) +
own ping-pong decoding `stab_dv`.
NOT done:
1. Primrec of P ↦ B_P **uniformly in k** (now only for each fixed k). Plan: refactor PrimBP's second half to depend
   on R only through `gl R : List (Mat 2)` (AatG/xnG/VG/LG/baseG on lists), then prove a primrec `glc` on codes
   `ℕ × List (List (ℕ × Bool))` with `glc = gl ∘ decode`: (allL k).map lidx = [1..4k+4]; D-index c ↦
   Dm c = γ_{2c+1}γ_{2c+2}; commutators over (ω < k+2, c < 2k+2); Bl(i,±) = (Dm(k+2+i)·Dm(i+2)⁻¹)^{±1};
   flat part = (range (4k+4)).flatMap (γ_{j+1} · RJm). ~250 lines.
2. Upper bound (IceReach ≤ᵀ WP): (I4)/growth (Thm 5.1 rest), Cor 6.2 search bound, Amalgam 8.1–8.2 (WP(J) ≤ WP(G)),
   Ext 8.4(e) (lattice), decoding §7 (rank-1 factorization + search), oracle algorithm + Computable proofs.
3. Σ⁰₃ corollary: needs Boone's uniform degree theorem (not in library) — out of scope (rule 4).

## ICEC4 (session 4, 2026-12-13)
### Goal
Upper bound `IceReach (Fin.last (8 * mP R)) (BP R) ≤ᵀ IsTrivial R` for every P, unconditional; bundle
`theoremA k` (TuringEquivalent). Optional: uniform-in-k Primrec.
### Plan (initial, 2026-12-13)
- F (Rel.lean): typed relative computability `RecIn O f` over Nat.RecursiveIn: of Partrec, comp, pair, oracle
  query, foldl with an oracle query in the step; conditional unbounded search via Partrec.
- A (growth): add (I4) both-signs + arrow-sum growth to the escape invariant; Cor 6.2 general
  (IceReach C ⟺ ∃ w, |w| ≤ 8(1+ar C), BlockReach(μ_w C)).
- C (decoding, simplified): Z ∈ W·X ⟺ ∃ (a,b) reduced, |a|,|b| ≤ ‖Z‖∞ (ping-pong length bound +
  primitivity of φ(a)d), Z = φ(a)Xφ(b)⁻¹, (a,b) ∈ M. No rank-1 factorization / uniqueness needed.
  Parity: if (a,b) ∈ M then search β with r_β X = Z (terminates), accept iff o' ∈ o⁰⊙τ(π(β)+Π_X) (Π_X finite).
- D (8.4e): v ∈ N ⟺ v ∈ K := ⟨⟨R_J⟩⟩ ∧ (search expression v = ∏ w r^± w⁻¹; exponent vector ∈ Λ),
  Λ = ker(ℤ^{R_J} → F/N) an AddSubgroup; lemma: membership in any AddSubgroup of ℤ^n is computable
  (induction on n: first coordinate projection = dℤ, pick λ with λ_0 = d).
- E (WP(J) ≤ WP(G)): stack algorithm, one WP(G) query per s-letter (pinch iff top d equal and top
  syllable ∈ ⟨d⟩); correctness via a faithful action of J on normal forms (coset reps by choice).
### Log
- Design decided (reduction chain, all via TuringReducible.trans):
  R1 IceReach ≤ BlockReach (turing_of_or over μ_w C, |w| ≤ 8(1+ar C); Cor 6.2 general);
  R2b BlockReach ≤ InW (one query + conditional search of β with bst-data = x'; parity via finite table S₀ =
  reachable orientations at x⁰: o' ∈ S(x') ⟺ F_{β₀}(o') ∈ S₀); R2a InW ≤ Nmem (OR over bounded (a,b),
  |a|,|b| ≤ ‖Z‖∞, query aθ(b)⁻¹ ∈ N); R3 Nmem ≤ Kmem (K = ⟨⟨R_J⟩⟩; query, then search expression, lattice);
  R4 Kmem ≤ WP(G) (stack algorithm, adaptive fold). Free-group equality decided via injective wmat (no reduce).
- Generic lemma planned: `turing_of_fold` (Rel.lean): adaptive oracle fold over a list + final Partrec g.
- `IceComp/Rel.lean` BUILDS: oacc2/recIn_oacc2 (adaptive queries), tq/tu/ofold, **turing_of_fold**
  (adaptive oracle fold over `ls a` + final Partrec `g`; hyp `∀ a, ∃ b ∈ g a (ofold ..), (b = true ↔ p a)`).
- `IceComp/Growth.lean` BUILDS (so far): four_ev_lower, **same_arm_num**, same_arm_mat (2|B_yz| < |B_py||B_pz|),
  View.shift', I4 (def), MoveHyp.mat' (entry formula via gmutateSeq_indep), sign_k, **MoveHyp.i4**, grow_ms,
  abs_le, asum, **MoveHyp.growth**. NEXT: i4_first, ev_i4, ev_asum, search bound (Idx level).
- `Growth.lean` COMPLETE: + first_germ, first_res (resident with r = −σ, by explicit μ), **i4_first**, ev_i4,
  **ev_asum** (|E| − 1 ≤ asum), len_le_8, ev_flat_len, **search_bound** (Idx level: ∃ w, |w| ≤ 8(1+asum(prin μ_ks B)),
  ∃ β, μ_w μ_ks B = μ_{bw β} B).
- NOW: JNF.lean (R4 semantics): Ξ = {(b, w) : YP × List (DI × YP) // NFl w}, sfun (s_d with canonical tails
  tl d b = d^{-b_{dom d}} b), Sd2/lpX/Ld2, rho2 kills RJ, Wp-length lemma (reduced stacks act with list length |st|).
- `IceComp/JNF.lean` BUILDS (no sorry): lpw/dpow/tl (canonical tails, no choice), tl_mul_dpow, NFl, sfun,
  NFl_sfun, sfun_sfun, sfun_lp_sfun, Xi, Sd2, lpX, Ld2, rq2, rho2, rho2_dw/alw/subst/RJ, **K_le_ker2**, Red2, Wp,
  **Wp_len** (reduced stack of length l acts on (cur,[]) giving list length l).
- NOW: JAlg.lean: J := F ⧸ K, sJ/DJ/xJ, ιJ : GP →* J, DVJ, ΦY (B₀ → J), ρ̄₂ = lift rho2, algorithm on
  Rep = Word k × (Fin (k+2) → ℤ), JSt = Rep × List (DI × Rep) × Bool, jstep/jquery/jls/jacc; correctness
  `mk w ∈ K ↔ jacc (fold) = true`; then Kmem ≤ᵀ IsTrivial via turing_of_fold.
- `IceComp/JAlg.lean` BUILDS: KJ/JQ (J = F/K), sJ/DJ/xJ, iJ : GP →* J, DVJ, PhiY (B₀ → J) + lperm/dpow laws,
  sJ_DJ_sJ, rhoJ (= lift rho2), the stack algorithm (Rep, JSt, powW, dRep, mulRep, qW, vok, sstep, jstep, jquery,
  jls, jinit, jacc), semantics (absR, absS, WJ, valA), sstep_spec/jstep_spec/fold_spec, **jalg_correct**
  (jacc (ofold (Ot R) …) = true ↔ mk w ∈ K). NEXT: JComp.lean (Primrec of the algorithm) + **kmem_le_wp**.
- (after harness restart; commit e88560c2 had JComp.lean EMPTY) `IceComp/JComp.lean` rewritten and BUILDS:
  primrec_natAbs/nonneg/vsmul/vadd, primrec of powW/dRep/mulRep/qW/vok/sstep/jstep/jquery/jls/jacc,
  **kmem_le_wp** (chiP (mk w ∈ K) ≤ᵀ chiP (IsTrivial R)) = Lemma 8.2 (R4 DONE).
  CheckAxioms now imports Growth, JComp; 57 headlines all ⊆ [propext, Classical.choice, Quot.sound].
### Current state (ICEC4)
DONE: Rel (turing_of_fold), Growth (I4, growth, search_bound, Idx level), JNF + JAlg + JComp (R4: WP(J) ≤ WP(G)).
REMAINING (upper bound): R3 Nmem ≤ Kmem (lattice + centrality + search), R2a InW ≤ Nmem (ping-pong length bound,
Zof left inverse of evP, bounded candidates), R2b BlockReach ≤ InW (search β₀ + finite table S₀),
R1 IceReach ≤ BlockReach (search_bound at Fin level + primrec of μ_w C, arF), assembly + theoremA.
- `IceComp/Lattice.lean` BUILDS: cands, primrec_tail, cons0, **addSubgroup_dec** (every AddSubgroup of ℤⁿ has a
  Primrec membership test; induction on n, first-coordinate ideal dℤ, bounded multiplier search).
- NOW: Ext.lean (R3): nR, rw', exW/prodE (expressions ∏ g r^± g⁻¹), cvec, psi : ℤ^{nR} →+ Additive(center E),
  Lam = ker psi, mkE_prodE, expression existence for K-members, N ≤ K, search via wmat equality, nmem_le_kmem.
- `Ext.lean` + `ExtComp.lean` BUILD: nR, rwJ, Exs (expressions), exW/prodE/cvec/einv, **exists_expr**, mkJ_theta,
  **N_le_K**, ZE (centre, CommGroup), zr, psi, mkE_prodE, **nmem_iff**; wmatF (= wmat, fold), mk_eq_of_wmatF,
  primrec wmatF/invA/prodE/cvec/srch, fL (table for Λ = ker psi), gE, **nmem_le_kmem** (R3 DONE).
- NOW: Decode.lean (R2a): eDiv (exact division), Zof4/ZofP (left inverse of evP∘vec2 from coords 0..3:
  f0 = z00+z11, f_j = s + 16 j t − 4 z01 + 64 j² z10), ping-pong length bound (|toWord a| ≤ |(φ(a)d)_1|),
  allW (words of length ≤ N), M_iff ((a,b) ∈ M ↔ a θ(b)⁻¹ ∈ N), Lhat_mem_closure (copy of key in
  mem_MJ_iff_refl), cand list, InWD x' := ∃ β, (bst AP (oP, xP) β).2 = x'; inw_le_nmem via turing_of_or.
- `Decode.lean` BUILDS: eDiv/eDiv_mul, Zof4 (+ Zof4_spec), snd_step, **len_le_snd** (ping-pong length bound),
  entry_bound, wstep/allW/mem_allW, alphA, thW/mk_thW, **M_iff**, Lhat_mem_closure, ZofP/ZofP_ev, nZ, candW,
  InWD, **inW_iff** (InWD x' ↔ ∃ v ∈ candW x', mk v ∈ N). NEXT: DecodeComp.lean (Primrec candW, inw_le_nmem).
- `DecodeComp.lean` BUILDS: primrec eDiv/abs/Zof4/allW/ZofP/evP2/nZ/thW/candW, **inw_le_nmem** (R2a DONE).
- `BlockDec.lean` (R2b): bst_rev, bst_eq_foldl, bst_snd, BRF, xF, xF_base, S0L (parity table)/mem_S0L, accB,
  BRF_iff, inWD_of_BRF, **BRF_iff_acc**, primrec togg/rx/bst/xF/reBase/bstD/accRel/srchB, gB, brf_le_inw.
  (primrec_srchB needed maxHeartbeats 2000000; building.)
- NEXT: Upper.lean (R1): qsF C = (allW alphV (8(1+asumF C))).map (μ_w C) with alphV = univ.toList of Vx m,
  φ = eqv ∘ some; IceReach_F ↔ ∃ Y ∈ qsF C, BRF Y (search_bound + reindex lemmas); iceReach_le_brf
  via turing_of_or; then trans chain → iceReach_le_wp, theoremA.
- `BlockDec.lean` BUILDS (fix: hacc via PrimrecPred.of_eq Iff.rfl then .decide — avoids a whnf blow-up from
  instance mismatch classical vs List.decidableBEx). **brf_le_inw** (R2b DONE).
- `Upper.lean` BUILDS: alphV, phiV, asumF (= asum ∘ prin ∘ reindex.symm), qsF, reindex_mu, **iceReach_iff_qs**
  (Cor 6.2 at Fin level), primrec_asumF/qsF, iceReach_le_brf, **iceReach_le_wp** (chain of 5 reductions),
  **theoremA** (Primrec mP, Primrec BPf, IsSkew, TuringEquivalent). CheckAxioms imports Upper: 76 headlines,
  all ⊆ [propext, Classical.choice, Quot.sound]. THEOREM A COMPLETE (2925 new lines this session, 12 files).
### HANDOFF (end of ICEC4 main goal, 2026-12-13)
Build: `lake build QuiverMutation.IceComp.CheckAxioms`. New files: Rel, Growth, JNF, JAlg, JComp, Lattice, Ext,
ExtComp, Decode, DecodeComp, BlockDec, Upper. Reduction chain (all `TuringReducible`, non-uniform tables only
`S0L` (parity, Lemma 7.2) and `fL` (lattice Λ = ker ψ, Lemma 8.4e), both fixed per P as in the paper):
IceReach ≤ BRF (turing_of_or, search_bound) ≤ InWD (turing_of_fold: 1 query + search β₀ + S0L) ≤ N-membership
(turing_of_or over bounded (a,b), ping-pong length bound) ≤ K-membership (1 query + expression search + fL)
≤ WP(G) (stack algorithm, one query per letter + final; correctness via action of J on normal forms).
Remaining optional item: uniform-in-k Primrec of P ↦ B_P (HANDOFF ICEC3 item 1); Σ⁰₃ corollary out of scope.
