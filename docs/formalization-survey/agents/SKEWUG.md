# SKEWUG journal (milestone M4 of the skew-symmetrizable decider)

## Goal
Pure GCM combinatorics for symmetrizable GCMs (BLUEPRINT §8.4): `pattern_lemmaS`, PD play bounds,
norm-2/pairing args of UGFinitePlay/Affine in symmetrizable form, affine root-string periods m∈{1,2,3} + shears,
corrected real-root test, `ug_relS`. Lean: `lean/QuiverMutation/SkewUG/`. Docs: `docs/formalization-survey/skew-ug/`.
Message coordinator after pattern lemma and after root test.

## HANDOFF / Current state
- 2026-12-08: started. Read COMMON.md, BLUEPRINT.md.
- DONE (standard axioms, built): `SkewUG/Unfold.lean` (SGCM, DA, unfolding Atil, rowSum_Atil, Q_lift,
  not_psd_lift), `SkewUG/Pattern.lean` (**pattern_lemmaS**: ¬PSDon (DA A d) P → ∃ K ⊆ P, nonempty, |K| ≤ 10,
  Witness A K v 2310), `SkewUG/UGRelS.lean` (RelS.Step A S with fire A / PSD test S; ug_rel_gen; **ug_relS**).
  CheckAxioms.lean has both.
- NEXT: message coordinator about pattern lemma; then PD play bounds (UGFinitePlay S-version).

## Plan
1. Read templates selectively (UGPattern, UGFinitePlay, UGRel, UGStrategy, RootTest, Affine/Classes, Skew/RootsS).
2. pattern_lemmaS.

## Log
- 2026-12-08: KEY IDEA for pattern_lemmaS: unfold the symmetrizable GCM `A` (symmetrizer d) to the symmetric GCM
  `Atil` on `Σ i, Fin d_i` (gcd-matching, as in Skew/UnfoldS but for a general GCM over ι). Row sums over orbits =
  A entries. (i) ¬PSD(DA) on P ⇒ ¬PSD(Atil) on π⁻¹P via x̃ = x∘π (Q Atil x̃ x̃ = Q (DA) x x). (ii) symmetric
  `UGPattern.pattern_lemma` gives K̃, w ≤ 231, |K̃| ≤ 10. (iii) fold: v_i = Σ_{a∈K̃∩O_i} w_a; column sums
  Σ_i v_i A_ij = Σ_{b∈O_j} (col sum of w at b) ≤ -1. So Witness A K v 2310 with |K| ≤ 10. No case analysis.
  Witness form = column sums (that is what UG charging uses; firing matrix A_{τσ} = ⟨τ^∨,σ⟩).
- UG firing matrix in symmetrizable decider: positions p_σ = ⟨σ^∨,y⟩ = (σ,y)/d(σ); A_{τσ} = (τ,σ)/d(τ);
  PSD test on D·A = Gram. `ug_strategy` (UGStrategy) is already generic (OffNonpos, diag 2) but uses PSDon A;
  need StepS with PSDon (D·A).
- Coordinator asked to note column-sum Witness deviation in BLUEPRINT §8.4: done (appended paragraph after table).
- PD play plan (FinitePlayS): transpose trick. Game `fire A` pairs with roots of C = Aᵀ (r_i v = v - (Cv)_i e_i);
  SGCM Aᵀ e with e_i = ∏_{j≠i} d_j; Q_{DA Aᵀ e}(x,x)·L = Q_{DA A d}(e⊙x, e⊙x). Positive real roots R of C:
  (a) Q(v,v)=2e_k, e_k | Q(v,x) (coroot integrality); (b) primitive (v ≠ m•u, m≥2); (c) sign via transport to
  M0 `Skew.realRootS_sign` (B built from C over Fin n); (d) pairing: a=Q(u,v)/d(u) ∈ [-3,3], a=2 ⇒ Q(v,v)=4d(u)
  (binary-form argument + primitivity); (e) count |R| ≤ (n+1)^8 by polynomial method:
  f_u(w)=∏_{k∈{-3,-2,-1,0,1,3}}(L_u(w)-k)·(Q(w,w)-4d(u)) ∈ V^8, V=span{1,w_1..w_n}; Submodule.span_pow,
  Finset.card_pow_le, finrank_span_finset_le_card. NB: C_4 shows norm+coroot integrality ≠ root even in finite
  type ((1,2,3,2) in C_4), so S must be W-orbit-defined, not norm-defined.
- DONE: `SkewUG/RootsG.lean` (rr, IsRR, Q_rr, IsRR.len, IsRR.prim, **IsRR.sign** via transport to M0
  realRootS_sign), `SkewUG/FinitePlayS.lean` (**pairS**, **card_leS** (s+1)^8, NS_fire, play_lengthS_T,
  transpose eT/sgcm_transpose/posDef_transpose, **play_lengthS** (s+1)^8 for fire A). All standard axioms.
- NEXT: affine (PSD singular connected): AffDataS.of_connected (positive null root δ), root string periods,
  shears; then root test.
- FINDING (report in root-test message): blueprint §4.5 terminal criterion is FALSE even in finite type: C_4
  (A rows [2,-1,0,0],[-1,2,-1,0],[0,-1,2,-2],[0,0,-1,2], d=(1,1,1,2)), x=(1,2,3,2): x≥0, connected support,
  PD, Q=4=2d_4, coroot integral (DAx/2=(0,0,0,1)), primitive, Ax=(0,0,0,1)≥0 (so T=D in the root test),
  but NOT a root (C_n roots have α_n-coeff ≤ 1). A_2^(2) (A=[[2,-4],[-1,2]], d=(1,4), δ=(2,1)):
  (2,2)=α_1+δ passes norm+coroot but = 2(1,1).
- PLAN (affine + root test), classification-free, no {1,2,3} needed for algorithms:
  (A) AffineS: AffDataS; δ existence from singular (|z| trick); ker_rat; shearS (s_u s_{u+kδ}x = x-k<u^∨,x>δ,
  any k∈K_u); K_u={k: u+kδ real} closed under (k,j)↦2k-j ⇒ K_u = mℤ; K const on W-orbits; pair bound for
  real roots in different classes mod ℚδ: L_u(w)∈[-4,4], L_u(w)=2 ⇒ Q(w,w)=4d_u ⇒ classes ≤ (s+1)^9;
  W e_j∩positive infinite (max-height argument: Cx≥0 ⇒ Q(δ,x)=Σδ_i e_i(Cx)_i=0 ⇒ Cx=0 ⇒ Q(x,x)=0);
  K_u≠0 by pigeonhole; m_u ≤ 4(s+1)^9 by descent pigeonhole (descent steps lower height by ≤4).
  (B) RootTestS: descent characterization (general): x≥0 real ⟺ greedy descent reaches simple root;
  finite type budget (s+1)^8; affine: class-repeat jump x_t → x_t − jkδ (word w with w x_t = x_t − kδ).
- DONE: `WeylG.lean` (rrW words, IsRR.exists_word/app/of_rrW/neg, cop, sv, **IsRR.refl_root**, Q_sv, rrW_null),
  `SepCount.lean` (**card_le_sep** general polynomial method, exponent |Ks|+2), `AffineS.lean` (AffDataS,
  exists_null, of_connected, ker_rat, cong_intS, **shearS**, string_refl, int_closed, string_rrW, **pair_affS**,
  **card_classesS** (s+1)^10, **orbit_unbounded**, **root_string_periodS**: ∃ m>0, u+kδ real ⟺ m∣k).
  All standard axioms. NOT done: m ∈ {1,2,3} (classification-free argument not found; shear divisibility
  m_u | m_v⟨v^∨,u⟩ alone allows larger m in A_{2l}^{(2)}-like constraint systems).
- DONE: `RootTestS.lean` (**psdOn_of_smallS** gap 1/10000, exists_pos_pair, desc_step, Desc, **isRR_iff_desc**,
  GreedyDesc(.roots,.inj), **descent_lengthS** (s+1)^8), `AffineDescS.lean` (pair_le4, **jump**, le_of_jump,
  psiC, **card_box** (k+1)(s+1)^10, GreedyDesc.mono/.word, **descent_length_box**, **class_repeat**),
  `C4Example.lean` (**not_isRR_x**: (1,2,3,2) passes norm/coroot/T=D tests in C_4 but is not a real root).
- NEXT: message coordinator (root test); then restriction lemma (real roots supported in D ↔ real roots of
  C_D), maybe period bound m_u ≤ 4(s+1)^10 via class_repeat.
- RootTestS design: (a) psdOn_of_smallS gap ε=1/10000 via column-sum witness averaging (simpler than template);
  (b) Desc inductive (simple | step i with (Cx)_i>0 and Desc (r_i x)); isRR_iff_desc for x≥0; any positive
  choice works (desc_step); (c) finite: greedy descent length ≤ (s+1)^8 (distinct positive roots);
  (d) affine (file AffineDescS): step height ≤ 4; jump lemma (rrW l y = y−kδ ⇒ IsRR(y−jkδ) ↔ IsRR y);
  box count: positive real roots ≤ kδ number ≤ (k+1)(s+1)^10 (ψ(z)=z−(c·z)δ canonical class rep);
  class repeat within (s+1)^10+1 descent steps gives k ≤ 4(s+1)^10.
