# SKEWUG journal (milestone M4 of the skew-symmetrizable decider)

## Goal
Pure GCM combinatorics for symmetrizable GCMs (BLUEPRINT §8.4): `pattern_lemmaS`, PD play bounds,
norm-2/pairing args of UGFinitePlay/Affine in symmetrizable form, affine root-string periods m∈{1,2,3} + shears,
corrected real-root test, `ug_relS`. Lean: `lean/QuiverMutation/SkewUG/`. Docs: `docs/formalization-survey/skew-ug/`.
Message coordinator after pattern lemma and after root test.

## HANDOFF / Current state
**Built (lake build OK, standard axioms; CheckAxioms.lean lists 30+ headlines), 2026-12-08:**
`lean/QuiverMutation/SkewUG/`: Unfold (SGCM, DA, unfolding), Pattern (**pattern_lemmaS**: Witness A K v 2310,
|K| ≤ 10), UGRelS (RelS.Step A S, ug_rel_gen, **ug_relS**), RootsG (rr, IsRR, **IsRR.sign** via M0),
WeylG (rrW, cop, sv, IsRR.refl_root), FinitePlayS (pairS, **card_leS** (s+1)^8, **play_lengthS** (s+1)^8),
SepCount (card_le_sep), AffineS (AffDataS, exists_null, of_connected, ker_rat, **shearS**, pair_affS,
**card_classesS** (s+1)^10, orbit_unbounded, **root_string_periodS** K_u = m_u ℤ), RootTestS (**psdOn_of_smallS**
ε=1/10000, **isRR_iff_desc**, desc_step, **descent_lengthS**), AffineDescS (pair_le4, **jump**, le_of_jump,
**card_box**, **descent_length_box**, **class_repeat**), C4Example (**not_isRR_x**), RestrictS
(**isRR_restrict_iff**: real roots supported in D ⟺ real roots of C_D), PeriodS (exists_greedy,
**period_le**: m_u ≤ 4(s+1)^10, classification-free). Total 3099 lines; `lake build QuiverMutation.SkewUG.CheckAxioms`
builds everything; 28 #print axioms lines, all [propext, Classical.choice, Quot.sound].
Coordinator committed through AffineDescS + C4Example; recorded §4.5 erratum.

**NOT done:** sharp m_u ∈ {1,2,3} (optional per coordinator; polynomial bound period_le done); computable `rootTestCS` + costs and `accelPolyS`
(= symmetrizable port of the Affine/ macro, ~9k template lines).

**HANDOFF for the Affine/ macro port (next agent):**
1. Setting change: the macro's component matrix `M` (symmetric Gram, `AffData M δ`, 40 uses in Affine/) becomes
   the pair (firing matrix `A_{τσ} = (τ,σ)/d(τ)`, Gram `S = D·A`), i.e. `AffDataS A d δ` (SkewUG/AffineS) with
   `Q = UGFinite.Q (DA A d)`; positions pair with roots of `Aᵀ` (see FinitePlayS `ev_fire_T`, `play_lengthS`
   transpose trick: symmetrizer of `Aᵀ` is `eT d`).
2. Roots.lean: replace "nonnegative norm-2 vectors" by `Spos` = nonnegative `IsRR` (norm no longer
   characterizes roots; C4Example). `sign_coherent_aff` → `IsRR.sign`; `refl_mem_aff` → `rr_mem_Spos`
   (FinitePlayS, needs only SGCM); `Nset_fire` → `NS_fire` pattern.
3. Classes.lean: `card_classes_le` → `card_classesS` (exponent 10); `shear` → `shearS` (any k with u+kδ real);
   `AffData.of_connected` → `AffDataS.of_connected`; δ existence `exists_null`.
4. Words.lean `shearF`: the discrepancy is `u' = u + kδ` with `k` a period multiple (k = m_u·j), not `u + δ`;
   the shear word acts as `x ↦ x - k⟨u^∨,x⟩δ`. Exist.lean `exists_cong_pair` gives `u' - u ∈ ℤδ` via
   `cong_intS` (Bézout vector of δ).
5. Sort.lean (genuinely new): `letter_braid` is proved only for coupling −1; symmetrizable couplings
   (a_ij,a_ji) ∈ {(−1,−1),(−1,−2),(−2,−1),(−1,−3),(−3,−1)} on PSD affine components (and (−2,−2),(−1,−4) only in
   rank-2 affine A_1^(1), A_2^(2)) need braid relations of length 3/4/6 for `sorted_unique` (or a different
   uniqueness argument for sorts at negative level, e.g. via inversion sets = N(q) which is braid-free).
6. Count/Exist: `classBound` from `card_classesS`; descent step height ≤ 4 (`pair_le4`), so heights/shear sizes
   change constants only. Root test terminal: use `isRR_iff_desc` + `class_repeat`/`jump`/`descent_length_box`
   (AffineDescS) and `descent_lengthS` (finite) on the support via `isRR_restrict_iff`; gap ε = 1/10000.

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
- 2026-12-08 (late): RestrictS + PeriodS built; HANDOFF for Affine/ macro port written above. Final report sent.

---
# SKEWAFF (continuation of SKEWUG, 2026-12-08)

## Goal (SKEWAFF)
Symmetrizable port of `Affine/` (affine macro), computable `rootTestCS` + `rootTestCS_iff` + polynomial cost,
`accelPolyS`. New math: braids of length 4/6 in `SortS`. Status msgs after SortS and after rootTestCS_iff.

## Design decisions (SKEWAFF)
- Functional-level setting: `AffDataS A d δ` (SKEWUG/AffineS, rr-convention: roots `IsRR A`, null `Σ_j A_ij δ_j = 0`).
  The game is the template's generic `Affine.fireG` with matrix `Aᵀ` (`fireG Aᵀ q i j = q j - A i j • q i`), since
  `evG (fireG Aᵀ q i) z = evG q (rr A i z)`. Reuse template generic defs (fireG, evG, playG, PosPlay, Sorted,
  EMat, actS, actR, letter, mats) unchanged; port only lemmas needing symmetry/norm-2, suffix `S`.
- Component of a state (later): firing matrix `A_ab = ⟨c_b^∨, c_a⟩ = (c_a,c_b)/d(c_b)` in rr-convention.
- Rank-2 dynamics (game, a = -A_ij, b = -A_ji, x=q_i, y=q_j > 0): ab=2: fired x, y+ax, x+by, y; ab=3: fired
  x, y+ax, 2x+by, ax+2y, x+by, y; both end at (-x,-y). ab=4 impossible at negative level (null vector
  |A_ij| e_i + 2 e_j, proper ⇒ component = {i,j}).
- Files: SkewUG/AffRootsS.lean (Roots port), SkewUG/SortS.lean, ...

## Log (SKEWAFF)
- Read COMMON, HANDOFF, blueprint erratum; surveyed Affine/ (8.4k), RootTest (1.4k), Accel (7k: ACCEL-R is
  deeply skew-specific: thick moves, Euclidean division α=2, AccelRoots chains — full symmetrizable ACCEL-R is
  new math beyond the macro port; decide scope after root test).
- DONE (2026-12-08): `SkewUG/AffRootsS.lean` (evG_fireS, fireG_fireGS, evG_fire_deltaS, NsetS, NsetS_fire,
  NsetS_fire_ncard; only SGCM needed) and `SkewUG/SortS.lean`: generic braids letter_sqS/commS/braid3S/
  **letter_braid4S**/**letter_braid6S** (+ positivity braid{3,4,6}_pos), coupling_le_four (test vector
  a e_i + 2 e_j, Q = 2 d_j (4 - a_ij a_ji)), not_both_pos_of_four, coupling_cases, exists_braidS,
  **sorted_uniqueS**, IsAct.uniqueS, isAct_preS, isAct_wordS, posPlay_monoS, prefix_propertyS, isAct_prefixS.
  Standard axioms (CheckAxioms). Status message sent.
- PLAN (root test first): a root-test-specialized fold (functional level, no oracle/flags/bisection):
  for each connected component of T: PD -> greedy simulation with fuel (s+1)^8; affine at negative level
  -> random access at U = 1/|l| (shear powers + tail sort) of the family Qfam. Soundness is trivial
  (the result is a product of simple reflections applied to x, IsRR is W-invariant); completeness =
  the computed vector is the sort end (isAct_wordS + Qfam_actual at U). Port only what this needs:
  FamilyS (rrW instead of rootW, Spos instead of norm 2), WordsS (shears via shearS with period
  multiples), Exist/Count/Complete1 parts, Solve reused (generic). ACCEL-R (accelPolyS) is skew-specific
  new math (thick moves, Euclidean division alpha=2, AccelRoots chains, Weyl/PosSys machinery):
  report as out of scope with evidence.
- DONE: `SkewUG/FamilyS.lean` (evG_playGS, playG_applyS, Qfam_regularS, Qfam_monoS, Qfam_actualS).
- DETAILED DESIGN of rootTestCS (SKEWAFF, new fast path; deviates from template macro on purpose):
  * Small set T = {i : x_i>0, -10000 (Ax)_i <= x_i} (gap psdOn_of_smallS); progress constant Kd = 20000
    (template argument works verbatim with weights d_i; needs Q(x',x') > 0 for the real root x').
  * Terminal (T = supp x): greedy descent with fuel N1=(n+1)^10+1 recording states; if not finished, find
    a<b with v = x_a - x_b, A v = 0 (null; jump is sound for ANY null v: rrW l y = y - v, A v = 0 =>
    IsRR(y - j v) <-> IsRR y); jump j = min floor(x_a,i/v_i); descend again with fuel (4 N1+1)(n+1)^10+1.
    Completeness: supp of a nonneg real root is connected (proof by descent: (s_i x)_i = 0 forces i adjacent
    to supp(s_i x)); PD -> descent_lengthS; affine -> class_repeat/le_of_jump/descent_length_box (restricted).
  * Phase (T != supp): for each sigma in T fold its component c (closure in T): component index Fin m via
    cs = (List.finRange n).filter (. in c), game matrix M a b = A (cs a) (cs b) (template fireG M), roots
    IsRR Mᵀ (symmetrizer eT (d o cs)), positions P a = (A x)(cs a). Fold = greedy PD simulation with fuel
    (n+1)^8+1; if fuel runs out (=> component affine) the fast path from the current x:
    (1) delta: gsolve on N i j = M (emb j) (emb i) with delta_last = 1, clear denominators, divide by gcd;
        check delta>0, null, sum delta <= 12(n+1)^10 (true for primitive delta: descent of e_a+k delta).
    (2) level l = sum delta_a P_a < 0 (check).
    (3) shear per node a: least k in [1,K], K=4(m+1)^10, with greedy descent of e_a + k delta (rr Mᵀ)
        reaching e_i within (k+2)(m+1)^10 steps, word L; W_a = [a] ++ L.reverse ++ [i] ++ L acts as
        x -> x - k <e_a^vee,x> delta (shearS); on functionals playG M q W_a = q - k lev(q) row_a.
    (4) cv: gsolve (same N) with rhs v*sum delta (integer), v = P - l b/sum delta, b = 1.
    (5) U = 1/|l|; n_a = round(U cv_a / k_a); prefix X_E = prod powSq(mats W_a.reverse or W_a, |n_a|).
    (6) tail: greedy lex-positive firing of actS X_E (Qfam U) with fuel F = (2 m K S + 1)(m+1)^10 + 1,
        S = sum delta (card_box with box 2mKS: z in N(q') => ht z <= 2mK S since |rho_a|<=k_a/2, |pair|<=4).
    (7) R = actR (X_E * mats tail) P; x' = x - sum R_a e_{cs a}.
    Soundness: every EMat is mats of a word => x' = product of reflections of x. Completeness: isAct_wordS
    (Qfam regular, level<0) + Qfam_actualS at U (qfam U = P/|l| exactly) => X is the action of a sort of P.
- DONE: `SkewUG/ConnRootS.lean` (AdjOn/ConnOn/suppZ, **conn_of_rootS**, **jump_null**, abs_pair_le4),
  `SkewUG/TermS.lean` (generic over ι with LinearOrder: pairC, firstPos, descG, findPair, jumpK, N1, N2,
  **termG**, **termG_sound**, **termG_complete** (PSD + ConnS), AffDataS.primitive, exists_bezout_fin,
  GreedyDesc.ht_lt/ht_drop, descG_greedy). Builds.
- NEXT: CompS (component closure = T.filter Reach; closed, ConnOn, equal-or-disjoint), fold.
- DONE: `SkewUG/CompS.lean` (closeStep/compS, mem_compS = T ∧ ReachT, compS_closed, connOn_compS,
  compS_eq_of_mem, compS_nonadj). `SkewUG/FastDefS.lean`: all definitions (repW, Kper, Dcap, Fk, Ftail,
  subA/subAT, lastCol, nullQ, denL, clearD, gcdL, primV, nullV, nullOK, descW, shearOf, powTot (checked
  constant shift), spowTot, spowW, lexPos, tailT, prefixTot, prefixW, fastS; csOf, gtOf, compR (R a b =
  A (c_b)(c_a), game fireG Rᵀ), posC, subTot, simC, foldC, foldT). Cost model decision: unit cost, all loops
  have fuel polynomial in n, powers in closed form => no entry bounds needed.
- NEXT: FoldSoundS (linearity of playG/regG, regG_append, repW closed forms, applyC, soundness of
  simC/tailT/powTot/prefixTot/fastS/foldC/foldT: IsRR x' <-> IsRR x).
- DONE: `SkewUG/FoldSoundS.lean` (linearity, regG_append, repW_closed, applyC_spec dictionary,
  isRR_applyC, tailT/powTot/spowTot/prefixTot/fastS soundness, **foldC_isRR**, **foldT_isRR**).
- COMPLETENESS PLAN (fast path, affine comp, level<0): R = compR, M = Rᵀ (SGCM d∘gt), AffDataS M d' δM
  (exists_null), AffDataS R (eT d') (d'·δM) (left null), primitive δ0 + Bezout c0.
  (F1) nullV R = δ0: gsolve_spec on subA (Inj via proper), nullQ = δ0/δ0_last, clearD = r δ0 (r =
  Σ c0 clearD), primV = δ0 (gcdL = r). (F2) level<0 from connectivity of supp. (F3) descW ↔ descG,
  shearOf finds k ≤ K (period), shear identity via sv_word+shearS+cop_word. (F4) cv identity on all
  coords via level 0. (F5) powTot checks pass (shift ∝ row_a, level(S)=0). (F6) lx p β = lexF(p/L, β);
  Qfam P 1 δ0 (1/|l|) = lx P (-1); tail completeness by NsetS count; bound |NsetS| via residual
  |rho_a| ≤ k_a/2, abs_pair_le4, card_box with box 2mK·Dcap. (F7) isAct_wordS + Qfam_actualS.
- DONE: `SkewUG/NullCompS.lean` (denL/clearD/gcdL lemmas, primV_eq, inj_of_int, inj_iff_det,
  inj_transpose, sum_emb, sum_split, lastF, extL, inj_subA/inj_subAT, nullQ_eq, **nullV_eq**,
  **sum_delta_le** (Σδ0 ≤ 13(m+1)^10), nullOK_eq). NEXT: ShearCompS (descW↔descG, shearOf spec/isSome,
  shear play shift, powTot checks pass, prefixTot spec).
- DONE: `SkewUG/ShearCompS.lean` (descW_isSome_iff, descW_sound, **shearOf_spec**, **shearOf_isSome**,
  play_shear(_rev), evG_fadd/fsmul, evG_row, powTot_eq, spowTot_eq, play_spowW).
- NEXT: TailCompS (lx p β = lexF(p/L, β); playG_lx; lexPos ↔ 0 < lx; tailT_complete via NsetS count;
  Qfam P 1 δ0 (1/L) = lx P (-1)), then FastCompS (prefixTot_eq, play_prefixW residual, cv identity,
  tail bound via card_box N = 2 m K Dcap, isAct_wordS assembly => fastS_complete).

---
# SKEWAFF2 (resumes SKEWAFF, 2026-12-11)

## Goal (SKEWAFF2)
M4 headlines: `rootTestCS_iff` (+ polynomial cost), fueled affine macro (port of Affine/), `accelPolyS`.
Step 1: build CheckAxioms + WIP chain ConnRootS→TermS→CompS→FastDefS→FoldSoundS→NullCompS→ShearCompS→TailCompS→FastCompS
(+FamilyS); fix or retire to lean/old/SkewUG/.

## Log (SKEWAFF2)
- 2026-12-11: started; building CheckAxioms + FastCompS (log /tmp/skewaff2_build1.log).
- 2026-12-11: build OK: CheckAxioms + whole WIP chain through FastCompS (no sorry, no errors). Nothing to retire.
- PLAN fastS_complete (append to FastCompS): Q = lx L P (-1); on Spos, 0 < Q z ⟺ 0 < P z (ht z > 0), so
  Sorted Q w ⇒ Sorted P w (posPlay_monoS + lex first coord). Tail: z ∈ NsetS(lx L p' β') ⇒ Σ z p' ≥ 0 ⇒
  tail_ht_le ⇒ box [0, Nδ] (N = 2mK·Dcap) ⇒ card_box. isAct_wordS on Q (Qfam_regularS via Qfam_eq_lx).
  Then rootTestCS: loop of phases (smallSet with gap 10000, foldT, check 0 ≤ x' ≤ x), terminal termG.
- DONE 2026-12-11: `SkewUG/FastFinS.lean` (ht_pos_of_Spos, evG_lx, lx_pos_iff, sorted_of_lx, tail_ncard, fastS_core,
  fastS_unfold, **fastS_complete**: AffDataS R e δ0, Bezout c0, 0<m, level<0 ⇒ ∃ w, Sorted Rᵀ P w ∧
  fastS R P = some (regG Rᵀ P w)). Builds. NB: avoid `set`/unifying through `Option.get` (whnf timeouts).
- NEXT: foldC_complete (simC positive play; PD ⇒ finishes via play_lengthS; else AffDataS of compR via
  of_connected + level<0 via connectivity), foldT_complete, then RootTestCS (loop, progress port, cost).
- WRITING `SkewUG/FoldCompS.lean`: gtOf facts (inj, range c, sum_gtOf), subM/subD (SGCM), compR = (subM)ᵀ,
  psd_compR (Q_transpose), connS_compR, posPlay_len_PD (Spos_finite+card_leS+posPlay_ncardS), simC_spec,
  level_neg (exit edge of conn supp), **foldC_complete**, **foldT_complete** (invariant over finRange).
- DONE: FoldCompS.lean through **foldC_complete** (builds). NEXT: foldT_complete (invariant with processed predicate).
- DONE: FoldCompS **foldT_complete** (builds). NEXT: `SkewUG/RootTestCS.lean`: smallT/suppP/termS/loopS/rootTestS
  (pure), progressS (gap 10000, KdS=20000), psiS/PsiS port, loopS_sound/complete, rootTestS_iff; then Costed
  wrapper loopCS/rootTestCS (tick cPhaseS n per phase, val = pure) + cost bounds. Cost convention: template's
  (unit cost incl. ℚ ops/round/gcd, as in Affine/MacroF preCostF for gsolve).
- DONE 2026-12-11: `SkewUG/RootTestCS.lean` builds: smallT/suppP/termS/loopS/rootTestS, Q_extV, psd_resM,
  connS_resM, termS_complete, loopS_sound, **progressS** (gap 10000, drop 20000/20001, uses Q(x',x')>0),
  psiS/PsiS (KdS=20000), loopS_complete, **rootTestS_iff** (h : SGCM A d) : rootTestS A v = true ↔ IsRR A v.
- NEXT: `SkewUG/RootTestCostS.lean`: loopCS/rootTestCS (Costed, tick cPhaseS n per phase), val = pure,
  cost ≤ cPre + fuelS·cPhaseS; cPhaseS n ≤ C (n+1)^34 via ring_nf + monomial bounds.
- DONE 2026-12-11: `SkewUG/RootTestCostS.lean` builds: cTermS/cFastS/cFoldC/cPhaseS (documented counts), loopCS,
  **rootTestCS**, val_rootTestCS, **rootTestCS_iff** (SGCM A d), **cost_rootTestCS_le** (≤ RPS n (size X), any A),
  cPhaseS_le (≤ 2500 (n+1)^34), **cost_rootTestCS_poly** (≤ 10^8 (n+2)^35 (n+size X+2)). CheckAxioms: 43 lines,
  all standard. NEXT: status message; then link to M0 (cartan of skew-symmetrizable B), affine macro, accelPolyS.
- 2026-12-11: RootTestB.lean (rootTestCS_iff_cartan for IsSymz d B, isRR_iff_isRealRoot, sgcm_cartan). Status
  message sent to main (root test). NEXT: survey AccelPoly/accel_run_poly + Affine macro usage; decide port scope.
- Coordinator (2026-12-11): rootTest committed; continue with affine macro; prefer costed inner loops or a lemma
  that the charged formula bounds fuel × per-step work where cheap; document convention in each file.
- DESIGN (2026-12-11) symmetrizable fueled affine macro `affMacroFS` (for computable REDUCE of ACCEL-R), reusing
  fastS pieces; template Affine/MacroF logic (flags monotone: Flag = TPos ∨ height ≤ 0, `flag_fire`):
  * state layer (file MPlayS): pairing form G (symmetric Gram), coroot pairing `cop G u x = 2 bil G u x / bil G u u`
    (exact when bil u u ∣ 2 bil u z ∀z), posS Γ y σ = cop (Γσ) (Γy), fireAtS, TPosS/FlagS/EndPS/ReachS, FrameS
    (yS, symm, divisibility, cop(Γσ)(Γσ)=2 automatic, off ≤ 0, hpos), flag_fireS, posS_fireAt (linearity).
  * component layer: compRS a b = cop (Γ c_b) (Γ c_a) (fastS convention, game fireG Rᵀ), posVS, stateOfS from totals.
  * family with general b ∈ {1,2}^m (b=1 fails when p ∝ 1): t = a/c, L = c·bδ, p_t = a·bδ·p − (c + aℓ)·b,
    β = −b, Q_t = lx L p_t β (level −1). Random access result = compressed word (s exponents, tail word);
    evaluate any functional through it in closed form (prefixTot) + tail play. Tail bound: ht z ≤ b(z) ≤ 2mK·bδ.
  * U = 1/|ℓ| (ℓ<0) else (2+N)/|v_i0| with N = 2^X+1 (template Uf, ncard_Qfam_ge); bisection on [0,U] keeping
    unflagged left end until (tR−tL)H² < 1; separation sepS: |N(Q_tR) \ N(Q_tL)| ≤ (m+1)^10 (card_classesS);
    final block = lex-sort of Q_tR from E(tL), checking actual positivity/budget/flag (template blockB).
- DONE: `SkewUG/MPlayS.lean` (copG, posS, fireAtS, TPosS, FlagS, EndPS, ReachS, FrameS, copG_sub/self/nonpos,
  posS_fireAtS, ev_fireAtS, **flag_fireS**, tposCS/flagCS + val lemmas). Builds. (`cop` name taken in WeylG.)
- DONE: `SkewUG/MFamS.lean` (famL/famP, lx_fam, lev_famP, tailW, tailW_complete, sExp, tail_ht_leS). Builds.
  NEXT: raS_core (append to MFamS).
- DONE: MFamS **raS_core** (prefix at sExp + tailW = action of a sort of Qfam t; tail fuel
  (2mK·bδ+1)(m+1)^10). NEXT: `SkewUG/MSepS.lean`: congS_rrW/trans/symm, exists_short_repS (|w| ≤ (m+1)^10 via
  card_classesS pigeonhole on suffixes), D bound (entries ≤ 1+4|w|), **sepS** ((tR−tL)H<1 ⇒ |N(tR)\N(tL)| ≤
  (m+1)^10), ncard_Qfam_geS (ℓ≥0: roots ±e_i0 + k m0 δ, U = (N K + 2)/|v_i0|); b := 1 or 1+e_0 if p constant.
- DONE: `SkewUG/MSepS.lean` (congS_refl/symm/trans/rrW, **exists_short_repS**, abs_rrW_e_le, Dv/Dfun,
  Dfun_cong, sepBoundS, Dfun_lt_sep, mem_QfamS, mem_NsetQ, **sepS**, **ncard_QfamS_ge** with
  U = (N·K·bδ+3)/|D_i0|). Builds.

## HANDOFF (SKEWAFF2, macro in progress, 2026-12-11)
Built & standard axioms: root test complete (RootTestCS/RootTestCostS/RootTestB, committed by coordinator).
Macro layers built: MPlayS (state layer), MFamS (family integer form, tailW, raS_core), MSepS (separation).
Remaining plan (files to write, in order):
1. MCompS: compRS G Γ cs (R a b = copG (Γ c_b) (Γ c_a)), posVS, stateOfS Γ y cs T = update y (Γ y − Σ T_a Γ c_a),
   runWS, dictionary (runWS = stateOfS ∘ regG, posVS ∘ runWS = playG), reach_runWS (positive play with unflagged
   end ⇒ ReachS, via flag_fireS), sgcm_compRS (symmetrizer e_a = Π_{k≠a} N_k, N_k = (c_k,c_k)),
   psd_compRS (Q_{DA R e}(x,x)·ΠN = 2 (Σ x_a e_a c_a)²_G; hypothesis PSD span of the c_a), firedSumS.
2. MAlgS: chooseBS (1, or 1+e_0 if p constant), raTot (totals for p through prefix closed form + tailW word),
   pushLex (Qfam tR functional through the tL word), flagXS (budget), bisectS (generic), blockBS (template blockB:
   fire lex-positive of Q_tR after w_tL, check posS>0, budget, flag), fastBS (template fastB), compRunBS
   (simulation with budget then fastBS), phase1BS, affMacroFS.
3. MCorrectS: ReachS soundness; MCompleteS: EndPS completeness (template Complete3/4/7 logic; sepS gives block
   fuel (m+1)^10+1; bisection length from U·sepBoundS); MCostS: costs.
- DONE: `SkewUG/MCompS.lean` (compRS, posVS, runWS, stateOfS, firedSumS, dictionary posVS_runWS /
  runWS_eq_stateOfS, flag_runWS, **reach_runWS**, normC/symC, **sgcm_compRS**, PsdSpanS, **psd_compRS**). Builds.
- DONE: `SkewUG/MAlgS.lean` (definitions: chooseBS, CW, raWS, pushW, bisectLenS, firstD, bisectS, selCS, simPBS,
  flagXS, blockBS, rcS, fastBS, compRunBS, compOfS, phase1BS, **affMacroFS**). Builds. NEXT: MCorrectS (ReachS).
- DONE: MCorrectS part 1 (PsdSpanP, clStep/clSet, compOfS facts, **connS_compOfS**, psdSpan_comp, **affData_comp**).
  NEXT: MCorrectS part 2: tailW_sound, pushW_eq, raWS_isAct, bisectS_inv, blockBS_sound, simPBS_sound,
  fastBS_sound, compRunBS_sound, phase1BS_sound, affMacroFS_reach.
- MAlgS restructured: fastBS calls `fastCore` (explicit data W kk b p δ cvS fuel U) + `upperS`. MCorrectS part 2
  built (tailW_sound, pushW_eq, raWS_isAct, CW.word_one, bisectS_inv, tposCS_false, selCS_some/none,
  simPBS_reach, flagXS_false, blockBS_sound). NEXT: part 3 (fastCore_sound … affMacroFS_reach).
- DONE: MCorrectS complete: fastCore_sound, fastBS_sound, compRunBS_reach, phase1BS_reach, **affMacroFS_reach**
  (P ⊆ S, FrameS, PsdSpanP ⇒ ReachS P Γ (affMacroFS ..).val). Builds. NEXT: completeness (EndPS).
- COMPLETENESS PLAN (template Complete7 phase1B_complete/compRunB_complete/inv_step; Complete3 blockB_complete):
  MComplete1S (pure): cv_identityG (any rhs u with Σδu=0), raWS_some (raS_core), bisectS_width/some,
  width small after bisectLenS, posPlay_transfer, length ≤ Σ regG, Sorted append. MComplete2S (state):
  reach_pos (heights stay >0), blockBS_complete (fuel (m+1)^10+1 via sepS + posPlay_ncardS), fastCore_complete
  (U flagged when ℓ≥0 via ncard_QfamS_ge + budget; Dv≠0 via chooseBS), compRunBS_complete (PD ⇒ sim finishes:
  posPlay_len_PD; else affine: exists_null/of_connected/primitive), phase1BS_complete, **affMacroFS_spec**.
- DONE: `SkewUG/MComplete1S.lean` (cv_identityG, lev_Dv_zero, raWS_some, bisectS_width/some, width_small,
  posPlay_transfer, sorted_append, length_le_regG, firedSumS_eq). Builds.
  NEXT: MComplete2S: reach_pos, ev_stateOfS, blockBS_complete, fastCore_complete, Dv_ne (chooseBS),
  simPBS_complete, compRunBS_complete, phase1BS_complete, affMacroFS_spec.
- DONE: `SkewUG/MComplete2S.lean` (reach_pos, ev_stateOfS(_le), **blockBS_complete**). Builds.
  NEXT: MComplete3S: cw_sort helper, Qfam_end_eq (t=1/|ℓ|), **fastCore_complete**.
- DONE: `SkewUG/MComplete3S.lean` (regG/playG_eq_of_mats, Qfam_end_eq, runWS_append, posPlay_append',
  flagXS_val, **fastCore_complete**). Builds. Lesson: never `set m := cs.length` (types depend on it → shadowed
  copies + whnf timeouts); use explicit names / `obtain ⟨U, hU⟩ : ∃ U, U = …`.
  NEXT: MComplete4S: Dv_ne (chooseBS), simPBS_complete, fastBS_complete, compRunBS_complete, inv_step,
  phase1BS_complete, **affMacroFS_spec**.
- DONE: MComplete4S part 1 (two_le_of_affS, Dv_exists_ne, Dv_firstD_ne, simPBS_complete, **fastBS_complete**).
  NEXT: compRunBS_complete, clSet_closed (fixpoint by card), posS unchanged off closed component, phase1BS_complete,
  affMacroFS_spec.
- DONE: MComplete4S: symC_congr, compRunBS_tpos, **compRunBS_complete**, clSet_closed, bil_zero_of_not_mem,
  posS_reach_off. Builds. NEXT: phase1BS_complete + affMacroFS_spec (append).
- DONE 2026-12-11: **affMacroFS_spec** (MComplete4S: phase1BS_complete + spec). CheckAxioms 54 lines all standard,
  no sorry. Macro = MPlayS MFamS MSepS MCompS MAlgS MCorrectS MComplete1S..4S. Status message to main next.
  Remaining: macro cost bound (cost_affMacroFS_le, polynomial in n, X, entry bits), accelPolyS.

## HANDOFF (SKEWAFF2 final, 2026-12-11)
**Built, standard axioms (CheckAxioms: 54 lines), no sorry:**
* Root test (committed by coordinator): FastFinS (`fastS_complete`), FoldCompS (`foldC_complete`, `foldT_complete`),
  RootTestCS (`progressS`, `rootTestS_iff`), RootTestCostS (`rootTestCS`, `rootTestCS_iff`, `cost_rootTestCS_le`,
  `cost_rootTestCS_poly` ≤ 10^8 (n+2)^35 (n+size X+2)), RootTestB (`rootTestCS_iff_cartan` for IsSymz d B).
* Symmetrizable fueled affine macro (NOT yet committed): MPlayS, MFamS, MSepS, MCompS, MAlgS, MCorrectS,
  MComplete1S–4S. Headlines `affMacroFS_reach`, `affMacroFS_spec` (symmetrizable `affMacroF_spec`: on FrameS
  (coroot-pairing GCM on S, (u,u) ∣ 2(u,z), positive heights), PsdSpanP on P ⊆ S, heights ≥ h_min > 0,
  0 < ev φ (Γ y) ≤ h_min·2^X: ReachS ∧ EndPS).
**NOT done:**
1. Cost bound of `affMacroFS` (template Affine/Cost.lean + CostF.lean + CostPoly.lean). Plan: (a) structural:
   phase1BS ≤ n·(4n^5+n²+compRun), simPBS ≤ ((m+1)^8+1)(tposCS + 4n³+4), fastCore ≤ rcS + flag + k·(rcS+4+flag)
   + ((m+1)^10+1)(block step + flag) with k = bisectLenS U H; tposCS ≤ 4n³ + n(Co+2n); flagCS ≤ tposCS + Co.
   (b) bound k: U ≤ ((2^X+1)·4(m+1)^10·2·13(m+1)^10 + 3) (|Dv_i0| ≥ 1) or ≤ 1; H = sepBoundS ≤ poly(n)·max|p_j|·Dcap;
   |p_j| = |copG (Γc_j)(Γy)| ≤ 2|(Γc_j, Γy)| ≤ 2 n² a E (2^X+1) E via the budget invariant (template WB: Γ y = Γ0 y −
   Σ F_σ Γσ, Σ|F| ≤ 2^X). So k ≤ X + O(log(n a E)) + O(1). Honest charge: rcS n = 4·cFastS n (documented); consider
   proving the fuel×step formula bounds (coordinator note).
2. `accelPolyS` (port of AccelPoly.accel_run_poly): needs symmetrizable ACCEL-R (AccelRun/AccelSteps/AccelRoots/
   AccelConcrete/AccelUG/AccelCount ~3.5k lines template + St/PosSys/Weyl for symmetrizable cartan). New math:
   thick moves use the symmetric pairing α=(x,y) ≥ 2 and Euclidean division in rank 2; symmetrizable rank-2
   subsystems have Cartan [[2,−a],[−b,2]] (a=⟨x^∨,y⟩, b=⟨y^∨,x⟩, ab ≥ 4 infinite): chains alternate a,b
   (f_{k+2} = a f_{k+1} − f_k only after coroot normalization); AccelRoots `f2_bound` (h(αx−y) ≤ h(y)/4) must be
   redone. Abstract count AccelCount is generic (reuse). `red_ug` needs UG strategy with PSD macros = `ug_relS` +
   `affMacroFS_spec` (now available).
- Coordinator: macro committed; continue with macro cost, then accelPolyS; stop at building state near context limit.
- COST PLAN (file MCostS): reuse Affine.SmallV/bil_abs_le'/WB/WB.small/WB.init; cTpS n Co = 4n³+n(Co+2n),
  cFlS = cTpS+Co, VwS n a W = 2n²aW³+W (|copG u x| ≤ 2|bil u x|); WB.fireS; WB_stateOfS; cost lemmas simPBS,
  flagXS, bisectS, blockBS, fastCore (hyp: bisectLenS ≤ kB), fastBS (derive kB from nullOK Σδ ≤ Dcap, |p| ≤ 2n²aW²,
  W = E(2^X+1)), compRunBS, phase1BS, affMacroFS; then polynomial bound.
- DONE: MCostS part 1 (cTpS, cFlS, VwS, abs_ediv_le, abs_copG_le, cost_tposCS_small, cost_flagCS_small, WB.fireS,
  WB.stateOfS). Builds. NEXT part 2: cost_simPBS_le, cost_flagXS_le, cost_bisectS_le, cost_blockBS_le
  (hyp WB Γc rem ∨ rem = 0), cost_fastCore_le (hyp bisectLenS ≤ k).
- DONE: MCostS part 2 (cost_bisectS_le, cost_flagCS_WB, cost_simPBS_le, cost_flagXS_le, cost_blockBS_le, flOfS,
  tailOfS, fastCore_eq (rfl), cCoreS, cost_fastCore_le). Builds. Lesson: local `match` in a def elaborates to
  its own matcher; restate via named defs + `fastCore_eq := by unfold …; rfl`.
  NEXT (MCost2S): bisectLen_le (k bound from nullOK, |p| ≤ 2n²aW², W=E(2^X+1)), cost_fastBS_le, WB threading
  (simPBS_WB, pushW_one, left end within budget via bisectS_inv, blockBS_WB, fastBS_WB, compRunBS_WB),
  cost_compRunBS_le, cost_phase1BS_le, **cost_affMacroFS_le**, polynomial bound.
- DONE: MCost2S part A (UBS, HBS, kBS, Kper_mono, Dcap_mono, **bisectLen_le**; needs
  `attribute [local irreducible] Dcap Kper` to avoid whnf timeouts). Builds.
  NEXT part B: cost_fastBS_le, simPBS_WB, pushW_one, flagXS_budget, blockBS_WB, fastBS_WB, compRunBS_WB,
  cost_compRunBS_le, cost_phase1BS_le, cost_affMacroFS_le.
- DONE: MCost2S budget threading (simPBS_WB, flagXS_budget, blockBS_WB, spowTot_zero_fst, prefix_zero_fst,
  pushW_one, fastCore_WB, fastBS_WB, compRunBS_WB). Builds. NEXT: cost_fastBS_le, cost_compRunBS_le,
  cost_phase1BS_le, cost_affMacroFS_le (CFS n a E X Co).

- DONE 2026-12-11: macro cost. `SkewUG/MCostS.lean` (343 lines) + `SkewUG/MCost2S.lean` (494 lines):
  **cost_affMacroFS_le** (every input: Γin entries ≤ E, |G_ij| ≤ a, oracle calls on vectors with entries
  ≤ VwS n a (E(2^X+1)) cost ≤ Co ⇒ (affMacroFS G O S y X Γin P).cost ≤ CFS n a E X Co), via cost_fastCore_le,
  bisectLen_le (k ≤ kBS n X (PbS n a E X) = size(UBS·HBS)+1), WB threading (fastCore_WB/fastBS_WB/compRunBS_WB).
  CheckAxioms: 57 lines, all standard. No sorry.

## HANDOFF (SKEWAFF2 end of session, 2026-12-11) — for the successor
Done & committed/ready: root test (rootTestCS_iff, cost, _cartan); macro (affMacroFS_reach/_spec, committed);
macro cost (MCostS, MCost2S: cost_affMacroFS_le; NOT yet committed at time of writing).
**Optional small item:** a CostPoly-style closed polynomial bound for CFS (template Affine/CostPoly.lean):
  CFS ≤ C (n+2)^36 (Co+1) (X + size a + size E + 2) — needs size(UBS n X · HBS n Pb) ≤ X + size a + 2 size E
  + O(n) via size_mul_le / size_le_self (see RootTestCostS.size_mul_leS).
**accelPolyS — NOT started. Exact next lemma and map.** Template chain for `Accel.accel_run_poly` (AccelPoly):
  accel_run_poly ← accel_run_ug (AccelUG 673: red_ug, pd_play_length, accel_exists_ug, accel_poly)
  ← AccelRun 847 (fire_valid, macro_valid, red_one, play_two, red_two, accel_exists, accel_run)
  ← AccelConcrete 484 (St = {Γ // Valid}, thick_of_case2, f3, consecutive, accelr) ← AccelCount 158 (GENERIC,
  reuse as is: cost_le, pot_le, accel_count), AccelRoots 345 (chain_not_allpos, heights_ne, f2_bound) ← Rays 219
  ← Depth (Kac, Weyl), NoStuck (Axioms/Dyer, rank-2 case now proved) ; Descent (DStep, DInv; uses TheoremA,
  NoStuck, Deodhar–Dyer). Functional.lean: Generic, PosSys, WPos (skew, `IsRealRoot (cartan B)`).
  BLOCKER: no symmetrizable NoStuck/Descent/Depth/Rays exist (SkewSel has TheoremAS, ChamberS, InversionsS,
  TransportS; SkewP has SeedOrderS with IsWgenS). Port order: (1) PosSysS/GenericS over IsRealRoot (cartan B) with
  symmetrizer d (reuse SkewUG.isRR_iff_isRealRoot, IsRR.sign); (2) DepthS/NoStuckS (coroot reflections
  s_β x = x − ⟨β^∨,x⟩β; Dyer rank-2 for [[2,−a],[−b,2]]); (3) DescentS (DStep with ⟨γ_j^∨,γ_i⟩); (4) RaysS +
  AccelRootsS: NEW MATH — chain f(k+2) = α f(k+1) − f(k) becomes the alternating rank-2 recursion with a=⟨x^∨,y⟩,
  b=⟨y^∨,x⟩ (ab ≥ 4 for infinite dihedral); f2_bound h(αx−y) ≤ h(y)/4 must be re-proved; (5) AccelConcreteS/RunS
  (thick moves, Euclidean division α=2 → symmetrizable analogue), (6) AccelUGS red_ug with PSD macros: use
  `ug_relS` + `affMacroFS_spec`; pd plays: `play_lengthS`/`posPlay_len_PD`. First concrete lemma to write:
  `PosSysS` + `GenericS` defs and `posSysS_sign` (positive real roots of cartan B are the φ-positive ones).

---
# SKEWAFF3 (continuation, 2026-12-11): `accelPolyS`

## Goal
`accelPolyS`: symmetrizable `accel_run_poly` (ACCEL-R macro-step count ≤ nX + Σ_r ubd(r,B)(nX+1), run ends at
the simple system w0·Π). Unconditional (pattern lemma = `pattern_lemmaS` inside `ug_relS`).

## Design (SKEWAFF3) — new math
Notation: (u,v) = bil (symz d B) u v, ℓ(u) = rootLen, ⟨u^∨,v⟩ = (u,v)/ℓ(u) ∈ ℤ (real root u), s_u = reflMatS d B u.
* **Template macro fails.** The skew macro y ↦ ±(y − αx) (and `f2_bound`) is false for symmetrizable pairs:
  rank 2, A = [[2,−5],[−1,2]], d = (1,5), β₁ short, β₂ long, φ(β₁)=φ(β₂)=0.2; x = 4β₁+β₂ (h=1),
  y = 5β₁+β₂ (h=1.2) are positive roots, (x,y)=5, a=⟨x^∨,y⟩=5, b=⟨y^∨,x⟩=1, h(y)<a h(x) (sign change) but
  h(ax−y)=3.8 > h(y): the move RAISES the height. (The good move is x ↦ y−x = β₁, i.e. reflect the LOW root.)
  The normalized chain g_k = h_k/√ℓ_k satisfies g_{k+2} = √(ab) g_{k+1} − g_k, so "h(x)<h(y)" says nothing
  about the direction of the chain when ℓ_x ≠ ℓ_y.
* **New thick macro (uniform for finite/affine/hyperbolic pairs):** for a positive pair (Γi,Γj) the macro is a
  *rank-2 descent* on indices {i,j} (DSteps: replace one by ±s_other(it), height strictly drops) ending at an
  obtuse pair (β₁,β₂) (= canonical simple system of ⟨s_x,s_y⟩); it is *thick* if h(β₁)h(β₂) ≤ h(x)h(y)/2.
  Relational definition (no closed form needed for the count).
* **Rank-2 lemma (replaces f2_bound/F2/F3).** x,y ∈ P, (x,y)>0, terminal obtuse (β₁,β₂) reached by DSteps:
  x = p₁β₁+p₂β₂, y = q₁β₁+q₂β₂, p,q ∈ ℕ², p₁q₂−p₂q₁ = ±1 (Kac sign for the 2×2 GCM C₂ = (⟨β_i^∨,β_j⟩),
  `IsRR.sign`, + lattice tracking). Then h(x)h(y) ≥ (p₁q₂+p₂q₁)h₁h₂, so NOT thick ⇒ p₁q₂+p₂q₁ = 1 ⇒
  {x,y} = {β₁, qβ₁+β₂} (or swapped) with q ≥ 1 (positivity of (x,y), obtuse) and q h₁ < h₂. Hence
  (F3') not thick, h(x) ≤ h(y) ⇒ h(x) < h(y)/2;
  (F2') not thick, h(σ) ≤ h(y), p = ⟨σ^∨,y⟩ ⇒ h(y) > p h(σ) (as h(y) − p h(σ) = h₂ − q h₁ − ⟨β₁^∨,β₂⟩h₁ > 0).
  Constants unchanged (factor 2), so the step counts of the template carry over verbatim; `heights_ne` is not
  needed (F2'/F3' use ≤).
* **NoStuckS** (needed for the rank-2 descent to end obtuse): positive pair u,v ∈ P with no decreasing step
  means a h(u) ≥ 2h(v), b h(v) ≥ 2h(u) (so ab ≥ 4). Chain F_{k+2} = −s_{F_{k+1}}F_k = (c/ℓ_{k+1})F_{k+1} − F_k
  (c = (u,v) constant, ℓ alternates). Invariant I_k: (c/ℓ_{k+1})H_{k+1} ≥ 2H_k ⇒ H_{k+2} ≥ H_k and I_{k+1}
  (uses ab ≥ 4). So both chains (u,v,…) and (v,u,…) stay in P; s_u G_{j+1} = −F_j; even subsequence
  E_{m+2} = (ab−2)E_{m+1} − E_m with (E,E)=2ℓ, (E_m,E_{m+1}) = (ab−2)ℓ ⇒ injective (template chain_inj
  argument, T=ab−2 ≥ 2; T=2: arithmetic progression, E_1≠E_0 by linear independence) ⇒ infinitely many
  roots of P inverted by s_u: contradiction with `posSys_inv_finiteS`.
* **DyerS** (end state = w0 Π): as `dyer_simple_aux` with Gram coroot matrix A'_{ik} = ⟨Γ_i^∨,Γ_k⟩ = cartan B'
  (B' skew-symmetrizable, d' = ℓ(Γ_i)); `eq_one_of_nonneg` for symmetrizable via unfolding (Skew/UnfoldS:
  prod_liftW_phi, rotation sign argument as in realRootS_sign, then Kac.eq_one_of_nonneg for At).
* UG reductions: copy of UGStrategy.step with PSD test on S = D·A (`stepS`), runs satisfy `RelS.Step`, count by
  `ug_relS` (ubdS r B = r + (r+1)((r+1)^10(2·mexp 2310 B + 2))).

## Plan (SKEWAFF3 files, all in SkewUG/)
1. AccDescS: cpS, DStepS, DInvS (pos, unimod, gen via IsWgenS), DStepS.inv/ev_le, symmetrizable IsW facts,
   invW_finiteS, posSys_inv_finiteS.
2. NoStuckS: chains, nostuckS.   3. Rank2S: rank-2 descent existence, nonneg combos, F2'/F3'.
4. DyerS.   5. AccelS: StS, sysS, Psi, consecutiveS, accelrS.   6. AccelUGS: stepS/runS, red_ugS,
   accel_exists_ugS, accel_run_ugS, **accelPolyS**.

## Log (SKEWAFF3)
- Read COMMON, handoff, templates (AccelPoly/UG/Concrete/Roots/Count, Descent, Dyer, NoStuck heads). Design above.
- Script `docs/formalization-survey/skew/scripts/rank2_macro_check.py`: 17840 positive pairs in rank-2 GCMs
  (a,b) ∈ {(1,1)…(2,5)}, random heights: rank-2 descent always ends obtuse with x,y ∈ ℕβ₁+ℕβ₂ (det ±1), F2'/F3'
  never violated; the template macro raises h(y) in 580 cases, all non-symmetric (a≠b).
- DONE: `SkewUG/AccDescS.lean` (cpS, refl_eq, cpS_mul/pos_iff/self, DStepS, DInvS, inv_update_refl, DStepS.inv,
  .ev_le, .frame, isW_inv, isW_symz, invW_finiteS, posSys_inv_finiteS, isW_kprod, isW_reflMatS). Builds.
  Namespace `QuiverMutation.SkewUG.AccS`. NEXT: NoStuckS (chS chain, seq invariant, inj_of_rec, nostuckS).
- DONE: `SkewUG/NoStuckS.lean` (useqS, inj_of_rec, seq_inv, chS + chS_root/pair/len/rec/cp/cp_swap/ev/prod/two/
  pair2, refl_chS, **nostuckS** (u,v ∈ P, (u,v)>0, β-coefficient independence ⇒ some descent move lowers a height)).
  Builds, no sorry. (DepthS/RaysS not needed in the new design.) NEXT: Rank2S.
- DONE: Rank2S part 1 (OneStep/PairStep/R2, R2.props, li_of_unimod, finite_belowS, **exists_r2**). Builds.
  NEXT part 2: C2/e2/iota, sgcm_C2, Q_C2, back_step, coord_step, **r2_track**; part 3: r2_shape, f2S, f3S.
- DONE: Rank2S complete: C2/e2/iota, sgcm_C2, Q_C2, cop_C2, coord_step, back_step, **r2_track**, coord_nonneg,
  cpS_add_smul, **r2_shape**, **f3S** (not thick, h(x)≤h(y) ⇒ 2h(x)<h(y)), **f2S** (not thick, h(x)≤h(y) ⇒
  ⟨x^∨,y⟩h(x) < h(y)). Builds, no sorry. NEXT: DyerS (end state), then AccelS (sys/Psi/consecutive/accelr).
- DONE: `SkewUG/AccelS.lean` (StS, ThickMove, FireS, TPosS, sysS, PsiS, frames, psiS_thick/red, no_thick_pair,
  **consecutiveS**, **accelrS**). Builds. NEXT: AccelUGS: stepS/runS (strategy with PSD test on DA(gramS,lenS)),
  stepS_spec (RelS.Step), run_terminatesS, gramS/lenS/sgcm, MacroUGS/sysUGS/call_mapS, **red_ugS** (ug_relS),
  fire validity, measS, accel_exists_ugS; then DyerS + accel_run_ugS + accelPolyS.
- DONE: `SkewUG/AccelUGS.lean` (stepS/runS/stepS_spec/runS_terminates, gramS/lenS, FireNTS, MacroUGS, sysUGS,
  call_mapS, ubdS (2310), psdOn_singleS, cpS_sub_smul, fire_validS, sgcm_gramS, **red_ugS**). Builds.
  NEXT: (new file AccelRunS.lean) measS + accel_exists_ugS (template AccelUG.accel_exists_ug, thick case via
  exists_r2; Lp=0 case via no_thick_pair.2), then DyerS (eq_one_of_nonnegS by unfolding, dyer_simple_systemS),
  accel_run_ugS + accelPolyS (template AccelUG.accel_poly + AccelPoly).
- DONE: `SkewUG/AccelRunS.lean` (cntS, measS, measS_le/lt, play_frameS, **accel_exists_ugS**). Builds.
  NEXT: `SkewUG/DyerS.lean`: eq_one_of_nonnegS (unfold: W̃ = Kac.prod (At d B) (liftW d l); signs via
  Kac.realRoot_sign + rotation Pvec as in Skew.realRootS_sign `htrans`; Kac.eq_one_of_nonneg (isCartanLike_At h)
  At_neg; phi injective), gramB' (B'_ab = -A'_ab if a<b, A'_ab if b<a; cartan B' = A' = (cpS(Γa,Γb))),
  dyer_simple_auxS, conj lemma reflMatS (M v) = M s_v M⁻¹ (M ∈ W), dyer_simple_systemS. Then
  `SkewUG/AccelPolyS.lean`: accel_endS, accel_run_ugS, accelPolyS (template AccelUG.accel_run_ug/accel_poly).
- DONE: `SkewUG/DyerS.lean` (**eq_one_of_nonnegS** by unfolding, gramA/gramB, isSymz_gramB, cartan_gramB,
  cpS_colMat, refl_colMat, reflMatS_conjW, dyer_simple_auxS, **dyer_simple_systemS**) and
  `SkewUG/AccelPolyS.lean` (**accel_endS**, **accelPolyS**, heightS_ge_of_simple, ubdS_mono, usum_ubdS_le,
  **accelPolyS'**). CheckAxioms: 15 new #print axioms lines, all [propext, Classical.choice, Quot.sound]. No sorry.

## HANDOFF (SKEWAFF3 final, 2026-12-11)
**Built** (`lake build QuiverMutation.SkewUG.CheckAxioms`), namespace `QuiverMutation.SkewUG.AccS`, 2273 lines:
AccDescS 223, NoStuckS 387, Rank2S 462, AccelS 247, AccelUGS 394, AccelRunS 168, DyerS 276, AccelPolyS 116.
Headline `accelPolyS` (symmetrizable `accel_run_poly`): IsSymz d B, Generic φ, w0 ∈ W, P_φ = w0Δ⁺, h_min ≤ heights
of P_φ, H₀ ≤ h_min·B, valid start Γ (DInvS) with heights ≤ H₀ ⇒ ∃ complete run of `sysUGS` (PSD-macro reductions,
≤ ubdS r B macros modulo r vectors) ending at w0·Π (up to a permutation) with
c ≤ n·X + Σ_{r<n} ubdS(r,B)(n·X+1), X = log₂(H₀/h_min). `accelPolyS'`: c ≤ n log₂B + n·ubdS(n,B)(n log₂B + 1).
**Design deviation from the template (documented above):** the thick macro is the rank-2 descent of the pair to its
obtuse pair (relational, `ThickMove`), not y ↦ ±(y − αx) (false for symmetrizable pairs); F2/F3 → f2S/f3S with the
same factor 2. **Not done / open:** (1) the running time of one thick macro (the rank-2 descent of a pair) is not
analysed or bounded (an affine pair needs a closed-form Euclidean division to be fast) — only the macro-step count is
proved; (2) symmetrizable AccelCost/AccelImpl (computable version)
and the link to the decider entry (`accel_at_good` analogue) are not ported.

---
# SKEWAFF4 (2026-12-11): computable symmetrizable ACCEL-R

## Goal (SKEWAFF4)
(1) computable thick macro (rank-2 descent of a pair) with cost polynomial in log heights; (2) computable species
ACCEL-R `accelCS` (ports of AccelImpl/Reduce/ReduceProof/Loop/LoopProof/Cost/CostF) with correctness (agrees with a
`sysUGS` run, ends at w0·Π) and polynomial cost; (3) `accel_at_goodS` in input coordinates. Status msgs after (1), (2).

## Design (SKEWAFF4) — rank-2 descent on paper
Pair (x,y) = (Γa, Γb), c = (x,y) > 0, ℓx, ℓy lengths, p = ⟨x^∨,y⟩ = c/ℓx, q = ⟨y^∨,x⟩ = c/ℓy (p,q ≥ 1).
"A-move" = OneStep b a: y ↦ normPos(y − p x); "B-move" = OneStep a b: x ↦ normPos(x − q y).
* **Invariants.** A continuation (h(px − y) > 0, y' = px − y) keeps (x,y') = c and lengths, so p,q are CONSTANT along
  the descent; a flip (h(y − px) > 0) gives (x, y−px) = −c < 0: obtuse, descent ends. Flips are always lowering
  (|h_y − p h_x| = h_y − p h_x < h_y). Heights along the chain: H_{t+1} = c_t H_t − H_{t−1}, c_t ∈ {p,q} alternating.
* **Alternation.** After a continuation on a, the move on a again returns the old root (raising): never lowering.
  So every R2 path alternates indices; with nostuckS, at a positive state reached by a continuation on a, the
  b-move is lowering.
* **Uniqueness of the lowering move for pq ≥ 4:** both lowering ⇒ p h_x < 2h_y and q h_y < 2h_x ⇒ pq < 4.
* **Wild (pq ≥ 5): potential Ψ = h_a h_b.** Continuation on a into a positive state Γ' (then b-move lowering:
  c' h(a') < 2 h(b), c' = p_{ab}) gives h(a) = c h(b) − h(a') > (cc'/2 − 1) h(a') ≥ (3/2) h(a'), so
  Ψ(Γ') < (2/3) Ψ(Γ). Positive states have Ψ ≥ h_min², start Ψ ≤ (h_min Bn)², so positive state at step t ⇒
  (3/2)^t < Bn² ⇒ t < 4(log₂Bn + 1).
* **Finite (pq ≤ 3, T = pq − 2 ≤ 1):** three continuations impossible: h(A3) = T h(A1) − h(A0) ≤ h(A1) − h(A0) < 0.
  So at most 3 steps.
* **Affine (pq = 4): Euclidean jump.** w := 2x − q y, v := p x − 2y lie in the radical of (·,·) on ℤx+ℤy
  ((w,x) = 4ℓx − qc = 4ℓx − pqℓx = 0, (w,y) = 2c − 2qℓy = 0; same for v), qv = 2w, pw = 2v (so h(v), h(w) same sign).
  Double step (A then B) maps (x,y) ↦ (x+w, y+v) and fixes w,v; after m double steps (x+mw, y+mv). Each move:
  s_X(Y) = Y − pX = −(y+(m+1)v), s_{Y'}(X) = X − qY' = −(x+(m+1)w) (Y' = y+(m+1)v). If h(w) < 0 go "down" (A first):
  m* = max{m : h(x+mw) ≥ 0 ∧ h(y+mv) ≥ 0} = min(⌊h(x)/−h(w)⌋, ⌊h(y)/−h(v)⌋) (binary search, monotone linear
  predicates); all 2m* moves are lowering continuations (h(v),h(w) < 0). Finish at (X,Y) = (x+m*w, y+m*v):
  A-move: flip if h(Y − pX) > 0 (end (X, Y−pX)); else continuation Y' = pX − Y and (maximality) h(X+w) < 0, so the
  B-move is a flip: end (X − qY', Y'). If h(w) > 0, swap roles (w' = 2y − px = −v). h(w) = 0 contradicts nostuckS.
  Bound: maximality gives −h(w) > h(X) ≥ h_min or −h(v) > h(Y) ≥ h_min, so m* < h/h_min ≤ Bn: search on [0, Bn].
  Entries: |q| ≤ 4, so queried vectors have entries ≤ E(1 + 6Bn).
* **Thick test is well defined (needed for `hasThick` = ∃ end):** all obtuse ends of R2 from Γ have the same height
  product: forward-tracking coords of the R2 path Γ→Γ'' in the basis of another end Γ' (coord_step), nonneg
  (coord_nonneg), det ±1 (unimod), so h(Γ''a)h(Γ''b) ≥ (ad+bc) h1h2 ≥ h1h2; symmetric ⇒ equal.
* **Computable macro `r2C`:** if (x,y) ≤ 0: Γ. If pq = 4: sign h(w) → affine jump (+finish) on (i,j) or (j,i).
  Else generic loop (fuel F = 4(log₂Bn+1)+3, cap check each iteration): pick a lowering move (oracle: 0 < c h(·) <
  2h(·)), stop at obtuse. Cost O(F(Co + n²)) + O(log Bn (Co + n)).

## Log (SKEWAFF4)
- Script `skew/scripts/rank2_fast_check.py`: 11232 positive pairs in 13 rank-2 GCMs, all checks pass (unique lowering
  move for pq ≥ 4, Ψ-decay 2/3 for pq ≥ 5, ≤ 3 steps for pq ≤ 3, affine radical/jump = R2 end, m* < H/h_min,
  all R2 ends have equal height product, fast algorithm returns an R2 end).
- DONE `SkewUG/R2MathS.lean` (Low, mv, Cont, low_iff, oneStep_mv, pairStep_mv, bil_lin, mv_flip, mv_cont,
  cont_bil/_bil_self/_cp, cont_not_low, wild_decay, finite_three, r2_track_fwd, **r2_prod_le**, **thick_iff_end**).
- DONE `SkewUG/R2CompS.lean` (lowC, mvC, loopR2C, sFuel, affSearchC, affC, **r2C**, thickR2C; val_lowC, val_mvC,
  stepV, iterate_fix, **val_loopR2C**). NEXT: R2CorrectS (trace of stepV: R2 + obtuse after fuelR2 Bn; affine
  correctness; r2C_correct), then R2CostS.
- DONE `SkewUG/R2CorrectS.lean` part 1 (copG_symz, cont_low, fuelR2, kap, low_of_pos, stepV_eq, stepV_spec,
  stepV_R2, iter_R2, iter_inv, pos_succ, pos_le, wild_trace, finite_trace, **trace_obtuse**). NEXT: affine part
  (new file R2AffS.lean: radical lemmas, J/Mid, J_step, m*, search val, finish ⇒ aff_correct), then r2C_correct.
- DONE `SkewUG/R2AffS.lean` (wA, vA, Jst, aff_rad, aff_bil, aff_cp, aff_id1/2, aff_hv, aff_step1/2, aff_reach,
  aff_yroot/xroot, mstar, aff_char, **aff_correct**: affC returns an obtuse R2 end when heights ≤ h_min·Bn ≤ h_min·R).
  NEXT: R2MainS (r2C_correct: dispatch obtuse/affine both directions/zero-sign impossible/loop; thickR2C_iff), R2CostS.
- DONE `SkewUG/R2MainS.lean` (**r2C_correct**, **thickR2C_iff**) and `SkewUG/R2CostS.lean` (cLoop, cAff, cR2, VL, VA,
  VR, small_add, copG_abs_le, small_cvec, cost_lowC/mvC, small_mvC, **cost_loopR2C**, small_loopR2C, small_affvecs,
  **cost_affC**, small_affC, abs_le_four_of_mul, **cost_r2C_le**, **small_r2C**, **cost_thickR2C_le**, **cR2_le**:
  cR2 n Co Bn (fuelR2 Bn) ≤ 100(log₂Bn+2)(n²+n+Co+1)). `CheckAxiomsAff4.lean`: 13 checks, all standard.
  ITEM 1 COMPLETE (R2* files: 1550 lines). Status message 1 sent.
- NEXT (item 2): port AccelReduce/ReduceProof (species reduceCS with affMacroFS; PRun with RelS.Step on gramS/DA),
  AccelLoop/LoopProof (accelCS with thickR2C/r2C; follows a sysUGS run), AccelCost (cost_accelCS_le).

## Plan item 2 (SKEWAFF4) — species computable ACCEL-R (namespace QuiverMutation.SkewUG.AccS)
Template chain: AccelImpl(198)/AccelReduce(112)/AccelReduceProof(558)/AccelLoop(136)/AccelLoopProof(490)/AccelCost(609)/
AccelCostF(35). Species differences: positions are coroot pairings `posS G Γ y σ = copG G (Γσ) (Γy)` (MPlayS; =cpS
on valid states by `copG_symz`), firing `fireAtS`, T-test `tposCS` (val_tposCS ↔ MPlayS.TPosS = AccelS.TPosS on valid
states), PSD macro block = `affMacroFS G O S y X Γ P` (affMacroFS_spec: ReachS inside P + EndPS; cost_affMacroFS_le),
no simBlock needed. PSD test: `UGTest.psdTest (gramR G Γ S)` — gramR G Γ S σ τ = bil G (Γσ)(Γτ) = DA(gramS,lenS)
on valid states (rootLen·cpS = bil). Thick: `thickR2C` + `r2C` (item 1).
Files: (a) `RedCS.lean`: selS (least positive node of T by posS), reduceCS (budget recursion: cap → tposCS → select i
→ Γ1 = fireAtS Γ y i → psdTest(insert i P) ? affMacroFS Γ1 (insert i P) : (P:=∅)) ; (b) `RedProofS.lean`: PRunS
(states g : ℕ → StS, cfg = ⟨cpS-positions, h(y), P, mac⟩, RelS.Step (gramS Γ0 S) (DA ..) (hgtS Γ0 S) at each
single firing), snoc/append (affMacroFS ReachS ⇒ firings with mac=true, i ∈ P), sel count ≤ ubdS via `RelS.ug_relS`,
**reduce_correctS**: val = some (Γ',k), Steps (MacroUGS S y) k Γ0 Γ', TPosS Γ', k ≤ ubdS; (c) `AccelCS.lean`:
findC/allPairs reuse (Accel.findC, Accel.allPairs), thickPairCS (pair in I, i≠j, bil>0 → thickR2C), topC reuse
(Accel.topC, ltC), accelCS (same recursion as Accel.accelC, thick step Γ1 := r2C val); (d) `AccelCSProof.lean`:
accelVS unfold lemmas, accel_implS (follows a sysUGS Call; needs thickR2C_iff, r2C_correct, reduce_correctS),
accel_implS_poly (template accel_impl_poly with accelPolyS pieces); (e) `AccelCSCost.lean`: cost_reduceCS_le,
cost_accelCS_le (template cIter recursion), closed polynomial bound.
- DONE `SkewUG/PsdTestS.lean` (namespace QuiverMutation.SkewUG: allVecsM, mem_allVecsM, hasWitnessM(_iff), **psdTestS**,
  **npsd_of_witnessS** (x_i = v_i·∏d/d_i), psdOn_mono', **psdTestS_iff**: SGCM A d ⇒ psdTestS A P ↔ PSDon (DA A d) P).
  NOTE for reduceCS: use `psdTestS (gramCS G Γ S) ((insert i P).subtype (· ∈ S))` with the computable firing matrix
  gramCS G Γ S σ τ := copG G (Γσ) (Γτ) (= gramS on valid states via copG_symz); SGCM via sgcm_gramS (AccelUGS).
  Cost: charge psdCostS r := (r+1)^12 * 2310^10 per test (template psdCost uses 231^10).
- DONE `SkewUG/RedCS.lean` (selCS, gramCS, psdCostS, **reduceCS**, selCS_some/none). Builds.
  NEXT: `RedProofS.lean`: cfgOfS, PRunS (+sel/nil/snoc/sel_snoc), SameS, posS_eq (copG_symz), tpos_iffS, fire_stS
  (fire_validS), step_of_fireS (cpS_sub_smul), append_reach (induction on MPlayS.ReachS, also yields
  ReflTransGen FireNTS), height_le, psdSpan_iff (PsdSpanP symz Γ P' ↔ PSDon (DA gramS lenS) P'.subtype),
  frame_of (FrameS symz from valid+obtuse S), psd_iffS, reduce_specS (carries ∃ j, k' = k + j ∧ Steps MacroUGS j),
  sel_leS (ug_relS + sgcm_gramS), **reduce_correctS** (hyp: h(Γ0 y) ≤ hmin·2^X and ≤ hmin·Bn, budget > ubdS).
- DONE `SkewUG/RedRunS.lean` (cfgOfS, posS_eq, fireAtS_eq, tposS_iff, PRunS (+sel, nil, snoc, simp lemmas, sel_snoc),
  SameSS, sameS_fire, tpos_iffS, step_of_fireS, not_sel_of_blockS, mem_subtype_iffS, **append_reach** (ReachS ⇒ run
  extension + ReflTransGen FireNTS), PRunS.height_le). Builds.
  NEXT `RedProofS.lean`: bil_sum, psdSpan_iff, frame_ofS, psd_iffS, reduce_specS, sel_leS, reduce_correctS.
- DONE `SkewUG/RedProofS.lean` part 1 (bil_sum2, Q_gramS, psdSpan_iff, frame_ofS, gramCS_eq, subtype_insertS,
  gramS_same, macro_resetS, macro_blockS, **reduce_specS**). NEXT: sel_leS (ug_relS), reduce_correctS.
- DONE `RedProofS.lean` complete: PRunS.sel_leS, **reduce_correctS** (budget > ubdS |S| Bn ⇒ reduceCS returns (Γ',k),
  Steps (MacroUGS S y) k Γ0 Γ', TPosS Γ', k ≤ ubdS; hyps: obtuse S at Γ0, y ∉ S, h(Γ0 y) ≤ hmin·2^X and ≤ hmin·Bn,
  cap true on valid states below Γ0). REDUCE stage of item 2 DONE.
  NEXT: `AccelCS.lean` (thickPairCS/findThickCS via Accel.findC/allPairs + thickR2C; accelCS = template accelC with
  r2C for the thick step and reduceCS (budget Ub+1) for episodes); `AccelCSProof.lean` (accelVS unfold lemmas,
  accel_implS following a sysUGS `Accel.Call`, template AccelLoopProof.accel_impl; accel_implS_poly); cost file.

## HANDOFF (SKEWAFF4 final, 2026-12-11)
**Built** `lake build QuiverMutation.SkewUG.CheckAxiomsAff4` (25 #print axioms, all ⊆ [propext, Classical.choice,
Quot.sound]; no sorry/native_decide/axiom). 13 new files in SkewUG/ (3017 lines incl. check file), nothing renamed,
restated or retired; no upstream edits.
* Item 1 DONE: R2MathS/R2CompS/R2CorrectS/R2AffS/R2MainS/R2CostS — `r2C` (fast rank-2 macro: affine Euclidean jump,
  generic loop for finite/wild), `r2C_correct`, `thickR2C_iff` (via `r2_prod_le`: all obtuse ends have the minimal
  height product), `cost_r2C_le`, `cR2_le` (≤ 100(log₂Bn+2)(n²+n+Co+1)).
* Item 2 DONE: PsdTestS (`psdTestS_iff`, species PSD test), RedCS/RedRunS/RedProofS (`reduceCS`,
  `reduce_correctS`), AccelCS/AccelCSProof (`accelCS`, `accel_implS`, `accel_implS_poly`), AccelCSCost
  (`cost_reduceCS_le`, `cost_accelCS_le`, `cost_accelCS_capOK`).
* **Item 3 (accel_at_goodS) NOT started.** Recommended route (no transport of the algorithm needed): run `accelCS`
  in INPUT coordinates as the algorithm for the input matrix itself: pairing `G_in = symz d' B'` (check
  `companionS d' B' + (companionS d' B')ᵀ = symz d' B'` and IsTransportS: `Lᵀ companionS d0 B0 L = U`, so
  `G_in = Lᵀ symz d0 B0 L`), functional ψ = η φ∘L (`hψ` of accel_input_good_atS), oracle `O : Oracle ψ`.
  Then apply `accel_implS_poly` with (d', B', ψ): needs (a) real roots of cartan B' ↦ real roots of cartan B0 under L
  (bijection: W-equivariance from IsTransportS.2.2 `IsWgenS`, conjugation `reflMatS_conjW`/`isW_inv` in AccDescS/
  DyerS), hence Generic B' ψ, PosSys B' ψ = L⁻¹ PosSys B0 φ; (b) PosSys B' ψ = WPos B' w0' for some w0' ∈ W(B')
  (w0' = L⁻¹ w0 L-type conjugate, or avoid by proving the needed `posSys_inv_finiteS`/`finite_belowS` facts
  directly through L); (c) start state `fun a => normPos ψ (simple a)` is DInvS for B' (simple roots; unimod; gen);
  (d) hmin/H0 from accel_input_good_atS (hsimple, hH, hBn: heights in the ψ frame = η·heights in the φ frame).
  End: apply `dyer_simple_systemS` (B0 frame) to `fun i => L *ᵥ Γ'_i` (bil invariance under L, roots in PosSys
  B0 φ, gen/unimod transported) to get `L Γ'_i = w0 e_{π i}` — exactly the hypothesis of `cert_stageS`'s
  `certStageCS … Γ = true`. Cost: `cost_accelCS_capOK` with entry bounds of input-frame states (E from the cert
  stage caps, `BnCS`). If (b) is hard, the alternative is a species `AccelTransport` (tr L of every primitive incl.
  `affMacroFS` — much longer).

---
# SKEWAFF5 (2026-12-11): item 3 `accel_at_goodS` (computable ACCEL-R in input coordinates, with cost)

## Goal (SKEWAFF5)
From `cert_stageS` data (ψ = σs·psiF(...) = η φ_u∘L, w0, hh, |ψ(e_a)| ≤ η hh BnCS): `accelCS` run in INPUT
coordinates (pairing G' = C + Cᵀ, C = companionAtS d B' σ, oracle O' for ψ) returns Γ'' with L Γ''_i = w0 e_{πi},
cost ≤ explicit polynomial in n, size β, size D (times the oracle cost).

## Design decision (SKEWAFF5)
The handoff's "run accelCS as the algorithm for B' itself" does NOT work: G' = Lᵀ symz(d0,B0) L is a quasi-Cartan
companion (signed off-diagonal entries), not `symz d' B''` of a symmetrizable GCM, and the root theory of `AccS` is
hard-wired to `cartan B`. So the fallback is used: species port of `AccelTransport` + `Affine/TransportF`
(value naturality of every primitive under `Accel.FrameChange (symz d0 B0) G' L φ ψ η`, reusing `Accel.tr`,
`lin_tr`, `quad_tr`, `normPosC_tr`, `ltC_tr`, `topC_tr`, `findC_congr`, `Oracle.ofSpec`).
Files: `SkewUG/TransportS.lean` (copG/posS/fireAtS/tposCS/flagCS/compRS/posVS/stateOfS + MAlgS chain →
`affMacroFS_tr`), `SkewUG/TransportAccS.lean` (R2: lowC/mvC/loopR2C/affSearchC/affC/r2C/thickR2C; RedCS: selCS/
gramCS/reduceCS; AccelCS: thickPairCS/findThickCS/**accelCS_tr**), then `SkewUG/AccelInputCS.lean`
(species accel_input_run, caps in input coords, **accel_at_goodS** + cost).

## Log (SKEWAFF5)
- DONE `SkewUG/FrameTrS.lean` (stateOfS_tr, bisectS_congr, copG_tr, posS_tr, fireAtS_tr, tposCS_tr, flagCS_tr,
  compRS_tr, posVS_tr, selCS_tr, simPBS_tr, flagXS_tr, blockBS_tr, flOfS_tr, tailOfS_tr, fastCore_tr, fastBS_tr,
  compRunBS_tr, compOfS_tr, phase1BS_tr, **affMacroFS_tr**) and `SkewUG/FrameTrAccS.lean` (lowC/mvC/affSearchC/affC/
  loopR2C/r2C/thickR2C_tr, selCS_trR, gramCS_tr, reduceCS_tr, thickPairCS_tr, findThickCS_tr, **accelCS_tr**). Build.
  NEXT `SkewUG/AccelInputCS.lean`: frame_ofS (symz_eq_companionS_add), entry_bound_inS/hcap_inS (isW_inv instead of
  exists_inv), accel_input_runS (accel_implS_poly + accelCS_tr, cap = capOK E ∘ tr Tinv), accel_at_goodS.
- DONE `SkewUG/AccelInputCS.lean` part 1: frameChange_ofS (NB `frame_ofS` already exists in RedProofS), coord_root_leS,
  entry_bound_inS, hcap_inS, **accel_input_runS**. Builds. Status message 1 sent.
  NEXT: accel_at_goodS (params X = size Bn, E = eS n Bn = Bn·n!·max(1,Bn)ⁿ, R = Bn, F = fuelR2 Bn, Ub = ubdS n Bn,
  budget budS n Bn = n·size Bn + n(ubdS n Bn + 1)(n·size Bn + 1)), then cost (cost_accelCS_capOK + closed bound).
- DONE `AccelInputCS.lean` part 2: eS, budS, usum_ubdS_succ_le, logb_le_size, **accel_at_goodS** (data of cert_stageS ⇒
  input-frame accelVS with explicit params returns Γ'' with L Γ''_i = w0 e_{πi}). DONE `SkewUG/AccelCertS.lean`:
  **accel_cert_stageS** (cert_stageS + accel_at_goodS: ∃ rp rm σs ε j, ∀ oracle O' of ψ_j, run returns Γ'' and
  StOk ⇒ certStageCS … Γ'' = true). Both build.
  NEXT (cost): `SkewUG/AccelGoodCostS.lean`: entry bound a of C+Cᵀ (aS D β = 2D(β+1)), V := qV+VR+VwS(VL·(2^X+1)),
  cost_accel_at_goodS via cost_accelCS_capOK; then closed polynomial bound in Z = n + size β + size D (+3).
- DONE `SkewUG/AccelGoodCostS.lean`: aS β D = 2D(β+1), VaccS, cAccS, abs_gram_le, **cost_accel_at_goodS** (cost on every
  input ≤ cAccS n (aS β D) Bn Co for oracles costing ≤ Co on Small (VaccS …) vectors). Builds.
  NEXT `SkewUG/AccelGoodPolyS.lean`: Bd bit bounds (bd_kBS, size_VaccS via Caps.Bd calculus; 2^size m ≤ 2m+1),
  then PB/PC calculus (X ≤ c Z^k (Co+1), Z = n + size β + size D + 3) for cAccS n (aS β D) (BnCS n β D) Co.
- DONE `AccelGoodPolyS.lean` part 1: bd_of_le, bd_const, bd_powN, two_pow_size_le, size_of_bd, bd_pieces,
  **size_kBS_good** (≤ 1706(n+1)⁵(s+1)), **size_VaccS** (≤ 4584(n+1)⁵(s+1)). Builds. (Lesson: never give an
  expected type with numeral constants to a Bd/PB chain — `have := chain; exact this`, else maxRecDepth.)
  NEXT part 2: PB/PC calculus, cAccS_le: cAccS n (aS β D) (BnCS n β D) Co ≤ 10^50 · Z^80 · (Co+1),
  Z = n + size β + size D + 3 (cFastS = 240N³³+1144N³²+120N²³+216N²²+120N¹³+108N¹²+11N¹¹+11N³+141N²+35N+3 ≤ 2149 Z³³).
- DONE `AccelGoodPolyS.lean` part 2: PB/PC calculus, cFastS_eq, pb_*/pc_* lemmas (generic Bn — a `set Bn := BnCS…`
  inside one big proof timed out at whnf even with 4M heartbeats; generic lemmas fixed it), **cAccS_le**
  (cAccS n (aS β D) (BnCS n β D) Co ≤ 10⁵⁰·Z⁸⁰·(Co+1), Z = n+size β+size D+3), **cost_accel_goodS_poly**. Builds.
  NEXT: CheckAxiomsAff5.lean, final journal HANDOFF, report.

## HANDOFF (SKEWAFF5 final, 2026-12-11)
**Built** `lake build QuiverMutation.SkewUG.CheckAxiomsAff5` (15 #print axioms, all [propext, Classical.choice,
Quot.sound]; no sorry/native_decide/axiom). 7 new files in SkewUG/ (1230 lines incl. check file): FrameTrS 224,
FrameTrAccS 181, AccelInputCS 266, AccelCertS 43, AccelGoodCostS 71, AccelGoodPolyS 421, CheckAxiomsAff5 24.
Nothing renamed/restated/retired; no upstream edits.
* Route: species port of AccelTransport (+ Affine/TransportF): `affMacroFS_tr`, `r2C_tr`, `reduceCS_tr`, `accelCS_tr`
  under `Accel.FrameChange (symz d0 B0) (C+Cᵀ) L φ ψ η` (`frameChange_ofS`, from `Lᵀ companionS d0 B0 L = C`).
  (Running accelCS "for B' itself" is impossible: C + Cᵀ is a signed quasi-Cartan companion, not symz of a GCM.)
* `accel_input_runS` (species accel_input_run), caps in input coords `entry_bound_inS`/`hcap_inS`.
* **`accel_at_goodS`**: data of `cert_stageS` (SeedHypsS, Generic φ, w0, PosSys = WPos w0, heights ≥ hh, ψ = η φ∘L,
  |ψ(e_a)| ≤ η hh Bn) + any `O' : Oracle ψ` ⇒ `accelVS (C+Cᵀ) O' (size Bn) (capOK (eS n Bn)) Bn (fuelR2 Bn) (ubdS n Bn)
  (budS n Bn) univ (normPos ψ ∘ e) = some (Γ'', rest)` with `L Γ''_i = w0 e_{πi}`.
* **`accel_cert_stageS`** (cert_stageS + accel_at_goodS, Bn = BnCS n β D): ∃ rp rm σs ε j (signs, j ≤ 2n), ∀ oracle of
  ψ_j = σs·psiF(adjC(coxeterAtS B' σ)) rp rm ε (2n+1) j t: the run returns Γ'' and StOk ⇒ certStageCS … Γ'' = true.
* Cost: `cost_accel_at_goodS` (≤ cAccS n (aS β D) Bn Co on every input, oracle cost ≤ Co on Small (VaccS …));
  **`cAccS_le`**: ≤ 10⁵⁰·Z⁸⁰·(Co+1), Z = n + size β + size D + 3; `cost_accel_goodS_poly` (combined);
  `size_VaccS` (query entries ≤ 2^(4584(n+1)⁵(s+1))), `size_kBS_good`.
**Not done (for M5 `mutationAcyclic_in_P_S`):** a computable exact `Oracle ψ_j` for the species grid functional with
a polynomial cost bound Co on vectors of bit size ≤ 4584(n+1)⁵(s+1) (skew analogue: E2E A_N6Oracle /
DecideWildCost.cost_rawO_lin), the start vectors via `normPosC` (value = normPos ψ, `Accel.val_normPosC`), and the
decider assembly over seed orders/grid indices.
