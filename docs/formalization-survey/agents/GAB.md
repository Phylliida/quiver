# GAB journal

## Goal
1. BGP reflection functors S_k^± for sink/source k of a finite acyclic quiver over a field; adjunction/inverse on reps
   without simple S_k summand; dimension vector effect = simple reflection s_k.
2. Gabriel's theorem: connected finite quiver finite rep type iff underlying graph ADE; indecomposable dim vectors <->
   positive roots of Tits form, independent of orientation and field.
3. Kac's theorem (blueprint first: docs/formalization-survey/gab/KAC-BLUEPRINT.md; message coordinator; then formalize).
Lean dir: lean/QuiverMutation/Gabriel/. Docs: docs/formalization-survey/gab/.

## Current state
- 2026-12-07 (end of first session): Parts 1 (BGP functors + adjunction) and 2 (Gabriel's theorem) COMPLETE,
  standard axioms. Kac (part 3): K1 (orientation independence of orbit counts over F_q), K0 (Δ⁺ basics),
  step (3) (BGP bijection of indecomposable isoclasses), S1 (Krull–Schmidt) COMPLETE. Next: S2 (see "S2 detailed
  design" at the end), then S3–S6 (KAC-BLUEPRINT.md §5). Part (c) = KACPAR (not to start).
- Build/check: `cd lean && lake build QuiverMutation.Gabriel.CheckAxioms` (36 headline theorems).

## Plan
(see docs/formalization-survey/gab/PLAN.md once written)

## Log
- 2026-12-07: created dirs and journal.
- 2026-12-07: PLAN.md written (docs/formalization-survey/gab/PLAN.md). Design: reuse ST.Rep for arbitrary B0
  (arrow counts toNat). Basic.lean BUILT (IsIndec via direct sums + isIndec_iff_idem, FiniteType,
  not_finiteType_of_seq, Rep.recast, iso_simple_of_dimv, simpleRep_isIndec, ucount/UConnected/titsQ/IsDynkinGraph).
- Reflection.lean BUILT: IsSinkRefl v B R (toNat relation), reflVec, Sp/Sm (abbrev; vertex spaces = submodule
  spSub of V_j × inSp / quotient by smSub of W_j × outSp, no type-level ifs), dimv_Sp, dimv_Sm.
- Next: ReflMorph.lean (arrEquiv τ : InArr B v ≃ OutArr R v, Sp.map/Sm.map + functoriality, counit
  ε : Sm Sp V → V (Φ_j = p.1.1 + Ψ_j y), unit η : W → Sp Sm W, bijective via injective/surjective + dims),
  then ReflIndec.lean (hIn onto for indec ≠ S(v) via Pi.single v π idempotent; Sp/Sm preserve indec via
  faithfulness), then adjunction (triangle identities).
- ReflMorph.lean BUILT (arrEquiv, InArr.ne/OutArr.ne, Sp.map/Sm.map + id/comp/zero).
- ReflIso.lean BUILT (spArr_v_ne etc unfolding lemmas, hOut_Sp_injective, hIn_Sm_surjective, counit smsp + smspIso
  [hIn onto], unit spsm + spsmIso [hOut inj], RepIso.ofBij, bij_of_surj_dimv/bij_of_inj_dimv).
- ReflIndec.lean BUILT (finrank_le_one_of_idem, dimv_eq_simple_of_concentrated, hIn_surjective_of_indec,
  hOut_injective_of_indec, Sm.map_inj/Sp.map_inj, Sp_isIndec, Sm_isIndec, dimv_Sp_ne_simple, stepPlus, stepMinus).
  Gotcha: IsCompl.projection is `Submodule.IsCompl.projection` (use full name). `include hr in` needed when hr
  only used in proofs.
- Next: Coxeter.lean (skew reflVec = Kac.r (cartan B), periodic admissible sequence from topological order,
  PD lemma), Dynkin.lean (forward process; Gabriel ⇐ + roots). Adjunction later (Adjunction.lean).
- Coxeter.lean BUILT: negRC + isSinkRefl_negRC, reflVec_eq_r (skew sink: reflVec = Kac.r (cartan Q)),
  SinkSeq structure (Q, ks, Q0, skew, sink, next, period, cover, inj) + sinkSeq_of_upper/exists_sinkSeq
  (skew acyclic, n>0), xs (vector process), radical_of_fixed, exists_not_nonneg (PD ⇒ process leaves ℕⁿ),
  eq_simple_of_exit (PD root first exit is e_v).
- Next: Dynkin.lean (Sm.mapIso; induction on exit time: indec ⇒ root & unique; existence by Sm backwards;
  finite type).
- Dynkin.lean BUILT: Sm.mapIso/Sp.mapIso, root_and_unique (induction on exit time), root_and_unique_B,
  exists_indec_of_root, finiteType_of_posDef (for SinkSeq B + PD cartan B). CheckAxioms.lean created.
- Next: Infinite.lean (extZero from full subquiver submatrix f f; Jordan family; defect argument),
  Classify.lean, Main.lean, Adjunction.lean.
- Coordinator: option (a) approved: import FiniteType/Leaf, LeafD, LeafE read-only (frozen); build own
  TwoFinite-free dichotomy. Asked to also keep Basic/DynkinPD/Connect/Graph names stable. No other FiniteType imports.
- SinkSeq gained field Qper. Defect.lean BUILT: HasIndecSeq (+not_finiteType, recast), eulerF, eulerF_reflVec
  (sink reflection isometry), defect_succ/sink/source, fwd process, hasIndecSeq_of_radical (skew acyclic B with
  SinkSeq, δ>0 radical ⇒ infinitely many indecs, any field).
- Next: Infinite.lean: extZero (full subquiver) + HasIndecSeq transfer; Jordan family (shiftJ, jordan_idem,
  jordanRep indecomposable under connectivity of non-designated arrows).
- Infinite.lean BUILT (extZero from full subquiver, extZero_isIndec, extZero_dimv, HasIndecSeq.of_submatrix).
- Jordan.lean BUILT (shiftJ, idem_of_comm_shift, jordanRep, NDAdj, jordanRep_isIndec, hasIndecSeq_jordan).
- KEY SIMPLIFICATION: Jordan family on the WHOLE connected quiver with any non-bridge designated arrow
  (loop / one of a multi-edge / edge to 2nd neighbour of new leaf vertex) — no chordless cycles needed.
- Classification plan (Classify): Claim(n): skew connected B ⇒ Dynkin(B) ∨ ∀k, HasIndecSeq k B, by leaf
  induction (FZFT exists_relabel_connected_restrict). Last vertex: |entry|≥2 ⇒ Jordan; ≥2 nbrs ⇒ Jordan;
  1 nbr ⇒ leafQ X n u (FZFT abs lemmas, E-case data copied since private) ⇒ Dynkin or Euclidean embedding
  (et6/et7/et8/dtil, δ explicit) ⇒ defect on subquiver (acyclic via height extension from H).
- Acyclicity of Dynkin orientations: parent function par (A: i-1; D: n-1↦n-3; E: n-1↦n-4) + signed height;
  FNPair-style isAcyclic_of_height (ℤ height, copied).
- Acyclic.lean BUILT (isAcyclic_of_zheight, par/gr_iff, sdist, isAcyclic_of_orientation [Dynkin orientations
  acyclic], isAcyclic_addLeaf).
- Euclid.lean BUILT (HasNullRoot; et6/et7/et8 by decide; hasNullRoot_dtil m≥4 parametric; hasIndecSeq_of_embed).
- NOW: Classify.lean = leaf_dich (A via FZFT abs_leafQ_A_* + rev; D via abs_leafQ_D_zero/swap/D_E, permD4,
  fD4, fE8D, fDt; E: 21 concrete cases, data copied from FZFT LeafE private lemmas) + classify induction
  (IsDynOrient B ∨ ∀k HasIndecSeq k B) with Jordan cases (b1) |r a|≥2, (b2) two nbrs, (b3) leaf.
  Then Main.lean (general B0: loops/multi-edges via Jordan; skew version; gabriel iff; roots).
- LeafDich.lean BUILT (LeafGood/LeafBad, leaf_transfer, leafA, leafD, leafE6/7/8 (decide), leaf_dich).
- Classify.lean BUILT: IsDynOrient, InfType, exists_arrow, jordan_multi, jordan_two_nbrs, extLast,
  classify : ∀ n (B : Mat (n+1)), IsSkew B → IsConnected B → IsDynOrient B ∨ InfType B.
- NEXT: Main.lean: skewOf B0 (no loops, ucount ≤ 1), Jordan for loops/multi-edges on general B0,
  finiteType_of_isDynkinGraph (acyclic + PD transfer from FZFT posDef_cartan), gabriel iff, gabriel_roots
  (bil cartan = 2 titsQ). Then Adjunction.lean, then Kac blueprint.
- 2026-12-07 ~late: Main.lean BUILT. **Gabriel's theorem DONE** (gabriel, gabriel_roots), axioms
  [propext, Classical.choice, Quot.sound] (CheckAxioms.lean). Part 2 complete.
- Remaining for part 1: adjunction Hom(Sm W, V) ≃ Hom(W, Sp V) (Adjunction.lean). Then part 3 (Kac blueprint,
  message coordinator, formalize what is feasible).
- Adjunction.lean BUILT: adjR/adjL, adjEquiv (Hom(F⁻W,V) ≃ₗ Hom(W,F⁺V)), spsm_natural, adjR_natural_left/right,
  Sp_simple_isZero, Sm_simple_isZero. CheckAxioms: 18 headline thms, all standard axioms. PARTS 1–2 DONE.
- NOW: part 3 Kac blueprint (docs/formalization-survey/gab/KAC-BLUEPRINT.md), then message coordinator.
- KAC-BLUEPRINT.md written; coordinator reply (2026-12-07): snapshot committed 2d7e4669. Kac staged:
  K1 (orientation independence of #isoclasses over F_q) → K0 (Δ⁺ = W·{e_i} ⊔ W·K basics) → (3) reflection
  stability of indec dims → then (a)+(b) in full over alg. closed fields, building Krull–Schmidt, absolutely
  indecomposables + Galois descent, Lefschetz transfer, and a counting substitute for K6. Part (c) = KACPAR,
  do NOT start. After each milestone send a one-paragraph status to main; keep journal current for a successor.
- K1 design: RepSp F B0 α := (p : Arrow B0) → Matrix (Fin (α p.2.1)) (Fin (α p.1)) F; GLα := Π i, GL (Fin (α i)) F;
  action g•M = g_j M g_i⁻¹; Burnside (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group);
  |Fix g| = Π_p q^{dim C(g_i,g_j)}, C(A,B) = {M | B M = M A}; symmetry dim C(A,B) = dim C(B,A) via
  lmat A B (Kronecker matrix on Fin b × Fin a), (lmat A B)ᵀ = lmat Aᵀ Bᵀ, Matrix.rank_transpose, transpose
  bijection C(B,A) ≅ C(Aᵀ,Bᵀ). File: Gabriel/KacCount.lean.
- K1 DONE: KacCount.lean BUILT: interSp, lmat, finrank_interSp_comm (dim C(A,B)=dim C(B,A)), RepSp/GLα/repAction,
  fixedEquiv, natCard_fixedBy, fixExp_eq, kac_orbits_orientation (Nat.card of GL_α-orbits on Rep_α equal for
  quivers with same ucount, any finite field). Standard axioms.
- NEXT: K0 root system. Plan file: Gabriel/Roots.lean? (name KacRoots.lean). Message main after K1 (done next).
- K0 DONE: KacRoots.lean BUILT: SuppConn, IsPosRe, IsFund (K), IsPosIm (W·K), IsKMPosRoot (Δ⁺);
  sub_nonneg_of_antidom (Kac Prop 3.12: wβ−β ≥ 0 for antidominant β, via Kac.nonneg_of_len_lt + minimal words),
  posIm_nonneg, prod_reverse_mul, eq_of_antidom, bil_prod, bil_posIm_nonpos, bil_posRe, not_posRe_and_posIm,
  posRe_reflect, posIm_reflect, KMPosRoot.reflect, ht/ht_reflect, KMPosRoot.reduce. Standard axioms.
- NEXT (3): reflection bijection on isoclasses of indecomposables (ReflBij.lean), message main; then (a)+(b).
- (3) DONE: ReflBij.lean BUILT: IsIndecDim, reflVec_ne_simple, Sp_indec_dimv, iso_of_Sp_iso, exists_Sp_iso,
  indecDim_reflect, indecDim_reflect_iff (bijection on isoclasses of indecs α ↔ s_v α, any field). 29 thms OK.
- NEXT: refine KAC-BLUEPRINT.md §5 with the concrete (a)+(b) route; start KrullSchmidt.lean.
- KAC-BLUEPRINT.md §5 written: concrete route S1 Krull–Schmidt → S2 counting I_α over F_q (orientation indep.)
  → S3 absolutely indecomposable + Galois descent (Lang/Speiser) → S4 Lefschetz transfer → S5 indec ⇒ root →
  S6 root ⇒ indec (real by reduction; K ⇒ counting substitute for K6). Start S1 now (KrullSchmidt.lean).
- S1a DONE: Fitting.lean BUILT: HomSp.npow (+npow_apply), HomSp.IsInv (vertexwise bijective), fitting
  (indec ⇒ endo nilpotent or IsInv), HomSp.inv/inv_comp/comp_inv/isInv_inv/isInv_comp/isInv_of_comp_left,
  IsIndec.add_eq_id (End local), IsIndec.exists_isInv_of_sum_eq_id. 32 thms in CheckAxioms, all standard.
  NOTE: dot notation on HomSp (a Subtype) does NOT work for new defs: write HomSp.npow e N, HomSp.IsInv e.

## HANDOFF NOTES (state for a successor, 2026-12-07)
Files (lean/QuiverMutation/Gabriel/): Basic, Reflection, ReflMorph, ReflIso, ReflIndec, Adjunction, Coxeter,
Dynkin, Defect, Infinite, Jordan, Acyclic, Euclid, LeafDich, Classify, Main (Gabriel DONE), KacCount (K1),
KacRoots (K0), ReflBij (step 3), Fitting (S1a), CheckAxioms. Build: `lake build QuiverMutation.Gabriel.CheckAxioms`.
Next steps (KAC-BLUEPRINT.md §5):
 S1b existence of indecomposable decomposition: define `sumList : List (Rep k B0) → Rep k B0` (zero rep for [],
   X.sum (sumList L)); prove ∀ V, ∃ L, (∀ W ∈ L, IsIndec W) ∧ Nonempty (RepIso V (sumList L)) by strong
   induction on Σᵢ finrank (V.V i) (if V zero: []; if IsIndec: [V]; else V ≅ X ⊕ Y, both nonzero, smaller).
 S1c uniqueness (exchange): for φ : ⊕X ≅ ⊕Y (indecomposables): id_{X₀} = Σ_t (π₀ψι_t)(π_tφι₀) ⇒ by
   exists_isInv_of_sum_eq_id some term invertible ⇒ π_tφι₀ : X₀ → Y_t split mono into indecomposable ⇒ iso
   (idempotent argument); then Schur-complement cancellation: for block φ = [[α,β],[γ,δ]] with α invertible,
   δ − γα⁻¹β is invertible with inverse (φ⁻¹)₂₂ ⇒ ⊕_{s≠0} X_s ≅ ⊕_{t'≠t} Y_t'; induction.
 S2 then: I_α(q) orientation independent (K1 + S1 multisets), see blueprint.
- S1b DONE: KrullSchmidt.lean BUILT: zeroRep, sumList, totDim (+eq_zero_iff, of_iso, sum), RepIso.sumCongr,
  sumAssoc, zeroSum, sumZero, ofIsZero, sumList_append, exists_split_of_not_indec,
  exists_decomp (∀ N V, totDim V = N → ∃ L indecomposables, V ≅ sumList L). Standard axioms.
- NEXT: S1c uniqueness (KrullSchmidtUniq.lean) per handoff notes above.
- S1c design (KSUniq.lean): sumInl/sumInr/sumFst/sumSnd morphisms; split_iso (βα invertible, Y indec ⇒ α
  vertexwise bijective); schur (φ : X⊕A ≅ Y⊕C with fst∘φ∘inl bijective ⇒ A ≅ C, θ = snd φ inr − snd φ inl α⁻¹ fst φ inr
  injective + dims); findTop (X indec, h∘g = id through sumList L' ⇒ reorder L' ~ Y :: R with ρ : sumList L' ≅ Y ⊕ sumList R
  and (h ρ⁻¹ inl)(fst ρ g) invertible; induction on L' using IsIndec.add_eq_id); then uniqueness by induction on L.
- KSUniq.lean part 1 BUILT: sumInl/Inr/Fst/Snd (+apply lemmas), sum_id_eq, split_iso, schur. Writing findTop +
  ks_unique next (RepIso.sumSwap3 : Y⊕(Y'⊕S) ≅ Y'⊕(Y⊕S)).
- S1 DONE (Krull–Schmidt): KSUniq.lean BUILT: split_iso, schur, RepIso.sumSwap3, isZero_of_factor_zero,
  findTop, sumList_isZero_iff_nil, ks_unique (L, L' indecomposable lists with sumList L ≅ sumList L' ⇒
  ∃ M ~ L' (List.Perm) with Forall₂ (≅) L M). 37 headline thms, standard axioms.
- NEXT: S2 (KacIndec.lean): I_α(q) = #isoclasses of indecomposables of dim α over F_q orientation independent.
  Plan: work with RepSp/orbits from KacCount; need bridge "orbit of M" ↔ "ST.Rep of dim α" (matrix rep
  `ofMatrices M : Rep F B0` with V i = Fin (α i) → F) and isoclass ↔ orbit; then multiset bijection via
  exists_decomp/ks_unique; strong induction on α.

## S2 detailed design (for whoever continues; not started)
File Gabriel/KacIndec.lean (imports KSUniq, KacCount). F finite field, B0 : Mat n, α : Fin n → ℕ.
1. `ofMat (M : RepSp F B0 α) : Rep F B0` := V i = Fin (α i) → F, arr i j a = (M ⟨i,j,a⟩).mulVecLin; dimv = α.
2. `ofMat_iso_iff`: Nonempty (RepIso (ofMat M) (ofMat M')) ↔ ∃ g : GLα F α, g • M = M'
   (⇒: LinearMap.toMatrix' of the vertex equivs gives g ∈ GL; ⇐: g_i.mulVecLin).
3. `exists_ofMat`: every V : Rep F B0 with V.dimv = α (as ℤ-vector, α ℕ-valued) is ≅ ofMat M (bases
   V i ≃ₗ Fin (α i) → F via LinearEquiv.ofFinrankEq; M_a = toMatrix' of conjugated arrow).
4. Orbits as isoclasses: `IsoCl B0 α := MulAction.orbitRel.Quotient (GLα F α) (RepSp F B0 α)` (Fintype via
   classical); indecomposability is orbit-invariant (IsIndec.of_iso) ⇒ `IndCl B0 α := {o : IsoCl // indec o}`,
   I_α := Nat.card (IndCl B0 α).
5. Bijection (KS): `IsoCl B0 α ≃ {m : Multiset (Σ β : {β // β ≤ α, β ≠ 0}, IndCl B0 β) // Σ dims = α}`
   (surjective: exists_decomp; injective: ks_unique). Restrict to |m| ≥ 2 for decomposables.
6. Theorem `kac_indec_orientation`: ucount B0 = ucount B1 ⇒ ∀ α, Nat.card (IndCl B0 α) = Nat.card (IndCl B1 α),
   strong induction on Σ α_i: M_α equal (kac_orbits_orientation), and #(decomposable) equal via bijections
   IndCl B0 β ≃ IndCl B1 β for smaller β (Fintype.equivOfCardEq) lifted to multisets.
