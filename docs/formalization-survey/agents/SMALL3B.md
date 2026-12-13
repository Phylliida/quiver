# SMALL3B journal

## Goal
Three items, in order:
1. IRRATIONAL §7 (`docs/mutation-equivalence/orbit/IRRATIONAL.md`): every real quadratic field occurs, via
   parameter (m,p) generalization of `Irrational/*` (namespace `Persistent`). New files `Irrational/Gen*.lean`.
2. COMPUTABLE-FAMILIES §1: decidable ⇔ computable distance bound ⇔ computable peak bound ⇔ co-c.e. New files in `CEFam/`.
3. COMPUTABLE-FAMILIES §2: geometry (rank 22, corank 16, kernel/support) of 38-vertex representatives.
Headlines into `Irrational/GenCheckAxioms.lean` resp. `CEFam/CheckAxiomsB.lean`.

## Current state
ITEM 1 DONE (2026-12-12). `lake build QuiverMutation.Irrational.GenCheckAxioms` OK, axioms clean.
Headlines: Persistent.Gen.every_real_quadratic_field, quadRay_Bg, quadRay_Y, ray, unlooped, inequivalent, adjoin_ag.
Files: Irrational/GenSquare, GenBlocks, GenLoops, GenMain, GenPositive, GenField, GenCheckAxioms (scratch retired to lean/old/Irrational/).
ITEM 2 DONE: CEFam/Criterion.lean (distance_criterion, class_criterion, pairs_criterion), CheckAxiomsB.lean; axioms clean.
NOT done in item 2: Turing-degree refinement of §1 (exact max distance ≡ᵀ relation) — optional; one direction is a
one-query reduction (CEFam.reducible_one_query), the other needs oracle search (RecursiveIn.rfind/prec).
ALL THREE ITEMS DONE (2026-12-12). Item 3: CEFam/Geometry.lean (rank_tgt, ker_tgt, support_tgt, even_tgt,
connected_tgt, dN_ne) + CEFam/Geometry38.lean (`CEFam.Geometry.geometry38`). `lake build QuiverMutation.CEFam.CheckAxiomsB` OK.
Not done: Turing-degree refinement of §1; statement about universal_pairs38's `f` itself (geometry38 is stated for
its representatives tgtN3 (renRelsOfFP P) ξRen, before the `at_size` cast to Mat 38).

## Plan
(item 1) check paper §7; generalize Blocks/Square/Loops/Main/Positive with m,p.

## Log
- Read COMMON.md, IRRATIONAL.md. Row gcds are individually mutation invariant (correction = b_ik * integer),
  so max row gcd invariant under mutation+relabel. For D-family injectivity choose p_D = 2(Nat.pair m_D D + 1).
- GenSquare.lean done: namespace Persistent.Gen; Cg m (weight 2m cycle), rg/ag/bg = r, α, β; rot, rot_eig, inv_eig,
  sq_pos (hm : 2 ≤ m). Symbolic gmutate: split T=[0,2]++[1,3] (full T times out with simp).
- Plan GenBlocks: Bg m p rows: r8 = (p(1-2m),p,-p,p,p,p,p,-p,0,p), r9 = (-2,2m,0,0,0,2,0,0,-p,0); cols 8,9 = -rows.
  kernel z m a b = (a,b,a,b,ma-b,a-mb,ma-b,a-mb,0,0). Hyps: 2≤m, 2m<p, Even p.
  Inequivalence: invariant 'some row all divisible by d' (row divisibility is mutation invariant since
  x ∣ corr x y); rows ≠ 8 contain entry 2 or 2m (<p), row 8 contains p -> p=p' by trichotomy.
- GenBlocks/GenLoops/GenMain compile. GenMain: `ray hm hp hpe`, `no_rat`, `irr`, `adjoin_ag` (m²-Dk²=1 ⇒ ℚ⟮α⟯=ℚ⟮√D⟯),
  `adjoin_ray`, `RowDvd` invariant, `inequivalent` (MutEquiv (Bg m p) (Bg m' p') → p = p').
- Item 1 done. Paper §7 checked: no gap (row gcd of row 1 is gcd(2m,p) ≤ 2m < p, still fine). adjoin_ag needs only
  k>0 and m²-Dk²=1. D-family: p_D = 2(Nat.pair m_D D + 1), m_D from Pell.Solution₁.exists_pos_of_not_isSquare.
- Item 2 design: generic Primcodable α, P computable, src tgt : α → Mat n computable, R x := P x ∧ MutEquiv (src x) (tgt x).
  TFAE [ComputablePred R; ∃ F:α→ℕ computable distance bound; ∃ f:ℕ→ℕ with encode x ≤ c; same two for peak
  (MutEquivBounded); REPred (P ∧ ¬~)]. Tools: Computable.find (Mathlib RE.lean), Computable.nat_rec (maxCode),
  KDesc.within_of_bounded, growth M ↦ M+M² per step starting at matSize. Corollaries: fixed source (α = Mat n), pairs.
- Item 2 done. Notes: KDesc.BusyBeaver doesn't import Tang/GMat (no corr/gmutate) -> used Basic.mutate directly.
  Computable.find (Mathlib) for shortest distance; maxCode via Computable.nat_rec; grow1 M = M+M², Primrec.nat_iterate.
- Item 3 plan. tgtN3 rels ξ u = quiverOfSC3E (EN) d_u = reindex (eSC3g m) (scale (lamG (p3 m)) (MSC E noMark d F3)),
  m = (GN rels ξ).length (=9 for 3 rels; K = Fin m × Bool has 18 sites; Kp K = 36 controls), d_u c = fRow vN (LN u *ᵥ Y3 c),
  LN u = Lam (wmat (zW u)) 1 (left mult on first index), Y3 0 = E00, Y3 1 = E00+E10 (first-column plane).
  Entries: main B0 E a b = sgn a.2 sgn b.2 E a.1 b.1; data row c on a: 4 p_c d c a.1 (p_c = 2m²+5+2c); data×data 0.
  Kernel (over ℚ): x ∈ ker ↔ x data = 0 ∧ x mate-constant (E inj, EN_inj needs Odd rels.length) ∧ Σ_s d c s x(s) = 0.
  Same kernel for u,v: Φ_x(z)=Σ_s fRow z s x_s linear; W_u integral-invertible (det 1) on plane ⇒ condition ⟺ Φ_x(E00)=Φ_x(E10)=0.
  Rank: ker ≃ ker of D (2 × 2m, rows d 0,d 1 independent via FrameHyp.span) ⇒ dim 2m-2=16, rank 2m+4=22.
  Support: data entries ≡ ±1 mod 4 (wmat ≡ I mod 4, vN = vec2 wmat ≡ I mod 4; bil(firstcol z)(vec2 V)= z0 V11 - z1 V01).
  Connectivity: ∀ i j, ReflTransGen (B a b ≠ 0) (as Spec.IsConnected, inline). E s t ≠ 0 iff s.1 ≠ t.1 (AdmE.eq_zero_iff).
  Order of work: (1) abstract kernel/rank for MSC-type block matrix, (2) same-kernel, (3) support/mod 4, (4) connectivity.
- Geometry.lean so far (compiles): Mq (unreindexed frame over ℚ), entry lemmas, row_main/row_data, ker_iff,
  ker_eq (ker = map ext (ker Dq)), rank_Dq, rank_Mq (= 2m+4) under hE (E inj over ℚ), hd (data rows indep.),
  rat_inj (ℤ-injective ⇒ ℚ-injective). NEXT: dRow explicit formula for fRow v (Lam W 1 *ᵥ Y3 c); hd for d_u via
  FrameHyp.span + det_wmat; hE via EN_inj; same-kernel (α_y=β_y=0); transfer through reindex; then support/connect.
- Item 3 done. Paper §2 check: all claims hold; data entries are ≡ ±1 mod 4 (only parity needed: odd ⇒ nonzero),
  via RepJ.phi_mem_gamma4 (Γ(4)). Connectivity uses only nonzero data rows (data vertex 0 adjacent to all controls).
  rank = 2m+4 = 22 holds for every target; kernel = data-zero, mate-constant, α_y=β_y=0 (u-independent).
