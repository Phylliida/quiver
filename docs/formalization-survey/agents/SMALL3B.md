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
Next: item 2 (COMPUTABLE-FAMILIES §1).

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
