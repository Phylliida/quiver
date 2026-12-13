# CEFAM journal

## Goal
Target 1: every c.e. equivalence relation E on ℕ ≅ restriction of MutEquiv to a decidable family f : ℕ → Mat 38
(skew, connected, all-even, injective, decidable range, f i ~ f j ↔ E i j, every [f i] m-complete).
Target 2(a): every c.e. set W: decidable family with restricted equivalence Turing-equivalent to W.
Target 2(b): Σ⁰₃-completeness of index set of primrec families with recursive restricted equivalence.
Lean dir: lean/QuiverMutation/CEFam/. Source: docs/mutation-equivalence/COMPUTABLE-FAMILIES.md §2-§3.

## Current state
(2026-12-12) Started. Read COMMON.md, COMPUTABLE-FAMILIES.md, Ren/Pair38.lean, Higman/Theorem.lean.

## Plan
1. Group L = <a,b,t | b_i t b_i^-1 = b_j t b_j^-1, i E j> as Ren `RecursivePresentation (Fin 3)`.
   Separation model (simpler than doc's semidirect product): Ω = ℤ ⊕ (ℤ × Set ℕ), A = shift,
   B = involution swapping inl(-i) ↔ inr(-i, class i) (i ∈ ℕ); act on Ω × Bool, T = swap (inl 0,ff) (inl 0,tt).
   Then B_i T B_i⁻¹ = swap at inr(0, class i); equal iff class i = class j iff E i j.
2. Higman (Ren.UniversalGroup.higman_embedding) + IsUniversal of universal_pairs38's P → ι : L ↪ G.
3. Words wa wb wt for ι a, ι b, ι t; u_i primrec; f₀ i = F(u_i).
4. Padding for injectivity / decidable range: TBD (doc: r^k inside frame family, needs faithfulness;
   fallback: mutation search to exceed height, Computable only).
5. Connected + all-even of representatives: check if in Lean.

## Log
- 2026-12-12: journal created.
- Plan refined (padding, Primrec route): r := invA(t4gW)++t4gW = θ(T⁴G)T⁴G ∈ NsubJ (generator), T-exp 0.
  M := repF2.wmat r = [[-63,-256],[1024,4161]] (to verify), tr 4098; (M^k)_{11} strictly increasing (CH: M²=4098M-1).
  cand(i,k) := quiverOfSC3E E (YofP3 v (M^k * wmat(zW u_i))) = frameWord(r^k ++ zW u_i) ~ tgtN3 u_i (frameWord_iff).
  frameWord a = frameWord b → wmat a = wmat b (read data-row entries at normals 0,2 as in PairN3.sep).
  kSel(i,h) := findIdx over range((2h+1)^(38*38)+1) of H(cand) > h (pigeonhole); prevH by Nat.rec; f i = cand(i,kSel(i,prevH i)).
  Range test: B ∈ range f ↔ ∃ i < H(B), f i = B.
  Connected: data row 0 entries all nonzero (bil(Lam W 1 *ᵥ Y3 c, v i) ≡ 1 mod 4 via lamJ_mod4, vJ_mod4, bil_Y3_one).
  All-even: B0 E even (AdmE.ehyp.even), data rows 4p·d, F3=0.
- 2026-12-12: CEFam/Group.lean BUILDS: Lpres (RecursivePresentation (Fin 3)), separation model (perm group),
  cElt_eq_iff, Pren (universal FP 2 3), exists_embedding_L (Higman), exists_words (Primrec u, mk u_i = mk u_j ↔ E i j).
  Build helper: docs/formalization-survey/cefam/build.sh CEFam.Group  (filters to CEFam errors).
  Next: CEFam/Frame.lean (padding: r word, M, readback, conn/even, primrec).
- 2026-12-12: CEFam/Frame.lean BUILDS: rW (decide: rW = θ(T⁴G)T⁴G, expQ=1, wmat rW = Mr), Mr_sq, Mr_pow_strictMono,
  mrPow_mul_inj, rPow, wmat_rPow_append, mk_rPow_append, frameW, frameW_inj (readback), frameW_even,
  frameWord_conn (all data entries ≡ ±1 mod 4 ≠ 0; hub = data vertex 0).
  Next: padded_equiv, primrec (frameW via quiverOfSC3E_affine; Hgt := (∑∑|B i j|).toNat), selection, Main.lean.
- 2026-12-12: CEFam/Pad.lean BUILDS: hgt (∑|b|), exists_big (pigeonhole), generic padF Φ Z (Φ injective primrec frame map),
  hgt_padF_strictMono, le_hgt_padF, padF_injective, primrec_padF, primrecPred_range_padF, primrec_frameW.
  Next: CEFam/Main.lean assembling Target 1 with Φ = frameW Rren ξRen, Z i = wmat (zW ξRen (u i)).
- 2026-12-12: **TARGET 1 DONE.** CEFam/Main.lean: `CEFam.ce_equivalence_family` (Primrec f, injective, PrimrecPred range,
  skew, connected, all-even, f i ~ f j ↔ E i j, each [f i] REPred + m-complete). Axioms: propext, choice, Quot.sound.
  CheckAxioms.lean added. Next: Target 2(a) in CEFam/Turing.lean.
