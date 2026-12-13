# CEFAM journal

## Goal
Target 1: every c.e. equivalence relation E on ℕ ≅ restriction of MutEquiv to a decidable family f : ℕ → Mat 38
(skew, connected, all-even, injective, decidable range, f i ~ f j ↔ E i j, every [f i] m-complete).
Target 2(a): every c.e. set W: decidable family with restricted equivalence Turing-equivalent to W.
Target 2(b): Σ⁰₃-completeness of index set of primrec families with recursive restricted equivalence.
Lean dir: lean/QuiverMutation/CEFam/. Source: docs/mutation-equivalence/COMPUTABLE-FAMILIES.md §2-§3.

## Current state
(2026-12-12) ALL TARGETS DONE, all build, axioms = propext/choice/Quot.sound only.
Build: `cd lean && lake build QuiverMutation.CEFam.CheckAxioms` (imports everything).
Headlines:
* T1 `CEFam.ce_equivalence_family` (Main.lean): Primrec f : ℕ → Mat 38, injective, PrimrecPred range, primrec decoding,
  skew/connected/all-even, f i ~ f j ↔ E i j, every [f i] REPred + m-complete.
* T2(a) `CEFam.ce_degree_family` (Turing.lean): TuringEquivalent (chiP R) (chiP W), R = restricted equivalence on range f.
* T2(b) `CEFam.idxP_sigma3Complete` (prim codes, PrimIndex.lean), `idxPN_sigma3Complete` (ℕ indices),
  `idxT_sigma3Complete` (total codes, IndexSet.lean); `Sigma3.of_computable` (recursive matrices give the same class).
Deviations from the doc (all proofs complete, no gaps):
* separation model for L: permutation group on (ℤ ⊕ ℤ×Set ℕ)×Bool instead of semidirect product (simpler, same idea).
* padding: Mr = wmat(θ(T⁴G)T⁴G) = [[2305,-4096],[-35584,63233]] (decide); injectivity via strictly increasing (1,1)-entries
  of Mr^k + frame readback (data rows at normals 0,2), not via faithfulness of repF2. Height = ∑|b_ij| (not max).
  Search bound (2h+1)^(38²)+1 (counts all matrices, not just skew ones; any bound works).
* Σ⁰₃-hardness proved DIRECTLY (Sigma3.lean, Aset): no Cof / movable markers; columns of length max-verified-prefix over a ≤ j.
* Index set formulated on Nat.Partrec.Code: famT c = {B | 1 ∈ eval c ⌜B⌝}; IsPrim = no rfind' (exists_primCode for Nat.Primrec).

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
- 2026-12-12: Added primrec decoding (decF, decF_padF, primrec_decF) and the clause
  `∃ dec, Primrec dec ∧ ∀ i, dec (f i) = i` to ce_equivalence_family (computable isomorphism). Builds.
  2(a) plan (CEFam/Turing.lean): chi p n := (decode n).elim 0 (fun a => if p a then 1 else 0); chiP := Part.some ∘ chi.
  EW W i j := i = j ∨ (i/2 = j/2 ∧ W (i/2)). One-query lemma: F n = h n (G (q n)), q h computable → F ≤ᵀ G.
- 2026-12-12: **TARGET 2(a) DONE.** CEFam/Turing.lean: chi/chiP (char. fn on codes), reducible_one_query,
  EW, ce_degree_family: TuringEquivalent (chiP R) (chiP W), R(B,C) = B,C ∈ range f ∧ B ~ C.
- 2(b) PLAN (2026-12-12):
  * Sigma3 p :⟺ ∃ R PrimrecPred (on α×ℕ×ℕ×ℕ), ∀x, p x ↔ ∃a ∀b ∃c R x a b c (Kleene normal form); Sigma3Complete = Sigma3 ∧ ∀ Σ3 q, q ≤₀ p.
  * Hardness DIRECT (no Cof, no markers): for Σ3 P(e) ⟺ ∃a ∀b ∃c R, L(e,a,s) := largest L ≤ s with ∀b<L ∃c<s R;
    ℓ(e,j,s) := ∑_{a≤j} L(e,a,s); A_e := {⟨j,x⟩ : (∃s, x < ℓ(e,j,s)) ∨ j ∈ K}. P e ⟹ A_e recursive (columns j≥a full;
    finitely many other columns each full or finite segment). ¬P e ⟹ all ℓ finite ⟹ ¬K(j) ⟺ ∃x ⟨j,x⟩∉A_e ⟹ A_e rec → K rec. Contra.
  * Global ceer on (e,n,b) [E: same e, n, and n∈A_e], Target 1 → f; family S_e = {B∈range f: first coord of dec B = e}.
    Restricted rel on S_e computable ⟺ A_e computable. Family code = curry c0 e.
  * Index set: codes c (Nat.Partrec.Code); version T: total 0/1 codes; version P: IsPrim c (no rfind'). Upper bound via evaln.
- 2026-12-12: CEFam/Sigma3.lean BUILDS: Sigma3 (primrec matrix), Sigma3Complete, primrecPred_bex/ball, Kset (+re, not computable),
  verP/ell/Aset, primrec_ell, Aset_re (uniform), **Aset_computable_iff: ComputablePred (Aset R e) ↔ ∃a∀b∃c R(e,a,b,c)**.
  Next: CEFam/Arith.lean (Sig1P/Pi1P/Pi2P closure library), CEFam/IndexSet.lean (IdxT on Code: total codes c, famT c B := 1 ∈ eval c (encode B);
  IdxT c := (∀n, (eval c n).Dom) ∧ ComputablePred (restricted rel)). Upper bound via computablePred_iff_code + closure lemmas.
- 2026-12-12: **TARGET 2(b) DONE (total-code version).** CEFam/Arith.lean (Sig1P/Pi1P/Pi2P closure), CEFam/IndexSet.lean:
  sigma3_idxT, Gce (global ceer), block_restricted_iff, **idxT_sigma3Complete : Sigma3Complete IdxT**.
  Remaining optional: prim-code version (IsPrim codes), ℕ-indexed version, Sigma3 with computable matrix equivalence.
- 2026-12-12: PrimIndex.lean (IsPrim codes, exists_primCode, idxP/idxPN completeness), Sigma3.of_computable. FINISHED.
