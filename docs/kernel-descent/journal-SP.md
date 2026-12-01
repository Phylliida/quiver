# journal-SP: strict positive kernel source with undecidable mutation class
(2026-11-30) Task received: strictPos_undecidable (+ klrRels instance, isTrivial_iff_mutEquivSP, size formula,
smoke #eval). Step 0: read prover log 33, FLAT-DECIDABILITY.md "Target A resolved", targetA_check.py.
- step 0 done (read log 33 + FLAT section). Step 1: survey SC2 files, budget, normalize, row gcd, kdDecide_iff
- plan idea: C = MSC E mark d' F' with data index γ = V4×Bool (copies = negated rows), scale coefs, add triangles; soundness by restriction to main⊕data (SC2 FixG soundness), completeness via generic mutEquivFixG_MSC_of_pairs. Checking genericity of MSC/ISC.
- design: H_f = 16 p_f triangle through f (f→a→b→f) on scale(lamG p) of MSC with R=V4×Bool; gcds: act ≤ Kst, coef ∈{4p,8p}, private 16p. Exclusion via last non-active letter + kernel eqs. Reading Normalize API.
## Plan (milestones)
- SP1 `Tang/StrictPosTri.lean` (generic): attachT B H (private (f,false)=a_f,(f,true)=b_f; B(f,a)=B(a,b)=B(b,f)=H f),
  skew/even, extT x (kernel ext), strict budgets, TriRows (private rows; preserved by active mutation, holds at
  grelabel π endpoint when π fixes coefs & maps privates of f to privates of f), exclusion (last inactive letter of
  a StrictPath: Lemma A strict decrease after the step; budget ≥ H y > 2y), **mutEquivFixG_of_attachT** and lift.
- SP2 gcd for attachT (scale (lamG p) B) (16·p): act ≤ Kst, coef ∈ {4p,8p} (RowHypS.fr), private = 16p.
- SP3 `Tang/StrictPosSC2.lean`: R = V4 × Bool (copies = negated data rows), F' = sgn·sgn·FSC2, p2 on 8 coefs;
  zero sums, kernel vector, strict main budgets; soundness: restrict MutEquivFixG to V4 (gmutateSeq_submatrix) then
  SC2 (scale → GMutEquiv → quiverOfSC2m → refl_iff_mutEquivSC2m.mpr); completeness: mutEquivFixG_MSC_of_pairs with
  R = V4×Bool. isTrivial_iff_mutEquivSP, NSP = 4m + 24 (KLR: 24·9 + 44 = 260).
- SP4: strictPos_undecidable, KLR instance (N = 260), computability, smoke #eval, axioms, docstring.
- SP1: writing Tang/StrictPosTri.lean
- build SP1 StrictPosTri.lean (try 1)
- SP1 fix round 1
- SP1 fix round 2
- SP1 BUILDS (Tang/StrictPosTri.lean: attachT, extT, TriRows, sInc_of_triRows, active_of_strictPath, mutEquivFixG_of_attachT, gMutEquiv_attachT_of_fixG). Next SP2/SP3: Tang/StrictPosSC2.lean
- writing Tang/StrictPosSC2.lean (defs, row sums, kernel vector, gcd ident, restriction, completeness, main iff)
- build SP3 StrictPosSC2.lean (try 1)
- SP3 fix round 1
- SP3 BUILDS: Tang/StrictPosSC2.lean (ident_attachT, CSP/dataSP/FSP, sum_CSP, xSP kernel+budgets, restrict_fixG, refl_iff_mutEquivSPm, isTrivial_iff_mutEquivSP, NSP_eq = 4mTP+24, NSP_eq_NSC2 = NSC2+20)
- SP4: writing Tang/StrictPosMain.lean (Mat-level strict positivity, computability, twoGen, undecidable_strictPos_of_rels)
- build SP4 StrictPosMain.lean (try 1)
- SP4 Tang/StrictPosMain.lean BUILDS. Writing KLR/StrictPos.lean (strictPos_undecidable, klr_strictPos N=264)
- build KLR/StrictPos.lean
- KLR/StrictPos.lean BUILDS (NSP_klr = 264, klr_strictPos, klr_strictPos_264, strictPos_undecidable, strictSource_undecidable). Next: scratch-SP/SmokeSP.lean + AxiomsSP.lean
## SP DONE (2026-11-30): all build, standard axioms, no sorry/axiom/native_decide. Nothing committed.
- Tang/StrictPosTri.lean (generic triangle-through-f gadget, exclusion, mutEquivFixG_of_attachT, lift).
- Tang/StrictPosSC2.lean (ident_attachT gcd; CSP with copies R = V4×Bool, FSP = [[F,−F],[−F,F]]; sum_CSP;
  xSP = P·Λ⁻¹𝟏; restrict_fixG; mutEquivFixG_CSP_of_refl; refl_iff_mutEquivSPm; isTrivial_iff_mutEquivSP;
  NSP_eq = 4mTP+24, NSP_eq_NSC2 = NSC2+20).
- Tang/StrictPosMain.lean (strictPos_quiverSPm on Mat; QSPg_affine; primrec_quiverSP_YTP; srcQSPtwo/tgtQSPtwo;
  NSP_twoGen = 24r+48; undecidable_strictPos_of_rels).
- KLR/StrictPos.lean (NSP_klr = 264, klr_strictPos, klr_strictPos_264, strictPos_undecidable,
  strictSource_undecidable via KDesc.IsStrictSource).
- Deviations from the brief: one triangle per coefficient, weight 16 p_f; scales are SC2-style odd 2m²+5+2idx
  (not primes): gcds act ≤ K* < 4p, coef ∈ {4p, 8p} (SC2 partners), private = 16p — all distinct. Copies need no
  generalized soundness: restrict the FixG equivalence to main ⊕ original data rows (gmutateSeq_submatrix).
  Completeness: SC2's mutEquivFixG_MSC_of_pairs is already generic in the coefficient type.
- Smoke (scratch-SP/SmokeSP.lean/.out, ⟨a|⟩, N = 40): skew, even, v > 0, B v = 0, strict budgets: all true.
- Axioms (scratch-SP/AxiomsSP.lean): [propext, Classical.choice, Quot.sound] (NSP_twoGen: propext, Quot.sound).
