# Axiom-removal scoping journal

Task: scoping blueprint for removing `fuKeller_gvec_mutation` and `clusterModel_exists`.
Output: docs/axiom-removal/BLUEPRINT.md. Do not edit existing files; do not touch FK/Separation.lean, FK/Main.lean.

## 2026-11-20 session 1
- [step 1] Created dir + journal. Next: read PHASE2-BLUEPRINT.md, AXIOMS.md (cluster section), ClusterCat.lean, FK/ docs.
- [step 2] Read PHASE2-BLUEPRINT.md, AXIOMS.md, ClusterCat.lean, ClusterRound.lean, ClusterIndex.lean, TauShift.lean.
  Observations: Lemma D = dvec B0 ks k = -cls(ctOf ks k); proved from idx (DK ind_mut, quiv_mut, ind_proj) + FK axiom (backFrom_neg_round).
  tauShift uses ctOf_srcRound (cls_inj + lemmaD + tauC_*), then ClusterStab. Next: ClusterStab, ClusterMut, FKChain, ChainFull, theoremB'/select'.
- [step 3] Read ClusterStab, ClusterMut. Consumers using lemmaD/ctOf directly: SelectMinus, SelectExists, SelectPass, PrefixRoot, PerronCT, PrefixFrame, SignStable, ChainCore/ChainFull, TheoremB(T2), Discharged.
  Existing meta script: /tmp/claude-1000/-home-bepis-math/d12eb9a3-.../scratchpad/fields.lean. Plan: write extended version in my scratchpad (fields2.lean):
  per reported theorem: axioms, DerivedModel/ClusterModel/IndexData fields used, and the Cluster-layer lemmas used (constants from modules ClusterCat/ClusterIndex/ClusterRound/ClusterStab/ClusterMut/Derived/Transjective).
- [step 4] fields2.lean running in background (task b33zvie4l, slow). Meanwhile reading consumer files (SelectPass/Minus/Exists, PrefixRoot, PerronCT, PrefixFrame, SignStable, ChainCore, ChainFull, TheoremB).
- [step 5] First meta run truncated by `head`; killed (by PID). Rerunning fields2.lean restricted to QuiverMutation constants, output to scratchpad/fields2.out.
  Math notes so far: consumers need (a) Lemma D sign form (*): d-vectors at acyclic root are <=0 or projClass i; (b) dynamics under re-rooting by source/sink rounds (TS); (c) chain: transjective vs regular identification.
- [step 6] Key finding: ST main.tex Thm `link` (sec linksec): mu_rev(V) = cluster-tilting object, "could redevelop cluster categories"; uses BRT2 Thm 6.9 (mu_rev bijection noncrossing <-> cluster exceptional seqs). Hubery 0812.1475 Thm 19: module-theoretic cluster complex (support-tilting), exactly two complements + connectivity, no cluster category.
  ST formalization avoided both (descent lemma). ST BLUEPRINT fallback sized F1-F5 (perp cats, Hubery, BRT 6.9) at 12-22k.
  Central needed fact (*): d-vectors (chi-dual of c-vectors) at acyclic root are <=0 or projClass i  <=> g-vectors of non-initial cluster vars in -U^T R+^n.
  Next: read NZ for same-root B vs -B identities; then numerics for (*) and (TS).
- [step 7] MAJOR (to verify numerically): Lemma D sign form (*) seems ELEMENTARY from ST + seedGram:
  take ST order tau (positives first, chi0-Gram G unitriangular, same-sign pairs have G_ab<=0 for a<b).
  Right dual D_tau = C_tau (G^T)^{-1}; left dual E_tau = C_tau G^{-1}; path sums give:
  (alpha) c_a<=0 => d_a<=0; (beta) c_a>=0 => e_a>=0 where e_a=-Phi d_a; (gamma) Weyl: beta>0, Phi^{-1}beta<0 => beta=injClass i
  => d_a <= 0 or d_a = projClass i. (**) at source k: d_a=projClass k => e_a=e_k = c_a + sum_{b<a} lambda_b c_b (all >=0) => c_a=e_k
  => row k of G sign-coherent => LeftEnd hypotheses at acyclic roots => re-rooting dynamics (TS) without category and without Phase II.
  Consequence: FK axiom only feeds Lemma D; class-level rewrite of consumers would make FK axiom unused.
  Next: numerics script docs/axiom-removal/check_dual.py for (*),(**),(alpha),(beta),(TS).
- [step 8] Wrote docs/axiom-removal/check_dual.py (S0-S8). Running seeds 1,2.
- [step 9] check_dual.py: seeds 1 (300 cases, len<=8), 2 (300, len<=12), 3 (200, len<=16): ZERO failures on S0-S8 incl. (*), (alpha), (beta), (gamma), (**), ST order, (TS), (TS+), row-sign at sources.
  Next: check Lean statements seedGram/seedOrder/igusaSchiffler_nondeg, dvec_isRealRoot, companion_mul_coxeter, LeftEnd.leftEnd hypotheses; tclass positivity lemma.
- [step 10] Lean inputs confirmed: seedGram (ST order: lower Gram zero + positives first), speyerThomas' (same-sign bil<=0), dualBasis_spec, tclass_nonneg' (TheoremBpT), pF_tclass_pos, LeftEnd.leftEnd hypotheses (hG,hrow,hsc,hsc1,hexch). FK axiom used only in FKChain.backFrom_neg_round -> ClusterIndex Lemma D.
  Plan: recommended route U0 = class-level rewrite (no category, no Phase II). Adding numerics S9: left-end sign at r_j vs d(ks).
- [step 11] S9 (left-end sign at r_j <-> -projClass j in d(ks)) zero failures (seed 4, 250 cases; seed 5 rank 6, 60 cases all S* zero failures).
  Literature: Hubery Thm 19 verified on hand; ST thm `link` (sec linksec, sec 9 by counting) uses BRT2 Thm 6.9 = ST Thm 4.11.
  Decision forming: recommend U0 (class-level rewrite: (F1) Lemma D sign form from ST; (F2) re-rooting via LeftEnd; ports; delete both axioms), ~4-7k lines.
  Next: check pdf text of ST for number of `link`; then write BLUEPRINT.md.
- [step 12] Writing Lean probe (scratchpad/axrem_probe.lean) with the key new statements (sorry) to validate names/types:
  injClass, tauD/tauInvD, dvec_sign, cvec_eq_simple_of_dvec_eq_projClass_source, gmat_row_signCoherent_source, dvec_srcRound_append, dvec_revRound_append, coxeter_inv_neg_iff.
- [step 13] Probe elaborated in 6s (all statements typecheck; leftEnd signature confirmed; source = row k >= 0).
  Copying meta-script (fields.lean) and probe (probe.lean) into docs/axiom-removal for reproducibility. Next: write BLUEPRINT.md.
- [step 14] Writing BLUEPRINT.md now (sections: verdict, usage audit, class-level facts, math of U0, route comparison, milestones, gates, numerics, sources).
- [step 15] BLUEPRINT.md written (sections 0-8). Fixed line refs, numeric totals (S1 4391 duals, 1513 projective-type, 1743 red, 526 source checks).
  Remaining: final read-through for consistency; then report.
- [step 16] Final read-through done; fixed field count (34 = 7 data + 16 property + 4 ClusterModel + 7 IndexData), SelectPass line refs (420-447), trichotomy wording, ST-blueprint reference.
  DONE. Deliverables: BLUEPRINT.md, check_dual.py, fields.lean/.out, probe.lean, journal.md. No project file edited; no Lean file left in lean/.
