# Phase II scoping journal

Task: write docs/fk-formalization/PHASE2-BLUEPRINT.md (scoping blueprint for removing the
Fu–Keller axiom, Phase II = sign-coherence of c-vectors for acyclic skew-symmetric classes).
Optional numerics in docs/fk-formalization/phase2/.

Rules: journal before real tool calls; no Lean edits; don't touch LeftEndGen.lean / M2-journal.md;
no commits; downloads in fresh dirs under scratchpad.

## Plan
1. Read BLUEPRINT.md (whole), PROGRESS.md, FK/Defs.lean.
2. Read ST blueprint/progress + interfaces (ST/Main.lean etc.), lean/README.md, AXIOMS.md.
3. Literature check of candidate routes (web): AIR, Fu c-vectors via tau-tilting, Treffinger,
   Najera Chavez, BMRRT, Ingalls–Thomas, Speyer–Thomas, DWZ II, GHKK, Reading–Speyer.
4. Think hard about a cheap acyclic-specific route (re-rooting via ST).
5. Numerics script if a new combinatorial statement is used.
6. Write PHASE2-BLUEPRINT.md.

## Progress log
- [start] journal created. Next: step 1 reading.
- [step1 done] Read BLUEPRINT.md, PROGRESS.md (M1 done), FK/Defs.lean. Targets: SCBoth B0 / SCMutAcyclic
  (RootSC = sign-coherence of all columns of (seedOf R q).C). Next: Seeds.lean defs (seedOf, IsAcyclic,
  UpperLabelled), ST blueprint/progress/Main interfaces, README, AXIOMS.
- [step2 partial] Read ST PROGRESS M1-M7 interfaces (Rep/Hom/Ext1/LES/Mutation/Noncrossing/CanMutate/OnlyIf).
  Key math so far (my analysis, to be written up):
  * rows of C^{t}_s = Theta_{t->s}(e_i) (row-wise tropical y-mutation, unconditional, composes along paths,
    involutive steps). RootSC(t) <=> all Theta_{t->s} linear on positive orthant O+_t.
  * ST at acyclic t0 (and -B0) gives Theta_{t0->s} on O+ and O- only; RootSC(t) for non-acyclic t needs
    Theta_{t0->s} on the g-vector cones K_t (claim (*)), which is essentially Conj 7.12 again => no
    elementary shortcut visible. Re-rooting to another acyclic u fails (C^t_u >= 0 or <= 0 forces u ~ t).
  * 2-term silting in D^b(kQ) relative to a lift of T_t misses seeds (tilted vs cluster-tilted algebra),
    so cluster category (or GHKK) unavoidable.
  Next: AXIOMS.md, README, ClusterCat.lean (what does axiomatic ClusterModel contain?), papers README.
- [AXIOMS.md read] KEY: remaining axioms = fuKeller_gvec_mutation + clusterModel_exists, BOTH only on the
  sign-test path; FK is used only via ClusterModel.lemmaD => every FK consumer also uses clusterModel_exists.
  So Phase II alone makes no reported theorem axiom-free. Synergy: a concrete cluster category could
  discharge both. Next: inspect ClusterCat.lean / Derived.lean structure fields (size of clusterModel).
- [analysis] Found a clean categorical derivation (to verify against DK): rows of C^{T}_{T'} (root T) =
  indices ind^{op}_{T'}(T_i) in the opposite 2-CY category; DK Thm 3.1 (index mutation, PL) = tropical
  y-mutation on rows (checked: dkPhi(-B) = c-vector rule rowwise); DK no-common-summands (Thm 2.3?) applied
  to rigid T = sum T_i gives column sign-coherence. Needs: indices, DK 2.3, DK 3.1, quiver mutation (BIRS),
  complements, in C_Q and C_Q^op. RS frameworks l.1313: framework results are root-specific (confirmed).
  RS table cites [Demonet] for "a class including acyclic" (categorical, GLS-type).
  Next: verify DK theorem numbers/statements in docs/papers/dehy-keller-0709.0882/main.tex.
- [DK checked, on hand] arXiv DK uses UNNUMBERED theorems (newtheorem*). Relevant: §2.2 Proposition (T0,T1 of
  minimal presentation of rigid X share no summand; proof via F: C -> mod T), §2.4 sign-coherence of indices of
  direct factors of a rigid object (paragraph, no theorem env), §3 Theorem thm:index-transform (octahedra).
  Observation: Lean's C-matrix rule is entrywise tropical => rows of C^{B_t;t}_q evolve by dkPhi(-B_s,l,.)
  = DK index transform with quiv = -B (project convention quiv_proj). So with ClusterModel fields
  (ind_self, ind_mut, quiv_mut) rows of (seedOf B_t q).C = ind_{T_s}(T_{t,j}); sign-coherence would need DK §2.4
  (NOT a field). => "Option Z": FK axiom eliminable modulo one extra field in clusterModel_exists (wild only).
  Bottleneck of full categorical route = constructing a 2-CY triangulated C_Q (Keller orbit thm) => >=35k.
  Next: web-verify AIR, Fu, Treffinger, BIRS, BMR, GHKK, Nakanishi book numbers.
- [web] Fu, "C-vectors via tau-tilting theory", arXiv:1404.4260, J. Algebra 473 (2017). Checked via ar5iv:
  Thm 3.1 (tau-tilting c-vectors sign-coherent, any f.d. algebra), Prop 3.2, Cor 4.6 (hereditary: cv+ = exdv),
  Prop 4.12/Cor 4.13 (cluster-tilted, finite type). Appendix A.6 "short proof of sign-coherence for
  skew-symmetric cluster algebras" = Thm A.1: framed quiver Q~ (frozen i+n -> i), nondegenerate potential,
  DWZ I Prop 7.1, Keller-Yang derived equivalence (Thm A.6 there) => no arrows between frozen vertices in any
  mutated QP => column sign-coherence (else mutation at k creates frozen-frozen arrow). Heavy inputs (Ginzburg,
  Keller-Yang, DWZ). Combinatorial core: frozen-frozen block of [[B,-C^T],[C,0]] stays 0 <=> sign-coherence.
  Idea checked & rejected: acyclic-cluster-category version only gives root t0 unless framed quiver (B_t;I) is
  categorified with orthogonal frozen objects -> still needs C_Q + quiver mutation thm.
  Next: GHKK/Nakanishi numbers, AIR, BIRS, BMR, Treffinger, Keller-Yang.
- [web, summarized in my words] Nakanishi, "Cluster Algebras and Scattering Diagrams" (MSJ Mem. 41, 2023):
  Part I arXiv:2201.11371 (85pp), Part II arXiv:2103.16309 (89pp), Part III arXiv:2111.00800 (110pp).
  Part II §3: sign-coherence proved by induction on d(t0,t), simultaneously with NZ-type dualities
  (Part II Props 2.3, 2.7, which only use SC at vertices already treated), from TWO scattering inputs only:
  Prop 3.1 (support S(B): walls have positive normals; each e_i^perp in S(B); positive orthant interior is a
  chamber) [GHKK Thms 1.12, 1.28] and Prop 3.2 (PL map phi_{t0}^{t1} maps S(B_t0) onto S(B_t1)) [GHKK Thm 1.24].
  Part II Thm 3.3: G-cone interiors are chambers, c-vectors are wall normals => column SC; Thm 3.4 singular B.
  Part III ToC: §1 structure group, §2 consistent SDs + construction, §3 CSDs (Thm III.3.12 = GHKK 1.21),
  §4 principal extension, §5 positive realization (only for positivity), §6 mutation invariance
  (Thm III.6.9 = GHKK 1.24), §7 theta functions (not needed).
  => GHKK route can be split interface-first: SupportSystem interface + combinatorial Part II §2-3 (reuses
  Phase I M1-M3) + construction (Part III §§1-4, 6.1-6.4).
  DECISION (tentative): recommend GHKK/Nakanishi interface-first; cluster-category route costed but rejected
  (no self-contained construction of 2-CY triangulated C_Q without dg methods). Next: numerics script on
  Lean conventions, then write PHASE2-BLUEPRINT.md.
- [numerics plan] docs/fk-formalization/phase2/check_phase2.py mirroring Lean defs (Seed.mutate, mutate, sgnCol,
  rowE, gmat recursion G' = G (1 + rowE (sgnCol C k) k B)^T). Checks on rank-3 acyclic classes, roots
  mutateSeq ks (+-B0) (often non-acyclic): N0 SC at root; N1 rows of C evolve by dkPhi(-B_q,l,.) (Option Z identity,
  unconditional); N2 Nakanishi II (3.5): C(R,q) = (gmat (-B_q) q.reverse)^T; N3 Nakanishi II (3.10)/M4:
  gmat (mutate k R) (k::q) = (leftE eps k R)^T gmat R q with eps = sign of row k of gmat R q (row SC).
- [numerics done] check_phase2.py seeds 1,2 x 400 cases (~1/3 roots non-acyclic): N0-N3 zero failures.
  Next: fetch Nakanishi Part III PDF to verify theorem numbers/page ranges (size estimate), then write blueprint.
- [Nakanishi III verified from PDF text] Thm III.2.20 (KS/GHKK 1.17 consistent completion), Thm III.3.12
  (existence/uniqueness of CSD, GHKK 1.21), Prop III.3.19 (GHKK 1.28), Thm III.6.9 (mutation invariance,
  GHKK 1.24), Prop III.6.24 (faces of G-cones). Mutation invariance proof uses Construction III.5.14 /
  Prop III.5.18 (positive realization, Ordering Algorithm, Thm III.5.17 admissible loops) => §5.1-5.3 needed.
  Needed pages of III: §1 (4-19), §2 minus 2.2, §3.1-3.4, §4, §5.1-5.3, §6.1-6.4, 6.6 ~ 73 pp.
  Principal extension trick: C-matrix of [[R,-I],[I,0]] along mutable paths is [[C(R,q),*],[0,*]] => SC for
  singular R (rank 3!) from nonsingular extension; trivial lemma.
  Also noted: Fu A.6 variant via QPs for acyclic classes (nondegeneracy free from rigidity of (Q,0)); key
  corner-invariance lemma only located via Keller-Yang.
  NOW: writing PHASE2-BLUEPRINT.md (recommend Nakanishi interface-first: Stage A reduction, Stage B CSD).
- [numerics] added N4 (principal extension block structure); seeds 1 (400) and 3 (600): all zero failures.
  Phase I status seen: M1-M4 done (FK/Duality.lean nz_duality_len uses global SCBoth; Stage A P1 = graded copy).
  Writing PHASE2-BLUEPRINT.md now (single Write).
- [done] PHASE2-BLUEPRINT.md written (§0 verdict, §1 targets, §2 why ST doesn't re-root, §3 routes A/B/C/C'/D/E,
  §4 Stage A P1-P5 + Stage B WPs B1-B10 with gates, §5 estimate, §6 Option Z, §7 go/no-go, §8 numerics).
  check_phase2.py now has N0-N5; final run seeds 1,2,3 (400/400/600): zero failures.
  Recommendation: route B (GHKK via Nakanishi), interface-first; ~20k (14-28k), 30-50 milestones;
  conditional go for Stage A, re-decide at G1; note FK consumers also use clusterModel_exists; Option Z.
