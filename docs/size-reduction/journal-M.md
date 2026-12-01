
## 2026-11-30T14:51:53-08:00 session start
- Reading MIRROR.md, then relevant Lean files.
- Read MIRROR.md. Now surveying Lean files (sizes, GMat).
- Read GMat. Next: InstanceT, InstanceS2 (top-level chain).
- Read InstanceT/S2. Next: Q6Shared.lean
- Read Q6Shared. Next: Q6Gen (RowHyp), MutEquivFixG def
- Read Q6Gen: RowHyp.fr needs ACTIVE entry ±2 in frozen rows. Next: MainComp, Core.
- Read MainComp. Markers are ±4 so no active ±2 entries in frozen rows. Next: UnfreezeShared (what unfreeze_forward2 needs).
- UnfreezeShared: unfreeze_forward2 needs only skew/even/c>0 even/W; RowHyp.fr only used for frozen rowGcd = 4p_f. Plan: own frozen-gcd lemma via F=±2 entries + p consecutive + Q odd. Next: Core.lean
- Core read. Design: generic D(B,F) on (α⊕α)⊕β; projection via KpAgree relation to M6; decompNeg via negation; frozen gcd: markers pinned by ±4 entry + Q odd, data rows by F=±2 data×data pattern (12 nonzeros). Next: Gadget.lean (KpConn, BD)
- Gadget read: will use BD.gmutateSeq for gad entries, own connectivity on target. Next: Normalize/PairMove signatures
- Read Normalize/PairMove sigs. Next: Kstar, frame_iff, Emat, LetterRep APIs
- Next: numbering helpers eKpTm/eFrTm, LetterRep API
- Plan settled (see below in journal end). Checking rowGcd API, gmutateSeq_submatrix
### Plan (2026-11-30)
- M1 Mirror.lean (generic α β): `mirror B F` on (α⊕α)⊕β (ignores B's ff block), `ActAgree` (agree on active rows/cols),
  `gmutate_mirror` (cancellation, any B,F), `dbl`, `gmutateSeq_mirror_dbl`, `grelabel_mirror`, `mutEquivFixG_mirror`,
  `NoCross` invariant, `projO` (orig copy ⊕ frozen) + `projO_gmutateSeq`, copies lemma (π preserves/swaps given
  connectivity of target copies).
- M2 MirrorSep.lean: `gmutate_neg`, Good.neg, `decompNeg`, `not_shape_neg_reach` (Shape E (-G) impossible).
- M3 MirrorReach.lean: eO : Kp⊕Fr ↪ I6, `O E d := (M6 E d).submatrix eO eO`, `DM E d F := mirror (O E d) F`,
  `mutEquivFixG_DM_iff`.
- M4 InstanceM.lean: RowHypM (fr: marker |entry|=4 or two ff ±2 entries to consecutive-p partners) + Q odd;
  F = 2·sign pattern on data×data only (12 nonzeros); QM odd.
- Writing Tang/Mirror.lean (M1) first draft
- Simplified copies_of_noCross; first build of Mirror
- fix round 1 Mirror
- fix round 2 Mirror (skew)
- M1 Mirror.lean BUILDS (no warnings). Writing M2 MirrorSep.lean
- build MirrorSep first try
- M2 MirrorSep builds; fixed linter. Now M3 MirrorReach.lean
- writing M3 MirrorReach.lean
- build MirrorReach first try
- M3 MirrorReach builds. Axiom check M1-M3 in scratch-M/AxiomsM3.lean
- Axioms M1-M3 OK. Starting M4 InstanceM.lean; checking scale/attach2 defs
- writing InstanceM.lean draft
- build InstanceM first try
- InstanceM fixes round 1 (dvd rewrite, FM_partner decide, DecidableEq I7M instance)
- M4 InstanceM builds. Axiom check + smoke test (scratch-M/AxiomsM4.lean)
- waiting on smoke test; reading PerProgramS/C for M5
- writing Exec/PerProgramM.lean (N = 480(nQ+1)(nS+1)+190; Antihydra 10270, K211 306910, K215 312670 expected)
- M5 PerProgramM builds. Checking smoke test output.
- (pkill killed own shell; rerunning axioms check)
- axioms M4/M5 OK (propext, Classical.choice, Quot.sound). One-row smoke test in background
- waiting for smoke test via background until-loop
- smoke: Kstar=2248 even, QTm=2273 odd. Rerun with Mat 50

## Status 2026-11-30: M1–M5 all build (targeted `lake build`), no sorry/axiom/native_decide
Files (new): Tang/Mirror.lean (361), Tang/MirrorSep.lean (237), Tang/MirrorReach.lean (216),
Tang/InstanceM.lean (374), Exec/PerProgramM.lean (131). Axioms: all main theorems on
[propext, Classical.choice, Quot.sound] (scratch-M/AxiomsM3.lean, scratch-M/AxiomsM45.lean).

### Notes on MIRROR.md statements (nothing false found; precisions)
1. Cancellation theorem: holds for EVERY B, F (no skewness needed); B's own ff block is ignored by `mirror`.
2. "Check which RowHyp field needs the ±2 entry, and supply it from F": RowHyp.fr asks for an ACTIVE ±2 entry,
   so it cannot be supplied from F. Q6 is restated (`gMutEquiv_M7G2_iff_M`, structure `RowHypM`): the frozen
   row gcd in M7G2 is 4 p_f provided Q is odd and each frozen row has an active ±4 entry (markers) or two ff
   entries ±2 to partners g,h with p_h = p_g + 1 (data rows).
3. Gcd pinning precision: with the dense pattern F_fg = 2 sign(g−f) the frozen row gcd is 4 p_f · gcd(2, Q)
   (data-independent, so it works for any Q, given two partners with coprime scales); "gcd of cross terms is 1"
   alone does not give 4 p_f — the factor 2 of F meets the anchor entry 4 p_f Q. Implemented: Q odd (the trimmed
   QTm is odd since K* is even, `Kstar_even`) and a SPARSE F: ±2 only among the 4 data rows (12 nonzeros);
   markers are pinned by their own ±4 entries.
4. (⟹) component argument: done with connectivity of the TARGET's two copies (B0, −B0) and NoCross of the
   mutated source, no need for KpConn along the path.
5. Exact sizes: N = 10 mTP + 10 = 10(2K+2)(r+1) + 10: ⟨a⟩ 50, ℤ² 130, S₃ 250. Per program (mirror + T1 + B + C):
   N = 480 (Q+1)(nS+1) + 190 = 240 q + 190: Antihydra 10,270, K211 306,910, K215 312,670.
- appended axiom-check comments to Mirror/MirrorSep/MirrorReach/PerProgramM
- waiting for smoke test before rebuilding (comment-only changes)
- smoke still running (each #eval recomputes 2500 entries); waiting on monitor
- Coordinator: report mirror, then switch to SELF-CANCEL stage 1. Checking smoke result first.
- killed slow smoke; rebuilding 5 modules after comment additions
- sending mirror report (M1–M5 done) to main via SendMessage

## 2026-11-30T15:27:04-08:00 Switch to SELF-CANCEL stage 1
- Reading SELF-CANCEL.md and numerics/selfcancel_check.py
- Read SELF-CANCEL.md. Key finding to verify: for EVEN m, E/2 mod 2 has permutation 2x2 off-diagonal blocks -> det(E/2) odd -> E invertible automatically (Emat or EmatP). Checking fRow, DHyp, frame_iffG structure.
- Design for SC stage 1 drafted (see plan to be appended to SELF-CANCEL.md). Reading shape_pairMove proof to adapt.
- numeric check: det(E/2) odd for even m with ±A/2 structure (scratchpad script)
- det check confirmed (m even -> det(E/2) odd, 123/123; m odd -> even 77/77). Checking FrameP API (EmatP_four etc.)
- appended Lean plan to SELF-CANCEL.md; starting SC1 SCInv.lean
- build SCInv first try
- SCInv fixes round 1
- SC1 SCInv builds. Writing SC2 SCMat.lean (MSC, ShapeSC, pair move, gmutateSeq_indep, corr4, full-move ff preservation)
- build SCMat first try
- SCMat fixes round 1
- SCMat fix round 2 (pairwise via pairwise_of_forall_mem_list)
- SC2 SCMat builds. Writing SC3 SCCore.lean
- build SCCore first try
- SCCore fixes round 1
- SCCore linter fixes; SC3 builds
- SC3 SCCore builds (decompSC, rowOrbit_of_mutEquivFixG_MSC, mutEquivFixG_MSC_of_pairs). Next SC4 SCGuard.lean; checking normalize/exists_first API
- build SCGuard first try
- SCGuard fixes round 1
- SCGuard fix round 2
- SC4 SCGuard builds (guard unfreezing + gcd identification). Writing SC5 InstanceSC1.lean
- build InstanceSC1 first try
- InstanceSC1 fixes round 1
- InstanceSC1 fixes round 2 (namespaces Frame./FrameG.)
- SC5 InstanceSC1 builds: isTrivial_iff_mutEquivSC1, N = 4 mTP + 7, (23,55,103). Writing SC6 PerProgramSC.lean
- SC6 PerProgramSC builds. Axioms + smoke test (scratch-M/AxiomsSC.lean, SmokeSC.lean)
- axioms SC OK; smoke 23x23 OK. Appended axiom comments. Final rebuild of all new modules.

## Status 2026-11-30 (SELF-CANCEL stage 1): SC1–SC6 all build, axioms clean
Files: Tang/SCInv.lean, SCMat.lean, SCCore.lean, SCGuard.lean, InstanceSC1.lean, Exec/PerProgramSC.lean.
Findings / corrections to SELF-CANCEL.md:
1. Claim 3 "Lean needs a constructive choice (dominant block matching)": NOT needed. For even m, every even E with
   Dof E = D, DHyp v D has det(E/2) odd (each off-diagonal 2x2 block of E/2 is a permutation matrix mod 2, since
   the two magnitudes differ by A ≡ 2 mod 4; F2 kernel argument with m−1 odd). For odd m, det(E/2) is always even
   (block-matrix-over-F2[S]/(S²−1) argument), so the mod-2 route fails exactly there; mTP is always even. The
   committed EmatP (and Emat) are used unchanged (`EmatP_mulVec_inj`, `Emat_mulVec_inj`).
2. Claim 4 details that the Lean proof needed: v_h (guard coordinate) stays 0 along prefixes without frozen
   letters (guard budget = 0 since v_frozen = 0); frozen rows stay nonzero on main (involution argument); the
   first-frozen-letter contradiction uses the kernel equation of f against positive main coordinates.
3. Data entries 2d (not 4d) and markers c_i = 2(i+1) suffice; F = ±2 pattern among the data rows pins their
   row gcd (as in the mirror variant); guard weights 4 p_f Q with Q = 11 odd; p ∈ {5..10}; K* = 4 (EmatP_four).
4. Size: N = 4m + 7 exactly as claimed.

## 2026-11-30T16:04:10-08:00 Stage 2 (N = 4m+4) started
- Math plan: new FrameQ (offsets Lq = |A|/2+4+2κ(i,j), κ = m·min+max injective) keeps DHyp (so det(E/2) odd via SCInv);
  decompGen (no base case) + Aut(B0) lemma => base case d = ±X; mod-4 exclusion of -L (products of refl ≡ I or Jm=-adj mod 4,
  NOTE: SELF-CANCEL says 'everything ≡ I mod 4' -> false for odd-length products, corrected: ≡ I or ≡ (X↦-adj X));
  self-freezing via QQᵀw_F=0 (QP=0 automatic for mate-constant rows, target rows independent);
  gcd: data rows G_c ∈ {4p_c, 8p_c}, p odd consecutive-odd -> disjoint. Checking Lam/vec2/wmat_gamma4.
- appended stage-2 plan to SELF-CANCEL.md; reading FrameP.lean fully to adapt into FrameQ
- FrameQ.lean drafted (removed placeholder); building
- FrameQ fixes round 1
- FrameQ builds. Writing SC2Core.lean (decompGen, aut_B0, base case, rowOrbit_pm)
- build SC2Core first try
- SC2Core fixes round 1
- SC2Core builds (aut_B0 done). Writing SC2Freeze.lean (self-freezing + data-only gcd identification)
- build SC2Freeze first try
- SC2Freeze: renamed IsOF->IsFrS (clash)
- SC2Freeze builds. Writing SC2Mod4.lean
- build SC2Mod4 first try
- SC2Mod4 builds. Writing InstanceSC2.lean
- build InstanceSC2 first try
- InstanceSC2 fixes round 1
- InstanceSC2 builds: isTrivial_iff_mutEquivSC2, N = 4 mTP + 4, (20,52,100). Writing PerProgramSC2
- PerProgramSC2 builds. Axioms + smoke (scratch-M/AxiomsSC2.lean, SmokeSC2.lean)

## Status 2026-11-30 (SELF-CANCEL stage 2): all build, axioms clean, smoke 20x20 OK
Files: Tang/FrameQ.lean, SC2Core.lean, SC2Freeze.lean, SC2Mod4.lean, InstanceSC2.lean, Exec/PerProgramSC2.lean.
isTrivial_iff_mutEquivSC2, NSC2 = 4·mTP + 4 (⟨a⟩ 20, ℤ² 52, S₃ 100); per program 192(Q+1)(nS+1)+76
(Antihydra 4108, K211 122764, K215 125068).
Corrections / precisions to SELF-CANCEL.md claims 5–6:
1. FALSE as stated: "everything in the reflection group is ≡ I mod 4". Each refl(vec g), g ∈ Γ(4), is ≡ Smat
   (X ↦ −adj X) mod 4, so products are ≡ I (even length) or ≡ Smat (odd length). Corrected statement used:
   −L_w ≡ −I is ≢ I and ≢ Smat mod 4 (entry (00,00): −1 vs 1 vs 0), so −L_w is still excluded.
2. Distinct offsets: disjoint weight ranges are not needed; it suffices that the smaller weight 4+2κ(i,j)
   is injective on unordered pairs (κ = m·min+max). The pair identification then uses min over the 4 edges.
   DHyp is kept, so det(E/2) odd (even m) holds by the stage-1 argument unchanged.
3. Self-freezing needs no nonnegativity: Σ_a (Qᵀw_F)_a² = 0 from QP = 0 (automatic for mate-constant rows)
   and the main kernel equations; independence of the *target* data rows f(L e_c) (L invertible).
4. Gcd identification without any odd anchor: data-row gcds are only pinned to {4p_c, 8p_c} (parity of the
   data); taking odd scales p_c = 2m²+5+2·idx makes these sets disjoint, and F-partners need p_h = p_g + 2.
5. Base case: σ ∈ Aut(B0) ⇒ (σa).1 = a.1 for all a, or (σa).1 = exch(a.1) for all a (needs m ≥ 3); gives
   d = X or d = −X; decompGen carries a generic source Shape.
- appended axioms/status. Final rebuild of all stage-2 modules

## 2026-11-30T16:32:51-08:00 Stage 3 (N = 4m+2) started
- Reading SELF-CANCEL claim 7 context and our Membership/MembershipNP (Msub, theta, faithful_A/B) to check claims at paper level.
- Paper-level analysis started (see journal notes below). Getting concrete normals vTP for rels=[] and z2Rels via #eval for numeric rigidity experiments
  Notes so far (stage 3 claim 7):
  * W_D ≅ free product of m Klein groups ⟨ρ_(i,f), ρ_(i,t)⟩ (off-block D ≤ −4 ⇒ m_st = ∞); C = ⟨π_i⟩ ≅ *Z/2;
    centralizer of the mate swap τ is C by free-product normal form (no Steinberg needed).
  * On Anti (τ = −1) D acts as the Gram matrix A of the normals (rank 4) ⇒ D singular for m > 4; the
    row-space invariant form is degenerate. The claimed flag argument "0 ⊂ L ⊂ L^⊥ ⊂ V ⇒ h⁻¹τhτ unipotent"
    only works in a 4-dim space where L^⊥ = L; in the 2m-dim row space g = h⁻¹τhτ fixes L pointwise but
    need not act trivially on L^⊥/L. Suspected GAP. Weaker statement suffices for the reduction:
    h L ⊆ S ⇒ ∃ c ∈ C, c|_L = h|_L.
  * Membership part: adjugate-type excluded (families) OK; Lam case gives a = w, b ∈ P = Stab(e₁ᵀ);
    ab(M) ⊆ {ab x + ab y = 0}, ab(w) = 0 ⇒ ab(b) = 0; P cyclic = ⟨p⟩ — need ab(p) ≠ 0 (check repNP).
- python rigidity experiment (scratchpad/rigid.py): BFS over free-product normal forms of W_D, test h L ⊆ Anti / ⊆ S for h ∉ C
  * Numerics (scratchpad/rigid.py, D = DmatQ, real repNP normals): reduced words of W_D up to 6 syllables (m=4,
    797k words) and 4 syllables (m=12, 1.33M words): NO h ∉ C with h L ⊆ Anti. Statement plausible.
  * Found an invariant nondegenerate form on U = Sym ⊕ f(V)⊗Q (B = Λ⁻¹ ⊕ 2·bil∘f⁻¹, Λ = sym parts of D rows),
    τ = +1 on Sym, −1 on f(V). With τ' = h⁻¹τh, g = τ'τ fixes L; generic linear algebra on W = f(V)+h⁻¹f(V)
    (dim 6) gives g on W/L with matrix [[−1,2],[2,−5]]⊗I (eigenvalues −3±2√2): NOT unipotent. So the
    "flag ⇒ unipotent" step of claim 7 is invalid; rigidity would need a discrete (ping-pong) argument.
- Checking repNP letters for the parabolic-stabilizer claim.
  * repNP: a₀ ↦ pad₀·pad₁ ↦ gmatH 0 = [[1,0],[4,1]] (first row e₁ᵀ). P := {b : e₁ᵀφ(b) = e₁ᵀ} is abelian
    (φ(P) ⊆ lower unipotent ≅ ℤ) ⇒ P ⊆ C_F(pad₀pad₁) = ⟨pad₀pad₁⟩ (primitive), ab(pad₀pad₁) ≠ 0 ✓.
    Membership part OK at paper level (needs a free-group centralizer / ping-pong lemma in Lean).
  * Gcd with 2 rows: no F-partners needed: distinct primes p₁ ≠ p₂ > K*/4 and source rows with a unit entry
    ⇒ source frozen gcd = 4p_c, target gcd = 4p_{c'}·g ⇒ p_{c'} | p_c ⇒ c' = c. OK.
  * Reduction of rigidity to x0: for g = h⁻¹ with g f(wL₀) = f(L₀), D-adjointness gives
    anti(h x0) = f(z_h) with z_h ∈ wL₀ (isotropic). U = Sym ⊕ f(V) is W_D-invariant so anti(hx0) ∈ f(V) always.
    Need: h ∉ C ⇒ z_h not in wL₀ / not isotropic. Testing numerically.
- numerics: anti(hx0) ∈ f(V) always; z_h never isotropic for 18k random non-C words (m=4,12). Checking sign of bil(z_h,z_h)
- numerics: bil(z_h,z_h) > 0 for ALL 37k random non-C words (m=4,12). Candidate lemma: bil(z_h,z_h) ≥ 0, = 0 iff h ∈ C. Reading FrameG faithfulness lemmas (inv_coreG etc.)
- Appended stage-3 paper-level check + decision (STOP: rigidity proof invalid; corrected route needs unproven x0-isotropy conjecture) to SELF-CANCEL.md. Stage 3 Lean not started.
- copying numeric scripts to lean/scratch-M/ for reproducibility; fixing path in my appended section
