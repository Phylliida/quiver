# Journal: dyadic-descent manuscript (started 2026-12-14)

Task (user): write a self-contained .tex proving correctness + polynomial time of the dyadic
decision procedure for mutation-acyclicity (source: dyadic-descent.zip = user's rough writeup +
implementation; Lean formalization exists: DyadicDecide decideDyadic_iff, DyadicDescent
reduceD_complete). Audience: Scott Neville / Sergey Fomin level (combinatorics + quiver facts,
not our machinery). Detailed exposition, not a sketch. Then grade with rubrics
(~/math/writing/rubrics R1+R2+R3, maybe R4) and iterate a few times.

## State
- docs/dyadic-descent/: DECIDE-SPEC.md, DESCENT-PROOF.md, WINDING-PROOF.md, descent_check.py,
  winding_check.py, src-zip/ (extracted zip). Agents: docs/formalization-survey/agents/DYAD1-3.md.

## Plan
1. Read user's tex (src-zip/writeup/dyadic-descent.tex), DESCENT-PROOF, WINDING-PROOF, DECIDE-SPEC,
   DYAD1-3, implementation.
2. Identify all ingredients + which are literature (Speyer–Thomas etc.) vs proved here.
3. Outline manuscript; write .tex in docs/dyadic-descent/manuscript/.
4. Compile; grade (R1/R2/R3 + R4-lite); iterate ≥3 rounds; record scores here.

## Log
- Read user tex (4 pages: integer descent, polytime sweep bound, decision steps 1–3, integer heights) and DESCENT-PROOF.md (DYAD1: spec, crossing table, soundness via ghost vectors, fuel bound, completeness: strict gap, route lemma, sweep anatomy, two-sweep invariant (M)+(J), endpoint permutation; gaps G1–G7). Next: DECIDE-SPEC, WINDING-PROOF, DYAD1-3 agent files.
- Read DECIDE-SPEC (DYAD2: decide = components; acyclic; unit/extension games (decideUnitC); wild: select
  (winding order + Perron rule + sign test + exactOrder type/β≠0), heights (beacon x = tλ+|b|+λ-|a|, t=2^{1/(n+1)},
  precision loop doubling to limit with 2^limit > 2n capE), descent, connectivity; YES via two_test_iff_U;
  corrections: D only upper bound; β(λ++λ-)≠0 test), WINDING-PROOF (DYAD3: BFS tree, fundamental cycles, chord split
  keeps GF2 independence, tree lemma ⇒ odd det, κ = η_o − δh is the unique solution ⇒ integral; Bellman–Ford n+1
  rounds), DYAD1–3 journals. Lean: decideDyadic_iff, std axioms.
- KEY QUESTION: which external/project theorems must the manuscript explain or cite: Speyer–Thomas, two-test
  criterion (Frames/TwoTest), SELECT theorem (select_stage, Perron rule), chamber theorem (axis_chamber), cap bounds
  (capE, gvec_le, ratio_le), extension theorem (unit case), FN/Neville Λ(B) theory. Next: find their paper proofs
  (writeup/readable-decidability.tex, frames-decidability.tex, docs/combinatorial-M, docs/lean-ug/...).
- Read frames-decidability.tex lines 1–363: reusable setup with proofs: Lemma coxeter (a–d), ST thm, NZ thm,
  transport at seed orders, certificate + Prop cert, StOk, shifted certificates, Ringel thm, Perron functionals
  (ℓ±, p, q, φ_u, t_{j,i}), ARROW INEQUALITY (θ_k<θ_l<ρ²θ_k, flow proof), rotation lemma, sections (admissible κ),
  positivity on a section, SLICE CHAMBER THEOREM, root test, heights cor, Perron signs (ℓ±(x)≠0 on roots),
  inversion sets, sign stability; frames, two Perron coefficients (ab λ+U⁻¹λ-ᵀ = χ(y+,y-)≠0). Lines 364–497 unread.
- No subagents (memory). Next: read mutation_acyclic_dyadic.py; locate paper proofs of: extension thm (unit case),
  SELECT, two-test criterion, cap bounds (capE, gvec_le, ratio_le).
- Python decide read. Dependency chain for completeness (wild): (C1) Theorem P (Neville 2409.17832; cite) ⇒ Λ(B)≠∅,
  winding order finds o0∈Λ (WINDING-PROOF); (C2) SELECT (acyclicity.tex §8: Perron rule ⇒ passing class O⁺ + transport;
  Lemma D); (C3) chamber+heights (slice chamber thm frames-decidability §3; CAP.md caps); (C4) descent completeness.
  Soundness (YES): descent frame + connected + certified ρ>1 + sign test ⇒ two-test soundness: Perron signs (c)
  (Ringel) + shifted certificate (ST) ⇒ certificate. Note: soundness only needs ℓ⁺(y⁺)≠0 (global sign g absorbs).
- SCOPE DECISION: full proofs for everything not published; cite published theorems (ST, Kac, Igusa–Schiffler,
  Happel–Ringel, Ringel spectral, Neville Thm (totally proper), Fomin–Neville Λ). Estimated 40–50 pp.
- Next: read acyclicity.tex §8 (SELECT) 1315–1527 + Lemma D; CAP.md; extension-algorithm proof source.
- SELECT proof (acyclicity.tex 1315–1527): Perron vectors z^{O,±}=X_O^{-T}λ±; zflip lemma (z'_x=−ρ^{±1}z_x at a
  source flip, FN Prop 4.4 T_x); uniqueness/Perron rule (k−k' const mod 2); Lemma D (d^t_k = −[lift of T_{t,k}],
  via NZ C=G^{-T} + Fu–Keller §6.6 + τ^{-1}D anti-equivalence); thm:select (passing ⇒ one-signed via deep sections
  Σ_m and Lemma D; some class passes via re-rooting r_m and stable lifts; uses (H3),(H4),(H5), Prop slice, Lemma
  perron(e)) — heavy cluster-category background in acyclicity.tex §2.3–2.4.
- Extension algorithm (finite/affine): proof sketch PROVER-INSIGHTS R12.1 + Lean UnitAlgo*/Unit*.lean (Seven's
  admissible companions (cite Seven PAMS), source game = numbers game, blocking ⇒ non-oriented chordless cycle ⇒
  isotropic vector, isotropic invariant RadAt, pivot companion Dmat, game2_noblock).
- Next: CAP.md (precision bound), then acyclicity.tex background §2.3–2.4 (T, sections, H1–H5) to judge SELECT
  proof length; then write outline.
- Read acyclicity.tex §2 background (H1–H5, Perron functionals (a)–(e), Tits cone, Dyer). CAP.md: capE from
  R₁, Ḡ, R̄ via Lemma heights/caps (acyclicity.tex §6), Lemma 9 E ≤ (nA)^{c(n)} = capExp — long chain.
- SCOPE QUESTION asked to user (full ~50pp self-contained vs ~25pp core + imported project theorems).
- USER CHOSE: FULLY SELF-CONTAINED (~50–60pp), cite only published literature.
- PLAN (sections, files sec-*.tex + main.tex): 1 intro; 2 prelims (mutation, companions, Coxeter lemma, roots, Kac,
  inversion sets, c-vectors/ST/NZ, certificates, shifted certs); 3 rep-theory background (cited: exceptional seqs,
  Igusa–Schiffler, Happel–Ringel, Ext right-exactness, H1–H5, Ringel spectral, Perron functionals);
  4 frames + two-test soundness; 5 dyadic descent (spec, crossing table, ghost soundness, fuel); 6 descent
  completeness; 7 Perron geometry (arrow ineq, rotation, sections, slice chamber, Perron signs);
  8 selection (Λ, Thm P cite Neville, winding order, Perron vectors, zflip, Perron rule, cluster cat facts,
  Lemma D, Selection thm); 9 heights (beacon=φ_u, genericity, precision/cap bound, rounding); 10 finite/affine
  (Seven companions, source game, blocking, isotropic invariant, pivot); 11 decision assembly; 12 complexity;
  App A example; App B Lean map.
- Reading queue: (a) frames-decidability 364–497; (b) acyclicity.tex Thm P §, Prop anyclass/seedorder/slice,
  §5 axis/Theorem M/slices; (c) acyclicity §6 caps + CAP.md; (e) Unit*.lean statements + Seven; (f) ExactOrder.
- frames 364–497 read: orbit test, Prop sound (shifted cert), Prop window (signs stabilize to sgn ℓ⁺(x_k) for
  m≥M+, via Perron signs (c) + sign stability), Thm complete (seed c-vectors frame passes at (0,1)), Lemma psdcox,
  Lemma psd (PSD ⇒ |b|≤2, via transport), Thm indef (Howlett/Ringel: not PSD ⇒ wild).
  TWO-TEST SOUNDNESS = Prop sound + Perron limit; needs only ℓ⁺(y⁺)≠0 (global sign absorbed by g) + Ringel (H5).
- Read acyclicity.tex seed orders (Prop seedorder a–c), Thm P (via Neville Lemma 4.7/5.8/5.11, FN Cor 14.10),
  Rem Pdirect (Seven cycles), Rem ISc, Lemma swap, Cor Lambda, Prop anyclass (frame at every λ∈Λ via FN Thm 2.14
  + FN Prop 4.4 rotation T_x = I + e_x b_x), Lemma gset.
- MATH NOTES: (1) two-test soundness needs only ℓ⁺(y⁺)≠0 (simple ρ) + Perron limit (Ringel strict dominance)
  + Kac + shifted cert + ST. (2) z_x ∝ p(d_x) ∝ y⁻·g_x (d = U0^{-T}G_t by NZ). (3) Beacon x∘L⁻¹ = c·φ_u needs
  a'b'<0, from Lemma ab + χ(y⁺,y⁻)<0 + sign rule q(ρ)>0. (4) cap: need M (entries of chamber simple roots in
  input coords) and R; reduces to lower bound of min ψ(g_i) (Liouville in Q(ρ,t)).
- Next: mutation_acyclic.py (sign_test, perron_vectors, orientation, linear_extension, ExactOrder, is_acyclic,
  components); then axiom-removal U0 (class-level Lemma D) and tau-shift docs; CAP.md.
- Python details: ExactOrder(dominance=False): f=charpoly c (Faddeev–LeVerrier), strip cyclotomic ('unit' if
  nothing left), squarefree h, largest real root>1 of h via Sturm ('none' if none), require f'(ρ)≠0; lp/lm = first
  nonzero rows of adj(ρI−c), ρ^{n−1}adj(ρ⁻¹I−c); q = φU⁻¹φᵀ (φ=lp+lm) ≠0 else 'none', flip lm if q<0.
  perron_vectors z± = U^{-T}λ± re-indexed by vertices. sign_test: no zero entry and StOk(U, ±sgn λ). _select
  reverses edges with opposite z+ signs, min-heap Kahn extension (None if cyclic), requires wild + sign test.
- Poly time plan: descent entries crude bound (c ≤ H+1 from checked integer gap; division k+2 ≤ H+2) ⇒ O(n⁴Z²) bits;
  exact algebraic primitives poly by standard results (cite Collins/Loos, Mignotte separation).
- Next: docs/axiom-removal/BLUEPRINT.md (route U0 class-level Lemma D), docs/tau-shift/.
- KEY REFORMULATION (mine, checked algebraically): z^{O,+} = U^{-T}λ+ ∝ L^{-1}y⁻ (coords of y⁻ in frame basis)
  = (g_a·y⁻)_a for seed frames (NZ GᵀC=I). One-signed Perron vector ⇔ y⁻ in ±open cone of frame.
  Also p(d_x) = ρ⁻¹ y⁻·g_x.
- SELECTION route (U0, class-level, from axiom-removal BLUEPRINT §3): F1 (dual of c-vectors ≤0 or projClass;
  Neumann series on positives-first Gram; Lemma inv), F2 (source round acts on d-vectors as class-level τ_C, via
  NZ Prop 1.4 left-end formula at sources), F3 (transjective classes tclass(m,i)=Φ^m P_i, p>0 on them; regular
  positive roots p<0<q — provable via Perron limit + Lemma inv), stabilization ⇒ existence; passing ⇒ one-signed
  via F1 at deep section root. Lean: Comb/TauShift, SelectExists, SelectPass, PrefixRoot, ClusterRound.
- Manuscript outline (12 sections + 3 appendices) fixed; see plan above. Next reading: TauShift/SelectPass docstrings.
- Checked Python algebraic primitives: Faddeev–LeVerrier; strip_cyclotomic d ≤ 2n²+2; squarefree via qgcd;
  Sturm over Q; largest root in (1, 1+max|h_i|]; dyadic bisection (h has no rational roots since f reciprocal-ish
  with const 1 ⇒ rational roots ±1 are cyclotomic); Rho.sign = 48 refinements, gcd zero test, refine.
- DECISION: Selection via class-level route (F1 elementary; F2 from NZ Prop 1.4 left-end formula + DWZ
  sign-coherence; "passing ⇒ one-signed" via ST at deep slice root Q_Σu + F1 + slice chamber classification
  of Γ_u-positive roots (tclass sign = sgn(u − t(x)); regular positive roots p<0<q via Perron limit + Lemma inv)).
- NOTATION FIXED: G = contact matrix (descent); 𝔊_t g-vector matrix; S_U = U+Uᵀ; E_Q Euler matrix of acyclic Q;
  Φ_Q; frames L: LᵀE_Q L = U.
- WRITING ORDER: main.tex preamble → sec-prelim → sec-spectral → sec-descent → sec-complete → sec-perron →
  sec-select → sec-heights → sec-finite → sec-decide → sec-complexity → intro → appendices.
- TOOLING: texlive store path gone. Compile with
  XDG_CACHE_HOME=/tmp/texcache /nix/store/gc9w53sk5lvbxh1d5lggyynqw11p8zsa-tectonic-0.17.0/bin/tectonic main.tex
  (downloads packages on first use; works).
- WROTE main.tex (amsart, \input sections) and sec-prelim.tex (quivers/components, companions + Lemma coxeter,
  real roots + transport + Kac + simplerefl + inversion sets of Φ^{±1}, seeds/ST/STrep(a–c) + seed orders cor,
  StOk + shifted certificates). Dropped (d) generation (not needed: only L(Δ_U) ⊆ Δ used).
- SIGN-RULE COMPUTATION (for §heights): λ±U⁻¹λ±ᵀ = 0; λ+U⁻¹λ−ᵀ = χ(y⁺,y⁻)/(a+a−); q_rule = (λ++λ−)U⁻¹(λ++λ−)ᵀ
  = (1−ρ)χ(y⁻,y⁺)/(a+a−), χ(y⁻,y⁺)=ℓ⁺(y⁺)>0 ⇒ q_rule>0 ⟺ a+a−<0 ⇒ beacon∘L⁻¹ = sgn(a+)·κ·φ_u, κ,u>0.
  Descent is invariant under w ↦ −w.
- Next: sec-spectral.tex (wild, Ringel, Perron functionals (a)-(d), frames, two coefficients, two-test soundness).
- WROTE sec-spectral.tex: wild def, psdcox, Ringel thm (+remark on strict dominance, A'Campo), Perron functionals
  lemma (a)–(e) (ℓ⁺(y⁺)>0 via Φ^mP_i negative + Perron limit), frames def + lemma, two coefficients lemma (incl.
  λ±U⁻¹λ±ᵀ=0 and sign rule), sign test def, Theorem twotest (YES soundness), remark.
- Verified by hand the user's triangle example (k=5 and general k): division q=k, heights → (1,1), G_31→0,
  G_21→−2, V=[[1,0,−2],[0,1,−2],[0,0,1]].
- Next: sec-descent.tex (overview/intuition, Algorithm spec, example, crossing table, ghost soundness, fuel).
- WROTE sec-descent.tex: idea, Algorithm D1–D7 (faithful to Python incl. guards), Example triangle, integer gap,
  crossing table, completed sweep lemma, ghost invariant I1–I5 (with division real-root chain x_m,y_m),
  soundness thm, termination (Φ fuel) O(n⁵Z) arithmetic ops.
- TODO verify: (i) ghost pair after division in slot order triangular with −2; (ii) chain x_{m+1}=s_{u'}(y_m),
  y_{m+1}=s_{v'}(x_m); u=x_k, v=x_{k+1}? (check numerically); (iii) DESCENT-PROOF's conventions for which slot
  gets which label after crossing (Python: slots exchanged BEFORE cross).
- VERIFIED numerically: division chain x_m,y_m and u=x_k, v=x_{k+1}; post-crossing slot pair triangular with
  upper entry γ in both geometries (shorter left/right), ordinary η=±1 and division.
- Next: re-read DESCENT-PROOF §5 for completeness details, write sec-complete.tex.
- Re-derived all of DESCENT-PROOF §5 by hand (strict gap via infinite inversion set; route via IS + HR + right
  exactness; anatomy items 1–4; monotone y; two-sweep invariant (M),(J1),(J2) incl. the three-label position
  case analysis; no exceptions; endpoint permutation via (A⁻¹)_ii ≥ ΣR²). All OK. Writing sec-complete.tex.
- WROTE sec-complete.tex (valid input def V1–V4, Thm dcomplete, valid-frame inv, strict gap, rep facts R1–R4,
  route lemma, anatomy, monotone, two-sweep (A)/(B), proof). Checked IS Thm 4.1 text locally (opposite order
  convention noted in R2). HR Lemma 4.1 cited from memory (Trans. AMS 274 (1982)) — VERIFY if possible.
- Next: sec-perron.tex (Perron geometry: tclass signs, regular positive roots, sections/slice chambers, arrow
  inequality) — needed for heights + selection.
- Read frames-decidability §2 (lines 139–300): elementary slice chamber theorem (arrow inequality by flows,
  rotation lemma, sections Γ^κ via admissible κ, positivity on a section, slice thm), root test, bounded height cor,
  Perron signs (ℓ⁺(y⁺)>0 via arrow ineq; ℓ±≠0 on roots via slice chamber), inversion sets, sign stability.
  → sec-perron.tex will transcribe these (adapted notation).
- HEIGHTS ANALYSIS: python normalizes λ± by |first nonzero entry| (a,b>0), ψ = tλ+/a + λ−/b, /‖·‖∞, ×2^bits.
  ψ∘L⁻¹ = ε κ φ_v, v = a|a+|/(t b|a−|), κ>0, ε=sgn(a+)=−sgn(a−). Generic since t=2^{1/(n+1)} ∉ Q(ρ) (Eisenstein,
  degree n+1 > n). w ↦ −w invariance handles ε. At bits=limit, err=0 and w itself must be positive on hidden
  simples: need S·ψ̂(γ_a) > (3/4)‖γ_a‖₁ — the CAP bound. Radical (V4): Φ fixes ker C ⇒ ℓ± vanish there.
- Next: read CAP.md §2–5 + Lemma 9 to transcribe the cap proof.
- CAP: no shortcut found (direct Liouville on h_min is circular: conjugate bound needs ‖g‖ ~ 1/h_min). Must
  transcribe the Lean "LR chain" (UserImpl/Cap/*: capB0, capCB, capX1, capXv, capDelta, capHt(Kc,nuLow), capRfr,
  capG, capRbar, capEL ≤ capE = (n(1+β))^capExp). Python heights normalize λ± by first nonzero entry (Lean zeta_eq
  uses sageS, adjR rows, k0,k1). Reading CAP-LEAN-BLUEPRINT next.
- DESIGNED own cap proof (follows Lean LR chain, my constants): X=(n−1)!(2Θ)^{n−1} adj entries; β₀=⌊√(n+Θ)⌋ (trace
  lemma: Σb²≤n+trΦ); ρ−1 ≥ (Θ+1)^{−(n−1)} (min poly at 1); δ=log ρ/(2(2n+1)) ≥ capDelta; heights at δ-good v':
  φ/√v' ≥ min(δ,2)√|pq| (transjective: 2sinh ≥ log; regular: AM-GM); ν ≥ M_N^{−(n−1)}(2Θ)^{−(n−1)},
  M_N = nβ₀(n−1)!(Θ+(1+β₀)^n)^{n−1} (ν=|(Eᵀadj(ρI−Φ))_vv|/|f'(ρ)|); K̄ = nA·X·(2Θ)^{(n−1)²};
  normalized entries ≤ X^n; H_t=(2^{1/8}Θ+1)√(X^nK̄)/(δ√ν) (square-root trick with K_{k,k∓});
  R_fr=(1+β₀)^n H_t (≤ n wall crossings, each ×(1+β₀)); G=A^{n−1}R_fr β₀ (M⁻¹=U⁻¹MᵀE_Γ);
  R̄=3X²(3nGX²)^{d−1} (Liouville in Q(ρ,t)); need G·R̄ ≤ (nA)^{⌈c(n)⌉} (check numerically + symbolic).
- SELECTION design: passing ⇒ one-signed via NEW SHORT PROOF: passing ⇒ gΦ^kL are c-vectors of seeds t_k (ST)
  for all large k; z ∝ (p(d_a)); F1 for t_k: gΦ^kd_a ≤0 or ∈{P_i}; infinitely many k ⇒ g·sgnℓ⁺(d_a) = −1 ∀a.
  Existence via τ-shift (F1 + NZ left-end formula at sources (F2) + stabilization), then Perron limit.
- Next: check NZ Prop 1.4 statement locally; write sec-perron.tex.
- SELECTION PROOF DESIGN (worked out by hand, 2026-12-14):
  S0 Flip calculus: M_ρ(O)=X+ρXᵀ (X companion in vertex labels); z^O spans ker M_ρ(O) (= ρ⁻¹-eigvec of c).
     Source→sink flip at v: M(O')=D M(O) D⁻¹, D=diag(−ρ at v) ⇒ z'_v=−ρ z_v. Invariant: o(x,y)·s_x s_y per edge.
     Frames rotate: (x_1..x_n) at σ ↦ (x_2..x_n, −Φ⁻¹x_1) at rotated σ (checked A2 example). Orders with same
     orientation ↔ commutations. ⇒ all orders in flip class of a seed order have frames.
  S1 existence: τ-shift (λ+): t_m = t(srcRep m ++ ks), D_{t_m}=τD^m(D_t) (F2), τD-orbit hits −P_i ≤ once ⇒
     D=Φ^mW ⇒ C=Φ^mC' ⇒ Perron limit ⇒ seed order of t_m passes λ+.
  S2 passing ⇒ z one-signed: twotest ⇒ gΦ^mL c-vectors of seeds t_m, same seed order; duals d^m=gΦ^m d^0;
     z_a = ρ p(d^0_a); F1 ⇒ d^m ≤0 or ∈{P_i}; d^0 real roots (left dual e_a = s_{w1}…s_{w_{a−1}}w_a; d=−Φ⁻¹e)
     ⇒ ℓ+≠0 ⇒ Perron limit ⇒ sgn ℓ+(d^0_a) = −g ∀a.
  S4 Perron rule follows from S0+S1+S2.
  F1 proof: positives-first seed order (commute negative-before-positive pairs), V=WᵀE0W blocks I−M, Neumann;
     D=WV^{-T}, left dual E=WV⁻¹, d=−Φ⁻¹e; inversion lemma. (**) at source k: d_a=P_k ⇒ c_a=e_k; row k of
     G=E0ᵀD equals e_aᵀ or ≤0.
  F2 PROOF (new clean version): Γ_j := s_1⋯s_j (B0 reflections), R_j = arrows between {1..j},{j+1..n} reversed,
     order π_j=(j+1..n,1..j). Facts: Γ_jᵀE0Γ_j=E_{R_j} (rotation lemma), Γ_j P^{(j)}_x = P_x (x>j) (rows x>j of
     Γ_j⁻¹ are e_xᵀ), Γ_j e_{j+1}=I_{j+1}, Γ_{j+1}=Γ_j S_k (S_k=J_k+R_j^{k•}), Γ_n=Φ.
     Claim: Γ_j D^{(j)}_t = liftD_j(D^{(0)}_t) ∀t (lift P_x↦I_x, x≤j). Step: NZ left-end C^{(j+1)}=E(ε)C^{(j)},
     E(−1)=S_k (⇒ S_kS_k=I, same duals; no d^{(0)}=P_k), E(+1)=J_k (S_kJ_k=I+R^{k•}; D''=D(I−w e_aᵀ),
     d''_a = d_a − E^{-T}R_jᵀe_k = e_k ⇒ Γ_j e_k = I_k ✓). At j=n: Φ D_{ks} = liftD_n(D_{srcRound++ks}) ⇒ F2.
  STILL NEED: (P) seed orders have prescribed windings (re-read acyclicity §7 Remark Pdirect + WINDING-PROOF),
     Pretzel citation, mutation_acyclic_dyadic.py full read (which λ±, final checks).
- (P) decision: cite Theorem P via [Ne Thm1.1, L4.7, L5.8, L5.11] + [FN Cor 14.10] (audience's own papers), remark
  on direct Seven-style proof (Lean SevenCycles). Winding w_C = (circ_B(C) − circ_O(C))/2 (derived) ⇒ Λ = orders
  whose orientation has circulation circ_B − 2[C oriented] on chordless cycles ⇒ Pretzel flip-equivalence.
- WINDING understood: η_o(u,v)=[v before u] for arrow u→v; κ=η+h_u−h_v (tree-normalized); BF constraints
  1 ≤ Y_v−Y_u+Nκ_uv ≤ N−1 (N=n+1), feasible Z=N h+pos_{o'}; sort by Y mod N ⇒ η_o = κ + q_v − q_u ⇒ same periods.
  Basis: BFS tree + fundamental cycles split by chords (GF2 independence kept); A mod 2 invertible (tree lemma) ⇒
  x* unique ⇒ κ = κ_{o'} on non-tree arrows. Target = +1/−1/0 (oriented along/against traversal / not oriented).
- PYTHON FACTS (mutation_acyclic_dyadic.py): _connected: acyclic or _extension_succeeds → YES; _select (winding,
  base wild, z+ signs no zero, flip opposite-sign edges, Kahn extension, selected wild + sign_test(lp)); heights
  ψ = t|b|lp + |a|lm (a,b first nonzero entries), rounded 2^bits·lo/size (|w−ψ'|≤3/4 with ψ'=2^bits v/size);
  err = int(bits<limit); YES iff sym(V) connected; Obstruction → NO; MorePrecision at limit → NO.
  n ≤ 2 always acyclic ⇒ wild branch has n ≥ 3.
- CAP CHAIN (mine; cap_check.py in manuscript/, worst ratio lnE/budget 0.51 over n=3..60, β≤1e100):
  Θ=nAⁿ; X=(n−1)!(2Θ)^{n−1} (adj entries of ρ'I−c, ρ'I−c⁻¹, |ρ'|≤Θ); β₀=⌊√(n+Θ)⌋ (trace lemma);
  M_N=nβ₀(n−1)!(Θ+(1+β₀)ⁿ)^{n−1}; ν ≥ ν_low=M_N^{−(n−1)}(2Θ)^{−(n−1)}; K̄=nA·X·(2Θ)^{(n−1)²};
  δ=(Θ+1)^{−(n−1)}/(4(2n+1)); H_t=(1+2^{1/8}Θ)√(K̄Xⁿ)/(δ√ν_low); R_fr=(1+β₀)ⁿH_t; G=A^{n−1}R_fr β₀;
  R̄=3X²(3nGX²)^{n²+n−1}; need G R̄ ≤ (nA)^exp. Liouville with λ−' = row of adj(ρI−c⁻¹) (normalization-free ratio).
  Final positivity: 2^limit > 2n(nA)^exp ⇒ w·g_a ≥ (2^bits−1/4)/R̄ − (3/4)nG > 0.
  TODO: symbolic proof (sympy, substitute n=m+3, positive coefficients).
- NEXT: read finite/affine sources (POLY-BLUEPRINT 380–440, PROVER-INSIGHTS R12.1), then write sections.
- FINITE/AFFINE (R12.1) understood so far: source game = numbers game on |B| of acyclic H (ancestors with z=0 are
  mutated as sources: no change to z; firing source i: z_i→−z_i, z_j→z_j+z_i|b_ij|); bound via R10.2 count
  #{v∈S: p(v)>0} drops by 1, |S| ≤ C(s+3,3) (cubic polynomials F_v(w)=6δ). Block ⇒ minimal positive q has
  nearest nonzero ancestor a with z_a<0 ⇒ non-oriented chordless cycle d→q, a→…→q, a→d. Admissible PSD
  companion ⇒ radical vector on cycle ⇒ PD: no block; corank 1: unique positive p. Game 2 (d=p over rest) needs
  Lean pivot_aT / game2_noblock — my quick "D admissible" check FAILS on non-consistently oriented paths, so must
  read Lean UnitPivot*.lean for the precise invariant.
- FINITE/AFFINE full proof structure (from Lean Unit*): choose v with RadAt(S,v) (every nonzero isotropic vector of
  the c-vector companion S has x_v≠0; exists: rad_base via c-vector independence + full support of radical of
  connected PSD Cartan); RadAt survives mutations at k≠v; intermediate games never block (block ⇒ non-oriented
  chordless cycle avoiding v ⇒ isotropic vector vanishing at v); H's Cartan PD (restricted companion and Cartan both
  admissible ⇒ sign-conjugate (uniqueness via coboundary mod 2)) ⇒ numbers-game bound; final game block ⇒ unique
  positive p, cycle C (p sink on C) isotropic x0 ⇒ RadAt(S,p), V∖{p} acyclic, no chordless cycle avoids p,
  Dmat(B,p) admissible ⇒ S = εDε (DForm); DForm survives source mutations (green_out/red_in from seed order
  sign rule: a_vw>0 on v→w ⇒ v red, w green); pivot-game block ⇒ cycle with exactly one positive D-entry yet
  non-oriented ⇒ contradiction. Admissibility of S from seed order + Theorem P (winding parity).
- NOW WRITING remaining sections in order: perron, select, heights, finite, decide, complexity, intro, appendices.
- WROTE sec-perron.tex (arrow ineq rewritten cleanly, rotation, sections, slice chambers, pervanish, stability).
- F2 FINAL (verified by hand): X_j(t)=Γ_j D^{(j)}_t; step k=j+1 (source of R_j): ε=sign of col k of (C^{(j)})⁻¹ =
  sign of k-th coords of d^{(j)}_a (col k of E_{R_j} = e_k); (∗) ⇒ ε=+1 iff some d^{(j)}_a=P^{(j)}_k. s_k^{(R_j)} =
  s_k^{(Q0)} = J_k+[R_j]_+^{k•} as matrices. ε=−1: Γ_{j+1}C^{(j+1)}=Γ_jC^{(j)} (no change). ε=+1: column P_k ↦ I_k
  (Γ_jP^{(j)}_x=P_x for x>j; Γ_je_k=I_k; dual column a0 becomes e_k). No double replacement (I_x≠P_y for y>x).
  ⇒ Φ D_{α(s)}… : ΦD^{(0)}_s = lift(D^{(0)}_{α(s)}) ⇒ each d-column hits −P_x at most once ⇒ eventually D_{m+1}=ΦD_m
  ⇒ τ-shift C_{t'_k}=Φ^kC_{t'_0}. Existence of λ+-passing seed order via Perron limit.
- PASSING ⇒ ONE-SIGNED: z ∝ L⁻¹y⁻ = (χ0(d_a,y⁻))_a = ρ(p(d_a))_a; (∗) for seeds gΦ^mL ⇒ sgn p(d_a) = g.
- FLIP: M_ρ(O)=X+ρXᵀ, z∈ker, source→sink flip: D=diag(−ρ at v). Rotation of frames: (w1..wn) ↦ (s_{w1}w2..s_{w1}wn, w1).
- HEIGHTS: v∘L⁻¹ = sgn(a+)κφ_u; t ∉ Q(ρ) ⇒ generic; size ≤ (4/3)max|v_k|; final positivity needs GR̄ < 2(nA)^exp.
- DESCENT BITS: c < 1+H from integer gap ⇒ multipliers ≤ H+2 ⇒ entries O(s + n⁴Z log H) bits on every input.
- SCOPE DECISION (context budget): cap chain written as structured proof with constants of the Lean chain; final
  arithmetic inequality proved by log bounds + cites Lean capEL_le. Report this honestly to the user.
- WROTE sec-select.tex (duals, Coxeter shift via NZ left-end, τ-shift, passing thm, Thm P cite, FN wiggle cite,
  frames along Λ, flip invariant, selection thm, winding order). WROTE sec-heights.tex (height row, transport
  lemma, rounding, valid at every precision, final precision corollary, cap proof steps 1–9 with Lean constants).
  CAVEAT to fix in grading: cap Step 4/5 are sketches (ν_low and K_c explicit formulas not written out) — be honest.
  Step 1 X definition: used n!(2Θ+1)^n (Lean capX1 uses capCB=2nAⁿ+1 — same).
- NEXT: sec-finite.tex, sec-decide.tex, sec-complexity.tex, sec-intro, abstract, appendices, biblio; compile.
- Resumed after interruption; sec-finite drafted. Audit dependencies, cap, pivot and bit-cost proofs before assembly and rubric rounds.
- Audit: spectral remark missing minus sign; guard exactness and agreement of examples next.
- D1–7 cross-checked. Need distinguish arithmetic state and rejected intermediate values. Checking examples and bit primitives.
- G7 concerns 2k reparameterized; no parity problem. Found mutation relabelling inverse typo. Inspect NZ conventions, Lean scope, Sturm normalization, bibliography.
- Precision rewrite: strip rho^(n-1) before conjugate bounds; use X=(2 n Theta)^(n-1), weighted spectral projectors, check exponent algebra. Checking source references and rubric criteria.
- Rewriting cap without Lean shortcuts. P=n(1+beta), X<=P^(n²-1); lower projector bound on rotated slice, upper at input. Whole exponent <= n^6/4+n^5+11n^4/2+21n^3/4+5n²/2+2n. Use signed target frame to absorb global sign.
- Plan: avoid strict dominance/positivity attribution issues. Use PF on (tN+N^T)/(1+t), arrow inequality for simple root, and rational nonnegative orbit series for eventual signs. Check dependencies.
- Plan to remove derived categories: derive seed Gram from ST(1.4) and Igusa–Schiffler; prove B^t congruence by induction. Check conventions and source labels.
- Replace strict dominance with elementary Perron pencil + nonnegative series proof; move flow bound before Perron lemma; derive signs for root orbits only. Replace derived-category STrep with ST+IS and elementary extension calculation.
- Source checks: IS uses sink-first numbering, same exceptional convention. Added Hom/Ext proof for exceptional case, PF proof. Next give direct winding+flip-class proof, explicit pivot and bounded games.
- Finite branch: explicit pivot update, cycle support uniqueness, ancestor termination and O(n^8) steps. Next expand selection, winding, bounds and assembly.
- Wrote direct Seven-type winding proof and constructive commutation lemma. Next: check triangle, proof of polynomial height of rational remainders via degree-bounded Bezout system, exact bit costs.
- Resuming assembly after cap, pivot and spectral rewrites: check current state, assemble manuscript, compile, audit and grade.
- Check saved audience/scope; verify selection, finite/height and decision interfaces against implementation.
- Confirmed control flow, first trial and rejection logic. Checking seed, selection, spectral interfaces and example before assembly.
- Assembly: polynomial Euclidean sequence via normalized unique Bézout pairs, bisection, conjugate bounds, costs. Add decision and bit proof.
- Writing decision, polynomial cost and example. Negative instance 2,−2,2 has f=(x−1)^2(x+1); positive triangle gives z signs +−− at initial order.
- Decision and complexity drafted; checking current reference versions and example trace; prepare intro and appendices.
- Add introduction, references, worked examples and Lean crosswalk, compile with cached Tectonic.
- First full source assembled. Tectonic reported 429 despite --only-cached. Locate cache directory/bundle format or alternate installed TeX.
- Tectonic cache populated in /tmp/texcache root, but this environment looks in /tmp/texcache/tectonic. Build from separate cache copy.
- Try standard online build using copied cache, also check existing LaTeX package locations and availability of TeX Live CTAN archive mirror.
- Full draft compiled; command timed out only during subsequent system search. Round 1: collect PDF/lint, verify completeness lemma and spectral signs.
- Round 1 substantive audit: check strict gap, invalid state boundaries, pivot proof and citations. PDF 39pp; stale build date and two overfull equations.
- R1 audit found wrong direction: (I5) certifies inverse frame, not forward preservation; add direct root recurrence division. Also check weighted Igusa–Schiffler scope, and exact details of NZ.
- Review 1: R2 gate for missing forward-root proof. Save baseline and patch descent, guard state, edge cases, sign/notation issues, improve TeX readability.
- Revised to 45 pages. Complete first-pass replacements in selection and Lean note, verify locators and example checksum, test Python suite.
- All six Python regressions pass. Fix split-line replacement. Round 2: investigate sign/duality over root orbits and notation clash C_Q vs C_t and kappa; check exact paper metadata.
- Finish pass 1 replacements; check proof roles and theorem locators for round 2.
- Round 2 audit adds explicit relabelling, validity and projection conventions. Check locators via metadata only; grade with criterion-level evidence table.
- Explore illustrative examples of finite pivot and a passing sign test on a NO input. Confirm NZ sign-coherence locator and triangle invariants, before round-2 revisions.
- Round 2 details: rank-four obstruction is an excellent reader test. Search small affine example with a blocked game followed by a successful game; verify dual indexing and exact matrix paths.
- Small pivot found (upper 0,1,1,1,-1,1): at H={1,2,4}, d=3 block, then pivot 4 fires 2. Verify explicit sign-test rejection example and a pivot trial under increasing-order extension.
- Round 2: separate scalar/section notation; add reader guide to coordinate changes, rewrite source rerooting and pivot argument, add two small examples and rejection regression.
- Round 3 audit: 46pp clean build. Save snapshot, inspect exact paper links, run end-to-end examples and mathematical checks.
- Pass 3: check display metadata and internal names. Distinguish normalized rows, order orientation, error notation and dual indexing. Inspect paper-only metadata via Crossref where available.
- Crossref confirmed IS, ST, Ringel page ranges; other lookups incomplete. Pass 3 revisions: distinguish matrix names, add rank-four rejection, polynomial loop/congruence explanations and readability changes.
- R3: bold math font missing offline; use sans serif C matching cached font. Verify fresh build from full sources.
- Final grading: generate weighted criterion evidence across three snapshots plus final. R2 G2 on original (wrong citation direction); no editorial score is a correctness certificate.
- Self-assessment across the four saved PDFs (full weighted breakdown, gates and evidence in REVIEW.md):
  draft 39pp R1=73.6, R2=50 G2 cap (61 raw), R3=65.6, weighted 62.6;
  revision 1 45pp R1=81.0 R2=72.8 R3=71.6 weighted 75.8;
  revision 2 46pp R1=90.5 R2=89.0 R3=78.4 weighted 87.5;
  revision 3 48pp R1=92.6 R2=92.7 R3=79.1 weighted 89.9.
  These are retrospective, non-independent writing scores, not evidence of theorem correctness. Next: clean-room build and package.
- Clean build from only the 16 TeX files: 48 pages; same extracted words as the reviewed PDF (line reflow in Lemma 7.9). Zip tested: ../dyadic-descent-manuscript.zip contains TeX sources, reviewed main.pdf and REVIEW.md. No Python or Lean sources included.
- New task: mathematical simplifications, not textual compression. Trace dependencies, distinguish unchanged implementation from possible variants; no manuscript edits.
- Candidate: §3(d) eventual signs follow by evaluating one generic chamber height along the orbit and using finite inversion sets of its rotation, no rational series. Examine §3/§7 and cyclicity of implications.
- New §7 simplification: build a sequence of c-bases directly by changing the hidden quiver at successive sinks n,…,1, via ST not a re-root formula. At sink k, -e_k present forces all other columns have k-coordinate 0; replace it by e_k (others unchanged), move from last to first. Otherwise apply s_k to all columns; +e_k can only flip in a way that preserves the ST inequalities. Dual p sign charges the exceptions exactly once per label. Check exchange identity and signs against §2. Would delete both NZ and DWZ dependencies.
- More: no dual lemma needed. For passing order rearrange positives-first, U blocks A,D with nonpositive uppers. Uᵀ z=λ and U z=-ρ λ ⇒ z_+=A^{-T}λ_+>0 and z_-=-ρ D^{-1}λ_->0. Sink bookkeeping: z is coordinates of y^- in frame, other coordinates unchanged by exceptional update, z_a switches negative→positive. Only maintain triangular StOK frame, not even actual seed. 
- §8 simplification: work only in final simple basis Q1. The wall interval (max projective slope,min translated projective slope) already contains u, and has a bounded algebraic interior point by mediant. Choose algebraic PF vectors there directly. Lemma ab gives bounds on product of row scales, balance of u gives each individually. Use algebraic interior test functional to bound columns; no grid, wall crossings, auxiliary chamber, projector. Need exact exponent check. Another variant: pick one hidden endpoint height directly via y± and norm.
- Stronger §8: In final Q choose y± via right/left adjugates of ρE+Eᵀ (smaller). αℓ⁺−δℓ⁻ positive on simples ⇒ δ/α strictly between ρ⁻²θ_i and θ_i by P_i,I_i. Bound |a/b| from first entries and |ab| via §3. Interior proxy in same basis by summing boundary rays of {(r,s)≥0 : rℓ⁺−sℓ⁻≥0}. This does not even use wall slopes or projectives for scaling if one uses nonzero opposite-sign constraints. Need justify small explicit powers uniformly n≥3.
- Alternative to optimize precise power: conjugate-product estimates via Mahler(f); investigate stronger simplification via signed product of input and hidden heights rather than independent unit norms.
- §6 can replace global admissible sections by greedy balancing projectives: cut upper thresholds by rotating sink with largest t(P)>u and then lower ones via source with smallest ρ²t(P)<u. Strict progress in sum of distances to target intervals. §5 two-sweep via first repeated traveller/barrier. §8 explicit estimate: bound hidden and input rows via adj(ρE+Eᵀ)E, common product bound with Mahler f≤D^n, H_id≤D^{1.5n²}, Y=∏Hσ≤D^{.5n³+2n²−n}, W=∏Xσ≤D^{2n²−n}. H and X cancel in M bound by choosing sum of boundary rays; verify against e(n) for n≥4 and d≤8 at n=3. Test §7 calculation over integer random seeds.
- Check whether route has an existing combinatorial proof and verify exact §7 edge cases. No changes to .tex.
- Run exact sign/triangularity/exception bookkeeping stress test on c-vector bases under successive sink changes. Check explicit single-chamber exponent algebra.
- Test passed (480 starting seeds, 13,200 steps incl 143 exceptions). Single-chamber bound works: [G] ≤ 5n^3/4+17n²/2; [G R] ≤ d(5n³/4+11n²) < e(n), with d ≤8 for n=3. Prepare standalone proof note, keep manuscript unchanged.
- Draft a companion simplifications note with four modular replacements. Keep all original TeX files and reviewed PDF as-is. Add explicit estimates and state clearly which formal theorem is not being replaced.
- Check exact Buan–Reiten–Thomas lemma for the route dependency option before citing. Locate shortest presentation route for geometric signs.
- Check BRT lemma directions and warning about first-repetition argument in DYAD1.
- Verified BRT arXiv:1005.0276 Lemma 1.3(d,e) as optional citation; G1 resolved by relative-order proof explicitly excluding nonorthogonal interveners at both crossings. Write separate companion note.
- §§1–3 written (triangular solve, hidden sink, chamber balancing, first repetition); write §4 same-chamber bound and §5 winding variant, then test build.
- Correct TeX command for trace; check output, independent symbolic exponent comparison, additional wording/citation audit.
- Corollary: for continued sink rounds, actual coordinates W^{-1} y^- all eventually positive by triangular solve at exact orientation ℓ⁺ W. Thus #exceptions equals initial count of negative coordinates exactly. Add to draft and tidy reproducibility check.
- Extra check: compute exact Perron coordinates for the 480 frames to compare the actual exception set (no numerical tolerance). Review scopes and avoid overstating test evidence.
- Use ExactOrder for the initial Q only, calibrate y^- by its first entry and evaluate z via U^{-T}W^T E^T. Control test length separately from proof.
- Upgrade independent arithmetic checks of exception predictions and bounds; ensure use of original B in exact verification.
- Exact predicted exception set = observed in 480/480 generated seeds on ranks 3–8; 13,200 sink steps incl 143 negative-simple encounters. Add explicit count corollary and interpretation. Keep scope clear: external reroot references only removed from new proof, working arguments not formalization.
- Companion note complete: ../simplifications/shortcuts.{tex,pdf} (7 pages) and sinkcheck.py; manuscript algorithm, source package and Lean unchanged. Same-chamber cap proof uses an elementary Mahler bound and gives sufficient O(n^5 log(n(1+β))) bits. Not formally verified; review proof before lowering cutoff. Alternative winding changes the implementation only.
