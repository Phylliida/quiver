# CKF journal

## Goal
`calderoKeller_psd` (CK Thm 4 for finite/affine = PSD Cartan), plus BGP (forest orientations) and Ã cycles
({p,q} classes + mutation invariance). Lean dir `lean/QuiverMutation/CKFin/`. Standard axioms only.

## Current state (DONE, 2026-12-07)
- `QuiverMutation.CKFin.calderoKeller_psd` PROVEN (exact requested signature, IsPSD (cartan Q)); covers forests,
  Ã cycles and disconnected inputs. Also `bgp`, `atilde_reflEquiv_iff`, `atilde_mutEquiv`, `same_graph`,
  `chi2_eq_of_mutEquiv`, `chi2_cycQ`. #print axioms: [propext, Classical.choice, Quot.sound] for all
  (CKFin/CheckAxioms.lean). No sorry/axiom. 12 files, 2546 lines, all build.
- Files: Flip (flips, sink/source sweep, ReflEquiv lemmas), Transport (topological orders ∈ Λ, transport,
  chi2 invariance), Finite (integer Lagrange reduction), Frame (Dyer ⇒ same graph), Cyc (ugraph, cycQ),
  Graph (PSD connected non-forest ⇒ cycle), BGP, CycleClass (reflection classes of cycles), CycDet
  (chi2 of a cycle via periodic tridiagonal determinant), Atilde (Ã theorems), Main (assembly, components),
  CheckAxioms.
- Route actually used: coordinator's transport (isTransport_of_inLambda') for Coxeter-polynomial invariance;
  B*-vs-t.B obstacle (see Log) avoided entirely.

## Plan (blueprint, 2026-12-07)
Files in lean/QuiverMutation/CKFin/ (est. lines):
1. Flip.lean (~400): `flipAcross X B` (negate entries with exactly one index in X); mutate at sink/source =
   flipAcross {k}; X sink-closed in acyclic skew B ⇒ ReflTransGen ReflStep B (flipAcross X B) (induction on |X|,
   take a sink of B inside X); ReflEquiv refl/symm/trans + relabel.
2. BGP.lean (~400): `ugraph B : SimpleGraph (Fin n)`; forest = `(ugraph B).IsAcyclic`; every edge is a bridge;
   cut X = component of v in G − e; |Q'|=|Q| ⇒ Q' = flip of a set of edges; induct on #disagreeing edges.
3. Cycle.lean (~600): `cycQ n s` (n≥3, s : Fin n → Bool), p = #cw; acyclic ⇔ 0<p<n; same p ⇒ ReflTransGen
   (adjacent sign swaps at sinks/sources); reversal relabel swaps p,q; ReflStep preserves p ⇒ ReflEquiv ⇔ {p,q}.
4. Finite.lean (~200): PD on vectors supported in D ⇒ {x supported in D : xᵀAx ≤ N} finite (real compactness,
   rational kernel).
5. Frame.lean (~800): Γ = ε c (admissible_unique vs cartan(t.B)); Kac transfer to Γ-coords; φ(Γ_i)=1 generic;
   InvSet finite (PD / affine via δ); tits + dyer_simple_system ⇒ Γ_i = w e_{πi} ⇒ |t.B| = relabel π |Q0|.
6. Graph.lean (~300): PSD + connected ⇒ forest, or one n-cycle with weights 1 (indicator vector isotropic +
   isotropic_full_support).
7. Main.lean (~500): calderoKeller_psd by strong induction on n; disconnected via Glue (disconnected_split,
   mutateSeq_glue, isAcyclic_glue_left/right); connected: forest ⇒ BGP; cycle ⇒ Ã invariance (OPEN, see Log).

## Log
- (resume after coordinator restart) Findings so far:
  - `cartan B` (Roots.lean:27) = 2 on diag, -|b_ij| off: label-independent, so `IsPSD (cartan Q)` is fine as is.
  - `dyer_simple_system` (Axioms/Dyer.lean): n real roots Γ_i ∈ WPos B w (one w), ℤ-basis, pairwise obtuse,
    reflections generate W  ⇒  Γ_i = w e_{π i}. Gives Gram(Γ) = relabel cartan(Q0) WITHOUT classification.
  - SeedOrder.lean: `seedGram`, `seedOrder` (Gram of c-vectors = companionAt t.B σ, real roots, generation),
    `cvec_generate`. UnitAdmissible: `cGram_admissible`; UnitUnique: `admissible_unique`.
  - Open issue for the Dyer route: need all sign-normalized c-vectors in ONE wΔ⁺ (finite type: maybe ok; affine:
    not generally). Look at R1.lean/Descent.lean to see how `pos` was obtained there.
- Route analysis (2026-12-07):
  * Dyer step works classification-free: Γ := ε·c (ε from admissible_unique, Gram = cartan(t.B)); φ with φ(Γ_i)=1
    is generic by Kac in Γ-coords; InvSet finite: PD case = finitely many norm-2 vectors; affine connected case via
    δ>0 radical, x = δ_{i0}β − β_{i0}δ supported off i0 (PD there by isotropic_full_support) -> need lemma
    (F) "PD on vectors supported in D ⇒ {x : q(x) ≤ N} finite" (real compactness). Then `tits` + `dyer_simple_system`
    ⇒ Γ_i = w e_{πi} ⇒ |t.B| = relabel π |Q0|.
  * Forest case: BGP. PD connected ⇒ forest (cycle indicator vector is isotropic). PSD connected with a cycle ⇒
    whole graph is one n-cycle with weights 1 (indicator isotropic + isotropic_full_support).
  * Cycle case problem: seeds give χ(Q0) = χ(B*) where B* = E·t.B·E = σ-forward orientation of |t.B|
    (σ = seed order). Need t.B ~ B*. With classes A=(c>0,ε+), B=(c>0,ε−), C=(c<0,ε−), Dd=(c<0,ε+):
    ST gives no A–B, no C–Dd edges, all P→N in B*. If also NO B–C EDGES (hyp. (H)), then
    t.B = flipAcross C (flipAcross B B*) with B source-closed, C sink-closed ⇒ ~. Counterexample shows (H) is
    not implied by local ST facts; ε intrinsic in affine case: ε_k = sign of coeff of c_k in δ = Σ a_k c_k.
  * Disconnected: strong induction on n with Glue.lean (`disconnected_split`, `mutateSeq_glue`,
    `isAcyclic_glue_left`); global χ fails for disconnected (pairings 5,7,9 example).
- Numerics (/tmp/ckf_scratch, python): (H) FALSE in general. But X={ε=−} is always one-directional in B*
  (also in wild examples), and with δ-normalized ε: classes B and Dd never coexist ("(K')"), even for ALL seeds:
  (∀green a_k≥0) ∨ (∀red a_k≤0), a = C⁻¹δ ("(K'')"). With (K) [no B–Dd edge] a lexicographic descent
  (ℓ(w), |X|) by sink/source reflections reaches w=1 (base case easy) -> would prove CK-PSD directly.
  Open: a PROOF of (K)/(one-dir). Linear algebra (A_P a_P = −K_PN a_N, Stieltjes) is consistent with failure.
- KEY OBSTACLE (2026-12-07): every linear transport from a seed (c-vector Gram, Euler Gram K=CᵀU₀C=companionAt t.B σ,
  pair (B,S) congruence, braid orbit of companions, Coxeter conjugacy) sees B* = E·t.B·E (σ-forward orientation),
  not t.B. Pair invariants of (t.B, any admissible S) give only parity of p. So Ã {p,q} invariance needs the
  sign structure: (one-dir) "X={ε=−} one-directional in t.B" (numerically always true, incl. wild), which is a
  reflection-invariant property ⇒ no cheap induction; equivalent to a W-theoretic fact about w with
  w⁻¹Φ₀w = c_{B*} and its descent set (counterexample configs satisfy all local ST constraints).
  Reformulation: classes = signs of c_k w.r.t. Δ⁺ and wΔ⁺; (K') ⟺ not(∃ positive c in I and ∃ negative c with
  −c in I), I = Δ⁺∩wΔ⁻ (finite inversion set).
- COORDINATOR (2026-12-07): use `isTransport_of_inLambda'` (ProperOrders.lean:146) with o = topological order of
  the acyclic Q' (topological orders lie in Λ: wind = 0, no oriented cycles) ⇒ L' with L'ᵀ U₀ L' = companion of
  Q' (upper relabelled), real-root columns generating W ⇒ coxeter conjugacy ⇒ coxPoly(Q0)=coxPoly(Q') (no B*!).
  Also gives the same-graph statement directly via Dyer on the columns of L'. Must deliver full theorem.
  Don't import CKWild/. Ã: need χ(cycle) = (x^p−1)(x^q−1) (or enough to distinguish {p,q}).
- 2026-12-07 FINAL: all modules build; axioms standard. Final report sent.
