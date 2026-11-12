# Referee audit: Theorem M (writeup/acyclicity.tex, draft of 11 Nov 2026)

Scope: Section 2.3 ((H1)–(H5), Lemma `lem:perron`), Section 5.3 (Lemmas `lem:levels`, `lem:homclosure`,
`lem:kronecker`, Theorem `thm:M`), Section 5.4 (Lemma `lem:section`, Proposition `prop:slice`,
Corollary `cor:slicechamber`), and how these are used in Section 6 (Lemma `lem:gstar`, completeness part of
`thm:decidable`), plus the matching sentences in Section 5.7 (`thm:walk`). Everything was checked by hand.
I wrote independent code for the numerical checks; it does not reuse `src/`.

## 1. Summary verdict

**The proof of Theorem M is correct as written. It has a few minor, fixable gaps, and none of them affects the logic.**
I found no error in Lemmas `lem:levels`, `lem:homclosure` and `lem:kronecker`, or in Steps 1–3 of
`thm:M`. I checked every case split by hand, including the degenerate cases (equal ratios
u(E) = u(F) and u(B') = u(A), and equalities in the see-saw step) and the directions of Serre duality.
Corollary `cor:slicechamber` follows correctly from Theorem M, Lemma `lem:section` and Proposition `prop:slice`.

The gaps:

* **(G1)** The citation for the strict sign p(R) < 0 < q(R) on regular modules (Lemma `lem:perron`(e)) is imprecise.
  The statement is true for *all* regular R. It follows from the main theorem of [dlPT90] as stated in its
  review, plus a duality step that the write-up does not mention. The write-up only ever needs it for *exceptional* regular objects.
* **(G2)** Two background claims are used without justification: "morphisms between objects of T live in degrees 0, 1 only"
  (Step 1), and "every section is reachable from {P_i} by sink/source moves" (proof of `prop:slice`). Both are true; the arguments are given below.
* **(G3)** Using the theorem in Sections 5.7 and 6: the axis can meet several walls at the *same* parameter u. For every
  tree quiver it meets only 2 distinct wall positions per period. The walk then passes through chambers that are
  **not** axis chambers. So "every chamber met by the walk is an axis slice chamber" (proof of `thm:decidable`) and
  "Every axis chamber is a slice chamber …, so σ is never rejected" (proof of `thm:walk`) do not literally cover all
  chambers the walk visits. The conclusion still holds: these intermediate chambers are slice chambers too, by a
  short extension of `cor:slicechamber` given below. "Exactly n walls per period" must be read with multiplicity.
* **(G4)** Minor citation and expository points in (H3) and (H5). See Section 3.

On 632 wild acyclic quivers the numerical checks found no counterexample to Theorem M, to the sign facts, or to
Corollary `cor:slicechamber`. For each tested quiver the check of Theorem M is complete, i.e. it covers all pairs in T (Section 4).

## 2. Step-by-step table

| # | Statement | Verdict | Explanation |
|---|---|---|---|
| H1 | Indecomposables of D are M[i]; Hom = Ext^{j−i} | OK | Standard (Happel). |
| H2 | T = {τ^m P_i}; τ^m P_i = (τ^{m−1} I_i)[−1] for m ≥ 1; D = ⊔ T[i] ⊔ R[i] (non-Dynkin) | OK | τP_i = ν P_i [−1] = I_i[−1]; for non-Dynkin Q no τ^{m−1}I_i is projective. Checked on classes: Φ[P_i] = −[I_i] (asserted in code for every quiver). |
| H3 | AR quiver ZQ_0^op; directedness; T exceptional; distinct classes; path τX ⇝ X | OK (minor citation gap) | With P_i = paths starting at i, arrows i→j give irreducible maps P_j → P_i, so the shape is ZQ_0^op. All 9268 mesh relations tested on classes hold. Directedness for pairs involving I[−1] follows by applying τ^{−r} to move both objects into the preprojective component. Distinct classes: preprojective and preinjective modules are determined by their dimension vectors, and [I[−1]] < 0 < [P]. The path τX → Y → X goes through any neighbour, so it needs n ≥ 2 and Q connected (automatic when Q is wild). |
| H4 | Positive real roots = classes of exceptional modules; Δ = ±[T] ∪ ±[R^exc] | OK | Kac, Schofield, Crawley-Boevey. |
| H5 | ρ simple, strictly dominant; y^± > 0; ρ^{2k} ∉ Q | OK (citation gap, G4) | [AC76] covers only bipartite orientations, and for non-tree graphs not all orientations give conjugate Coxeter elements. Positive y^± are in [dlPT90]. Strict dominance \|λ\| < ρ is needed in (d) but has no precise source. All 632 tested quivers satisfy it (min relative gap (ρ − \|λ_2\|)/ρ = 0.15). |
| perron (a),(b) | ℓ^+∘Φ = ρℓ^+; p(P_i) = ρ^{−1}y^-_i, q(P_i) = ρ y^+_i | OK | Recomputed. Uses χ(P_i, x) = x_i, χ(x, y) = −χ(y, Φx) and [τX] = Φ[X], which is consistent with the stated Serre duality. |
| perron (c) | χ(y^-, y^+) > 0 | OK | The argument (limit of ρ^{−k}Φ^k[P_i] ∈ −N^n, with ℓ^+(P_i) < 0 and y^+ > 0) is valid. It uses (d), which is proved first. Checked numerically for every quiver. |
| perron (d) | asymptotics | OK | Needs strict dominance (H5), not just simplicity. |
| perron (e) | p(R) < 0 < q(R) for R regular | Minor gap (G1) | The weak inequalities are derived correctly. Strictness: see G1. True for all regular R; only exceptional R is used. |
| levels | Hom(τ^{−s}P_i, τ^{−t}P_j) ≠ 0 ⇒ t ≥ s; u(Y)/u(X) ≤ K | OK | Valid for all s, t ∈ Z. |
| homclosure | Hom(X, Z) ≠ 0, X ∈ T ⇒ Z ∈ T ∪ R ∪ T[1] | OK | Every case is correct. For M projective the i = 1 case is vacuous, because Ext^1(P_i, −) = 0. |
| quadrants | π(T) ⊂ Q_I, π(R) ⊂ Q_II, π(T[1]) ⊂ Q_III | OK given (e) | Openness of Q_II needs the strict signs, but only for exceptional R: every object placed in a quadrant later is exceptional. |
| kronecker: equivalence | thick(E, F) ≃ D^b(mod K_m) | OK (citation is adequate) | E ⊕ F is tilting in thick(E, F) because Hom^•(E, F) = Hom(E, F) and Hom^•(F, E) = 0; D^b(mod H) is algebraic (Keller), or use [Bo89]. |
| kronecker: Hom(E, E_j) ≠ 0 | | OK | E must go to the **simple projective** P' = (0,1), the sink of K_m; F goes to P = (1, m). Then Hom(P', X_j) = (X_j)_{sink} = p_{j+1} ≥ 1 for all j ≥ 0. Correct as stated. |
| kronecker: π(E_j) = p_j(v_1 − t_j v_0) | | OK | [E_j] = p_j[F] − p_{j−1}[E]; checked for j = 0, 1, 2 and by linearity. Also t_j ∈ [0, 1) and p_j > 0 for j ≥ 1 when m ≥ 2. |
| kronecker: quadrants | line never meets Q_II; closed Q_IV excluded | OK | Boundary case u(E) = u(F): then v_1 ∥ v_0, so π(E_j) = 0 at t_j = β_1/β_0, which is impossible because every object of T ∪ R ∪ T[1] has π in an open quadrant. Covered. |
| kronecker: two infinite cases | | OK | Monotonicity: the derivative has the sign of α_1β_0 − α_0β_1 ≥ 0 on both branches. Limit of u(D_j) is u(E). Serre duality: Hom(E, D_j[1]) ≅ D Hom(D_j, τE), correct direction. `lem:levels` applied with τE as the target gives levels of D_j bounded above, hence tending to −∞, hence u(D_j) → ∞. Correct. |
| M Step 1 | k finite; (A, B') exceptional pair with Hom^• in degree 0; m = 1 | OK (minor gap G2a) | k ≤ t − s by `lem:levels`. A ≇ B' is argued correctly. Hom(A, B'[1]) = 0: the cycle A ⇝ B' ⇝ τA ⇝ A has positive length (A ≇ B'), so the argument is valid. "Degrees 0, 1 only" is unjustified; see G2a. |
| M Step 2 | cone Z exceptional, nonzero, B' → Z ≠ 0; regular case; rotation; see-saw | OK | Z = (L_A B')[1]; in thick(A, B') ≃ D^b(kA_2) it is the simple injective, so it is indecomposable. B' → Z = 0 would make f a split epimorphism. In the regular case Q_II is open, so u(B') < u(A). The rotation D → A → B' → D[1] is correct. See-saw, including equalities: if u(Z_1) ≠ u(Z_3), then u(Z_2) lies strictly between them, and the case u(A) > u(Z) (resp. u(D) > u(A)) contradicts u(B') ≥ u(A). Otherwise all three are equal. In every case u(Z_1) ≤ u(Z_2) ≤ u(Z_3) and u(Z_3)/u(Z_1) ≥ u(B')/u(A). |
| M Step 3 | connecting map ≠ 0; Serre; new violation; contradiction | OK | h = 0 would split Z_2 ≅ Z_1 ⊕ Z_3. Hom(Z_3, Z_1[1]) ≅ D Hom(Z_1, τZ_3), correct direction. The new ratio is ρ² u(Z_3)/u(Z_1) ≥ ρ² v ≥ ρ² > 1, so the two objects are non-isomorphic. After N steps v ≥ ρ^{2N} > K. |
| M corollary | ρ^{−2}u(X) < u(Y) < u(X) on arrows | OK | Mesh X → Y → τ^{−1}X. For trees the ratio across each arrow is exactly ρ (bridge edges); observed numerically. |
| section | successor-closed + nonempty proper tails ⇒ section, S' = T_{≥Σ} | OK | With the write-up's definition of section (adjacent orbits joined by an arrow). Checked: for edge i < j, x_j ∈ {y, τ^{−1}y}. |
| slice | T_Σ tilting; heart = T_{≥Σ} ∪ R ∪ T_{<Σ}[1]; Gram; Γ_Σ = wE; Δ^+_Σ | OK (minor gap G2b) | Reachability by sink/source moves is asserted, not proved (G2b). The comment shows R ⊂ heart. The converse (R[i] ∉ heart for i ≠ 0) is one line: Hom(T_Σ, R) ≠ 0 forces Hom(T_Σ, R[i][−i]) ≠ 0. |
| slicechamber | S'_u = T_{≥Σ_u}; P_{φ_u} = Δ^+_{Σ_u}; Π_{φ_u} = Γ_{Σ_u} | OK | Correct, and checked exactly on 3792 (Q, u) samples (Section 4). |
| use in 5.7/6 | "axis meets exactly n walls per period"; "every chamber met by the walk is an axis slice chamber" | Minor gap (G3) | True only with multiplicity. Intermediate chambers at simultaneous walls are not axis chambers; they are slice chambers by the extension in G3. |
| use: gstar | chamber constant on δ-good intervals, = Γ_Σ | OK | Uses exactly `cor:slicechamber` for generic u. "The n numbers" means with multiplicity. |
| use: decidable, completeness | Q_1 = Q_{Σ_{u_1}}; descent; walk; λ_±(e_k) ≠ 0 | OK modulo G3 | λ_±(e_k) ≠ 0 needs p, q ≠ 0 on real roots, i.e. only exceptional regular (G1). "Defined intrinsically" should say: p_{Q_1}, q_{Q_1} are *positive* multiples of p∘F_*, q∘F_*, because both are positive on the projectives of kQ_1, which F sends into T. |

## 3. The gaps in detail, with fixes

### G1. Strict signs on regular modules (Lemma `lem:perron`(e))

*What the write-up says:* "Strictness is [dlPT90]", with no theorem number, and stated for every R ∈ R.

*What the source says:* the review of [dlPT90] (zbMATH/MaRDI item Q1262929) states the main result as
lim_{m→∞} (dim τ^m X)/ρ^m = λ^+_X y^+ with λ^+_X > 0, for every indecomposable preinjective or regular X.
I could not access the full text; this is the reviewer's summary.

* With Lemma `lem:perron`(d), this is exactly ℓ^+(R)/ℓ^+(y^+) = λ^+_R > 0, i.e. **p(R) < 0**.
* **q(R) > 0** needs the dual statement, which the write-up does not mention. Apply [dlPT90] to H^op = kQ_0^op via the duality
  D = Hom_k(−, k). We have D τ^{−1} ≅ τ_{op} D and dim DX = dim X. In the simple basis the Euler matrix of kQ^op is U_0^T,
  so Φ_{op} = −U_0^{−T}U_0 = Φ^{−1}, and the ρ-eigenvector of Φ_{op} is y^-. Hence ρ^{−m} dim τ^{−m}R → λ y^- with
  λ > 0. By (d) this means ℓ^-(R)/ℓ^-(y^-) > 0, and since ℓ^-(y^-) < 0 by (c), ℓ^-(R) < 0, i.e. q(R) > 0.
* Only exceptional regular objects are ever used. The uses are: the Kronecker lemma (E_j exceptional), Step 2 (Z exceptional),
  `lem:axis`(a),(b) (real roots), and in Section 6 λ_±(e_k) ≠ 0 (c-vectors are real roots).

*Suggested fix:* give the theorem number and the duality step. Optionally weaken (e) to R ∈ R^exc, which is all that is needed.
Numerically, p < 0 < q held on 2,365,663 positive real roots classified as regular, and on 1,754,822 imaginary roots
(dimension vectors of non-exceptional regular modules), across 632 quivers (Section 4).

### G2a. "Morphisms between objects of T live in degrees 0, 1 only" (Step 1)

True, but it needs two vanishing facts. The only possibly nonzero degrees outside {0, 1} are:
Hom(M, N[−1][2]) = Ext^1(M, N) = D Hom(N, τM) for M preprojective and N preinjective, which is 0 because
Hom(preinjective, preprojective) = 0 (and Ext^1(P_i, −) = 0 when M is projective); and
Hom(N[−1], M[−1]) = Hom(N, M) = 0 for the same reason. *Fix:* add this sentence. The same remark gives Hom(A, B'[i]) = 0 for i ∉ {0, 1}.

### G2b. Sections are reachable from {P_i} by sink/source moves (proof of `prop:slice`)

The "Comments" proof asserts this. With the write-up's weak definition of a section, it holds by the following argument.

Write x_i = τ^{−m_i}P_i. The section condition is m_j − m_i ∈ {0, 1} for every arrow i → j of Q_0 (i < j); here
m_j = m_i gives x_j → x_i, and m_j = m_i + 1 gives x_i → x_j. A direct check shows that replacing x_i by τx_i keeps the condition iff x_i is a sink
of Σ, and replacing x_i by τ^{−1}x_i keeps it iff x_i is a source.

Suppose D = max m_i > 0 and let J = {i : m_i = D}. Every edge between i ∈ J and j ∉ J must have j < i (since m_j = D − 1),
so it is an arrow x_j → x_i *into* J. Take a sink of the (acyclic) full subquiver of Σ on J. It is a sink of Σ, so move it to τx_i.
This decreases Σ max(m_i, 0). The case of negative m_i is symmetric, using sources.

So every section is obtained from {P_i} by APR moves, and T_Σ is tilting with hereditary endomorphism ring.
*Fix:* include this paragraph, and the one-line argument that R[i] ∉ A_Σ for i ≠ 0.

### G3. Simultaneous walls on the axis (Sections 5.7 and 6)

*Fact:* walls at the same u are common. For every **tree** (every edge is a bridge, so u(P_j)/u(P_i) = ρ^{±1} along each edge),
the n walls of a period sit at only **2** distinct positions, each meeting ⌈n/2⌉ or ⌊n/2⌋ walls. Numerically: T_{2,3,7} has 2 positions
with 5 + 5 walls, T_{2,4,5} has 4 + 5, A_4 with weights (1,3,1) has 2 + 2; for symmetric stars all leaves coincide.

Theorem M implies that coincident walls are pairwise **orthogonal**. If u(X) = u(Y), X ≇ Y, then Hom(X, Y) = Hom(Y, X) = 0, and
Ext^1(X, Y) ≅ D Hom(Y, τX) = 0 because u(τX) = ρ²u(Y) > u(Y). This was checked numerically: χ = 0 in both directions for every coincident pair tested.
So the axis crosses a face of type A_1^k, and crossing its walls one at a time, as `alg:walk` and `alg:bounded` do, is valid.

*The gap:* crossing k simultaneous walls one at a time, the walk visits k − 1 intermediate chambers. These are **not** met by the axis, so neither
`cor:slicechamber` nor the phrase "every chamber met by the walk is an axis slice chamber" (proof of `thm:decidable`), nor
"every axis chamber is a slice chamber …, so σ is never rejected" (proof of `thm:walk`), covers them.

*Fix (short):* let u_- lie just below a multi-wall u*, and let X_1, …, X_k be the objects of T with u = u*. For any subset J,
S' = S'_{u_-} ∪ {X_j : j ∈ J} is successor-closed: successors of X_j have u < u*, hence u < u_- because there are no walls in (u_-, u*).
Each orbit meets S' in a nonempty proper tail. So by `lem:section` and `prop:slice`, S' = T_{≥Σ'} for a section Σ', and the chamber
s_{X_J}(C_{u_-}) has positive system Δ^+_{Σ'}. Hence it is a slice chamber, with triangular Gram matrix and Q_{Σ'} connected and
reflection-equivalent to Q_0. Numerically, every intermediate chamber was triangular when crossing multi-walls one wall at a time in
T_{2,3,7} (3 orientations), T_{3,3,4} and the 5-star, and the walk ended in the chamber just above u*.

Also replace "exactly n walls in a period" by "n walls counted with multiplicity". This count is what bounds the walk by n + 1 iterations, so the bound is unaffected.

### G4. Minor citation and expository points

* (H5): give theorem numbers. [AC76] covers only bipartite orientations. Strict dominance of ρ is used in `lem:perron`(d) and needs a source for arbitrary orientations of non-tree graphs.
* (H3): directedness and standardness of T in D, and "preprojective and preinjective indecomposables are determined by their dimension vectors", deserve explicit references (Happel I.5 / Ringel 1099).
* Proof of `thm:decidable`: "the axis, T and the chambers are defined intrinsically" should state that the scalars are positive (see the table).
* `lem:kronecker`: it would help to say explicitly that E goes to the simple projective (the sink of K_m). The proof relies on this.

## 4. Numerical checks performed

Code, independent of `src/`: `/tmp/claude-1000/-home-bepis-math/be4e61e2-b460-4a00-9ef1-0a6948c41e5d/scratchpad/audit/`
(`audit_M.py`, `special.py`, `kron_detail.py`, `walls.py`, `intermediate.py`, summaries in `summary_*.txt`).

All classes, Hom dimensions, Gram matrices and chambers are exact Python integers. Eigen-data use `mpmath.eig` at 60 digits,
with residuals asserted < 1e−40. Only the signs of p, q, φ_u and the u-ratios use floating point; all margins observed are ≥ 1e−10 in relative terms.

**Quivers.**
* *Random:* 640 connected acyclic quivers, n = 2..7, weights up to 10, edge densities 0.4/0.7/1.0, 16 seeds; 569 wild (71 non-wild skipped).
* *Special:* 63 wild quivers. Kronecker K_3..K_12. Trees T_{2,3,7} (Lehmer ρ = 1.17628, n = 10), T_{2,3,8}, T_{2,4,5}, T_{3,3,4}, T_{2,3,10} (n = 13), 6 random orientations each.
  Stars with 5 and 6 leaves (in, out, mixed). Complete acyclic K_4, K_5, K_6. Triangles with weights (2,2,2) and (1,1,2). A 4-cycle and a 5-cycle with double arrows.
  10 quivers with weights up to 25. The example B_0 of the write-up.

| Check | What exactly | Result |
|---|---|---|
| (H5) | ρ simple and strictly dominant, y^± > 0, χ(y^-, y^+) > 0, u(P_i) = ρ^{−2}y^-_i/y^+_i | all 632 OK; min relative gap 0.15; min normalized y-coordinate 6.9e−6 |
| (H2)/(H3) on classes | Φ[P_i] = −[I_i]; mesh relations of ZQ_0^op on classes for τ^{−m}P_j, m ∈ [−3, 3] | all OK (9268 meshes) |
| **Theorem M, complete** | A violation with Y = τ^{−m}P_j, X = P_i needs ρ^{2m} ≤ u(P_j)/u(P_i) ≤ K, so all (i, j, m) with m ≤ ⌊log K/(2 log ρ)⌋ + 2 were tested, with exact Hom(P_i, τ^{−m}P_j) = (Φ^{−m}[P_j])_i. By τ-equivariance (Hom(τ^{−s}P_i, τ^{−t}P_j) = Hom(P_i, τ^{s−t}P_j), which is 0 for t < s, and u-ratios are shift invariant), this covers **all** pairs X, Y ∈ T, including shifted preinjectives. | 44,280 nonzero-Hom pairs, **0 violations**; min u(X)/u(Y) = 1.17628 = ρ (T_{2,3,7}, an arrow across a bridge) |
| Kronecker conclusion | all exceptional pairs (P_i, τ^{−t}P_j) in T (t ≤ 4) with Hom^•(B, A) = 0 and Hom^•(A, B) = Hom of dim m ≥ 2 | 10,077 pairs (m up to 304,362), 0 failures |
| Kronecker internals | for 3,536 such pairs (256 random quivers), the first 8 classes [E_j] = p_j[F] − p_{j−1}[E]: real root? classified as T / R / T[1] by exact comparison with ±Φ^k[P_i]; quadrant of π matches the class; Hom(E, E_j) ≠ 0 for E_j ∈ T; Serre Hom(D_j, τE) ≠ 0 for E_j = D_j[1] | 28,288 E_j: 4,136 in T, 24,152 regular, 0 in T[1]; 0 failures |
| Signs on real roots | all positive real roots of height ≤ H (H = 40–60, reduced to keep ≤ 30k roots), classified exactly as preprojective / preinjective / regular; regular ones cross-checked by Φ^{±k}β ≥ 0 for k ≤ 6 | 2,377,466 roots; (+,+) for all 5,918 preprojective, (−,−) for all 5,885 preinjective, p < 0 < q for all 2,365,663 regular; min −p/\|β\| = 1.9e−10, min q/\|β\| = 1.2e−6 |
| Signs on imaginary roots | fundamental-set vectors (entries ≤ 2, or ≤ 1 for n ≥ 7) and their upward W-images, height ≤ 24 (n ≤ 6) or ≤ 16 | 1,754,822 roots, all p < 0 < q |
| **Cor. slicechamber** | 6 generic u per quiver (log-distance ≥ 10^{−3} periods from walls). Σ_u from m_i = min{m : u(τ^{−m}P_i) < u}; section property; Γ_Σ = χ-dual basis of the section classes (integral); Gram triangular with nonpositive off-diagonal entries; Π_{φ_u} by the chamber walk from {e_i}; set equality Π_{φ_u} = Γ_Σ; and sgn φ_u(β) > 0 ⇔ χ(x_i, β) ≥ 0 ∀i for all ± real roots of height ≤ 40 (i.e. P_{φ_u} = Δ^+_Σ there) | 3,792 (Q, u) samples: section 3792/3792, triangular 3792/3792, Π_{φ_u} = Γ_Σ 3792/3792, 0 positive-system mismatches; walk ≤ 19 steps |
| Coincident walls | wall positions mod one period; χ between coincident objects; intermediate chambers when crossing one wall at a time | trees: 2 positions per period; χ = 0; all intermediate chambers triangular |

**What the numerics do and do not show.** For each tested quiver, Theorem M is verified completely, up to 60-digit floating-point
comparisons with large margins. The sign facts are verified on all roots up to the stated heights, and the slice-chamber identification
on the sampled u. This is evidence for the *statements* on these 632 quivers. It does not check the proof, and it says nothing about untested
quivers. Earlier repository check: `src/e19_M.py` tests m ≤ 6. By the bound above, that is complete whenever ⌊log K/(2 log ρ)⌋ ≤ 6; in my runs this floor was at most 3
(mmax ≤ 5 including the +2 margin).

## 5. How Theorem M is used later (Section 6, and 5.7)

* **Lemma `lem:gstar`** uses exactly `cor:slicechamber` for δ-good, hence generic, u. What is used matches what is proved.
  "The walls in that period are the n numbers ρ^{−2m}u(P_i)" must be read with multiplicity; this is harmless.
* **Completeness of `thm:decidable`.**
  * Q_1 = Q_{Σ_{u_1}} and "the chamber of the simple roots of Q_1 is the axis chamber containing φ_{u_1}": correct, given
    the positivity of the transport scalars (Section 2 table).
  * The descent step uses `prop:descent`, i.e. `cor:slicechamber` at generic u. This matches.
  * λ_±(e_k) ≠ 0 needs only p, q ≠ 0 on real roots, i.e. G1 restricted to exceptional modules.
  * **Mismatch (G3):** the walk loop crosses walls one at a time and so visits non-axis chambers whenever walls coincide, which happens for every tree.
    The proof claims they are axis chambers. They are slice chambers by the extension in G3, so the rejection test
    ("Gram not triangular or Q_Γ not connected wild ⇒ break") never fires wrongly, and the n + 1 iteration bound stays correct (n crossings counted with multiplicity).
    The same sentence needs fixing in the proof of `thm:walk`.
* I found no other place where something stronger than `thm:M` / `cor:slicechamber` is used.
