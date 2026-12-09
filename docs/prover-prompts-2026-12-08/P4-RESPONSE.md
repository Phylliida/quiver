# P4 response (astraprover, 2026-12-08) — species descent, SOLVED (coordinator-checked)

**Rule.** Choose k ∈ H(V) minimizing ht(x_k)²/d(x_k) (x_k the unsigned dimension vector, ht = coordinate sum, d = root
length); compare by cross-multiplication. Then size(μ_k V) < size(V), size = Σ‖c_a‖₁.

**Proof (as posted).**
1. Hom-pair (X, N): x, n, a = d(x), b = d(n), h = hom(X,N), p = h/a, q = h/b ∈ ℤ_{>0}, pa = qb (Lemma 0 + End division
   rings). Universal maps X^p → N, X → N^q are mono or epi (`univMapInS_mono_or_epi`, `univMapOutS_mono_or_epi`,
   Ext1S.lean).
2. *No same-sign pass at the minimum.* Positive minimum X with same-sign pass Y (Ext¹(X,Y) ≠ 0), Hom-partner N: X → N^q
   not mono (right exactness: Ext¹(X,Y) ≤ Ext¹(N^q,Y) = 0), so epi, x ≥ q n strictly somewhere (independence);
   ht(x)²/a > q² ht(n)²/a ≥ ht(n)²/b (q²b = pqa) — contradiction. Dually for a negative minimum with X^p → N.
3. *Root estimate.* Independent positive real roots x, n with (x,n) = h > 0 and b·ht(x)² ≤ a·ht(n)² satisfy
   |p·ht(x) − ht(n)| < ht(n). Otherwise p·ht(x) ≥ 2·ht(n), hence pq ≥ 4 and q·ht(n) ≥ 2·ht(x); the chain
   y_{m+1} + y_{m−1} = (p or q)·y_m (y₀ = x, y₁ = n) consists of real roots of lengths a, b with consecutive pairing h and
   independent consecutive pairs; even terms satisfy y_{m+2} + y_{m−2} = (pq−2)y_m with outward nondecreasing positive
   heights, odd heights positive, so (sign-coherence of real roots) all y_m > 0. No term is simple (neighbours would be
   supported at i). A height-minimal such chain is lowered by a simple reflection s_i with (e_i, y₀) > 0 (exists since
   (y₀,y₀) > 0), keeping positivity (s_i permutes positive real roots ≠ e_i) — contradiction.
4. At the minimum every opposite-sign passer is a Hom-partner; its new class is ±(p x − n) (or dually), sign-coherent,
   ℓ¹ norm |p·ht(x) − ht(n)| < ht(n). Pass set nonempty (k ∈ H), H ≠ ∅ unless signed-simple (Lemma 6). Size drops.

**Coordinator check** (`checks/p4_rule_check.py`, `.out`): on every seed (c-vector family) of every upper-labelled
skew-symmetrizable B⁰ explored — rank 2 (d ∈ {1..4}, |b| ≤ 4, depth 8), rank 3 (d ∈ {1,2,3}, |b| ≤ 3, depth 5), rank 4
(d ∈ {1,2}, |b| ≤ 2, depth 4) — **575,881 seeds with H ≠ ∅, 0 failures**: every minimizer of ht²/d decreases size.
Proof read: steps 1–4 correct (step 3: chain identities y_{m+1} = −s_{y_m}(y_{m−1}) with norm 2a/2b; reflection argument
uses that consecutive independence and pairings are W-invariant).

**Packaging for Lean (astraprover follow-up).** Use the integral isometry T = s_n s_x (T⁻¹ = s_x s_n), u_j = Tʲx,
v_j = Tʲn. With p = ⟨x^∨,n⟩, q = ⟨n^∨,x⟩: Tx = qn − x, T⁻¹x = (pq−1)x − qn, T⁻¹n = px − n, hence
u_{j+1} + u_j = q v_j, v_{j−1} + v_j = p u_j, u_{j+1} + u_{j−1} = (pq−2) u_j. Roots, lengths and independence of (u_j, v_j)
follow from T being an isometry with inverse. No simple term: if u_j = e_i then u_j + u_{j+1} = q v_j and
v_{j−1} + v_j = p u_j with positivity force v_j into support {i}; if v_j = e_i, the first identity forces u_j there;
independence excludes both. Coordinator: identities checked by hand (s_x x = −x, s_n x = x − qn, s_x n = n − px).
