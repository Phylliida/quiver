# The leaf reduction: replacement for Section 7 of draft 4

Agent LEAF, 2026-12-18. Notes only. Paper = `quiver-writeups/.../manuscript/final/*.tex` (draft 4).
Numbers "Prop 2.6", "Thm 8.2" etc. are the compiled numbers of draft 4 (from `main.aux`):
Prop 2.6 = certificate, Prop 4.2 = seed orders compatible, Lemma 4.3 = exponents `k_ij`, Thm 4.8 = select,
Alg 8.1 = main algorithm, Thm 8.2 = correctness, Thm 8.3 = running time, Remark 8.4 = cost remark.

## 0. Verdict

The proposed proof is correct after two repairs, and every step has an exact citation.
- Step 2 (a transjective summand exists) is, in the affine case, literally Happel–Ringel 1981, Lemma 3.1.
  Their proof is the argument proposed in the task (summand classes span `G_0 ⊗ Q`; regular classes lie in the
  defect-zero hyperplane). We do not need to re-prove "classes form a basis" or "defect ≠ 0 ⇒ not regular".
- Step 3 needs no slices. In the cluster category `τ_C X ≅ X[1]`, so every transjective indecomposable is
  `τ_C^m P_i`. It is a summand of `τ_C^m(kQ)`, a cluster-tilting object whose quiver is again `Q`.
- Step 4 for acyclic type is Caldero–Keller 2006, **Corollary 3** (the published and arXiv numbers agree). The
  general version is Cao–Li, Theorem 6.2. Fu–Geng and Hubery are not needed.
- Missing hypothesis (repair 1). The lemma needs "the acyclic quiver `Q` is Dynkin or Euclidean". In the paper
  this follows from `S` psd through the congruence `S ≅ L^T G_E L` (Prop 2.6 + Prop 4.2 + Lemma 4.3, stated in
  `order.tex` after Lemma 4.3) and Crawley-Boevey §4.
- Cost (repair 2). Trying every `v` multiplies the psd branch by `n`. Thm 8.3 becomes `O(n^27 λ^4)`. No
  citable rule picks a good `v` in advance (§5). If `S` is positive definite, every `v` works and one run
  suffices.

## 1. Statement of the new Section 7

**Notation.** For a quiver `B` on vertices `1..n` and a vertex `v`, let `B̂_v` be `B` with one new vertex `w`
and three arrows `w → v` (so `b̂_{wv} = 3`, `b̂_{vw} = −3`, and `b̂_{wk} = 0` for `k ≠ v`).

**Lemma 7.1 (leaf).** (a) If `B̂_v` is mutation-acyclic, then so is `B`.
(b) If a sequence of mutations at vertices other than `v` turns `B` into an acyclic quiver, then `B̂_v` is
mutation-acyclic.
(c) `S(B̂_v)` is indefinite, and `B̂_v` is connected if `B` is.

**Lemma 7.2 (avoidable vertex).** Let `B` be connected and mutation-acyclic, with `S` positive semidefinite.
Then some vertex `v` has the property of 7.1(b). If `S` is positive definite, every vertex has it.

**Corollary 7.3.** Let `B` be connected with `S` positive semidefinite. Then `B` is mutation-acyclic iff
`B̂_v` is mutation-acyclic for some `v`. If `S` is positive definite, `v = 1` suffices.

## 2. Proofs

**Proof of 7.1.** (a) `B` is the full subquiver of `B̂_v` on the old vertices. Apply [BMR08, Cor. 5.3].
(b) Mutation at `k ∉ {v, w}` leaves row `w` unchanged, because `b_{wk} = 0` and (1.1) gives
`b'_{wj} = b_{wj} + [b_{wk}]_+[b_{kj}]_+ − [−b_{wk}]_+[−b_{kj}]_+ = b_{wj}`. Entries between old vertices
change exactly as in `μ_k(B)`. So the sequence turns `B̂_v` into (acyclic quiver) + (leaf `w → v`), which is
acyclic.
(c) The principal 2×2 minor of `S(B̂_v)` on `{v, w}` is `4 − 9 < 0`. Connectedness is clear.

**Proof of 7.2.** Fix `k = ℂ`.

1. *Type.* `B` is mutation-acyclic, so by Prop 2.6 some seed order has a frame `(E, L)` with `E` acyclic and
   mutation equivalent to `B`. By Prop 4.2 this order is compatible, so by (4.2) at `t = 1`, `S` is congruent to
   `L^T G_E L` (text after Lemma 4.3). Hence `G_E` is positive semidefinite. `E` is connected because mutation
   preserves connectedness (§8.1). `G_E` is the symmetric Cartan matrix of the underlying graph of `E`. By
   [CB, §4, Classification (1)–(3)] that graph is Dynkin (`G_E` definite) or Euclidean (`G_E` singular).
   Put `Q := E` and `H := kQ`.
2. *Seeds = cluster-tilting objects.* Write `B = μ_{k_r}⋯μ_{k_1}(B_Q)` (mutations are involutions). Let
   `C = C_H = D^b(H)/τ^{-1}[1]` be the cluster category [BMRRT06, §1]. Put
   `T := δ_{k_r}⋯δ_{k_1}(H[1])` with summands `T_1..T_n`. Then:
   - [BMR08, Thm. 5.1], by induction, gives that the quiver of `End_C(T)` is `B`, with vertex `j` ↔ `T_j`.
   - [CK06, Thm. 4(ii)] and its proof give that the seed `Σ_B := μ_{k_r}⋯μ_{k_1}(x, B_Q)` of `A(Q)` is
     `({X_{T_1},…,X_{T_n}}, B)`. More generally, every cluster-tilting object `T'` gives the seed
     `({X_{T'_j}}, B_{Q_{T'}})`.
   - [BMRT07, Thm. A.1] gives the same bijection, seeds ↔ tilting seeds, as a statement. [BMR08, Thm. 6.1(a)]
     gives the commuting square for mutation.
   - Conventions (`End` vs `End^op`, `B` vs `−B`) do not matter: `μ_k(−B) = −μ_k(B)`, and acyclicity is
     invariant under `B ↦ −B`.
3. *A transjective summand.* Claim: some summand `T_v` satisfies `T_v ≅ τ_C^m P_i` for some vertex `i` and
   some `m ∈ ℤ`. If `Q` is Dynkin, every summand does.

   Two facts in `C`:
   - `τ_C` is induced by `τ_D` [BMRRT06, Prop. 1.3].
   - `π(FX) ≅ π(X)` for `F = τ^{-1}[1]`, so `τ_C X ≅ X[1]` in `C`. With `τ_D P_i = I_i[−1]` [BMRRT06, §1,
     definition of `F`], this gives `P_i[1] ≅ τ_C P_i` and `I_i ≅ τ_C^2 P_i` in `C`.

   - *Euclidean `Q`.* By [BMRRT06, Prop. 1.6] each `T_j` is an indecomposable `H`-module or some `P_i[1]`.
     If some `T_j ≅ P_i[1]`, we are done. Otherwise `T` is an `H`-module with `Ext^1_H(T,T) = 0`
     [BMRRT06, Prop. 1.7(c)] and with `n` non-isomorphic summands [BMRRT06, Thm. 3.3(a)(ii)]. So `T` is a
     tilting module [HR81, §1, p. 126: for hereditary `A`, `T_A` is tilting iff `Ext^1(T,T) = 0` and `T` has
     as many indecomposable summands as there are simples]. `H` is tame hereditary, so by [HR81, Lemma 3.1]
     some indecomposable summand `T_v` is preprojective (`τ^{-m}P_i`, `m ≥ 0`) or preinjective (`τ^m I_i`)
     ([CB, §7, Definitions]). In `C` these are `τ_C^{-m}P_i` and `τ_C^{m+2}P_i`.
   - *Dynkin `Q`.* `ind D^b(kQ)` is the mesh category of `ℤQ` [BMRRT06, Prop. 1.1] (= Happel [Ha88, I.5.6]),
     and the projectives form a section (a slice, as defined in [CK06, proof of Cor. 4]). So every
     indecomposable of `D` is `τ^m P_i`, and by [BMRRT06, Prop. 1.6] every indecomposable of `C` is
     `τ_C^m P_i`.
4. *An acyclic seed through `T_v`.* `τ_C^m` is induced by the autoequivalence `τ_D^m` of `D`, which commutes
   with `F`. By the formulas `Hom_C(πX,πY) = ⊕_i Hom_D(F^iX,Y)` and `Ext^1_C = ⊕_i Ext^1_D(F^iX,Y)`
   [BMRRT06, §1], it preserves `Hom_C` and `Ext^1_C`. So `T' := τ_C^m(H)` is cluster-tilting, and
   `End_C(T') ≅ End_C(H) ≅ End_H(H)` [BMRRT06, Prop. 1.7(d)]. Its quiver is `Q` (or `Q^op`), so it is acyclic.
   `T'` contains `τ_C^m P_i ≅ T_v`. By step 2, its seed `Σ'` has an acyclic exchange matrix and contains the
   cluster variable `x := X_{T_v}`, which also lies in `Σ_B`.
5. *Connect inside the star of `x`.* By [CK06, Cor. 3], the seeds whose clusters contain `x` form a connected
   subgraph of the exchange graph. Take a path `Σ_B = Σ_0 — Σ_1 — ⋯ — Σ_s = Σ'` in it. Each edge is a mutation
   at a cluster variable `≠ x`, since mutation at `x` removes `x`. Following the path with labelled seeds, `x`
   stays at label `v` and no step mutates at `v`. The last labelled seed is `Σ'` up to relabelling, so its
   matrix `μ_{j_s}⋯μ_{j_1}(B)` is acyclic up to relabelling, with all `j_t ≠ v`.

   Remarks on this step:
   - The same statement holds for every skew-symmetrizable cluster algebra [CL20, Thm. 6.2], which proves
     Fomin–Zelevinsky's Conjecture 4.14(3).
   - A categorical version also works. Completions of `T_v` correspond to cluster-tilting objects of
     `C_{H'}` [CK06, Thm. 5], and these are connected [BMRRT06, Prop. 3.5]; [BMR08, Thm. 5.1] then transports
     quivers. This is exactly the proof of [CK06, Cor. 3].
6. *Positive definite case.* `Q` is Dynkin, so by step 3 every summand is transjective and every `v` works. ∎

**Alternative to step 5: the leaf-row trick (no path avoiding `v` needed; this is the Lean route).**

*Observation (elementary).* Let `E` be acyclic, let `(B, L)` be the seed reached from `(E^T−E; I)` by a
sequence `ks` (rule (1.1) on all `2n` rows, as in the proof of Prop 2.6), and let `ℓ_i` be row `i` of `L`. Let
`Ê` be `E` plus a vertex `w` with three arrows `w → i`. Then `μ_ks(Ê^T−Ê)` is `B` plus the vertex `w` whose row
is `3ℓ_i`.

Proof. Under mutation at `k ≠ w`, row `w` follows exactly the rule for a bottom row of the extended matrix, as
in (2.6). That rule is positively homogeneous (`[3x]_+ = 3[x]_+`). Its initial value is `3e_i^T = 3·(row i
of I)`.

Hence: *if some row `ℓ_i` of `L` equals `±e_v^T`, then `B̂_v` (leaf orientation given by the sign) is
mutation equivalent to the acyclic quiver `Ê`.* The leaf orientation is immaterial, since `μ_w` reverses it.

To get such a seed, take `E := Q'`, the quiver of the acyclic seed `Σ'` of step 4 (with `x_v = X_{T_v}` the
initial variable at position `i`), and let `L` be the `C`-matrix of `Σ_B` with respect to `Σ'`.
- The `g`-vector of the cluster variable at `v` is `e_i`, since it is an initial variable.
- By tropical duality `G^T C = I`, row `i` of `C` is `e_v^T`. This is [NZ12, Thm. 1.2], `(G_t^{B;t_0})^T =
  (C_t^{−B^T;t_0})^{-1}`, with `−B^T = B` for skew-symmetric `B`. NZ12 assumes sign-coherence of `c`-vectors,
  which is [DWZ10, Thm. 1.7] (both on hand: `nakanishi-zelevinsky-1101.3736`, `dwz-0904.0676`).

So the leaf-row trick replaces [CK06, Cor. 3] by [NZ12, Thm. 1.2] + [DWZ10, Thm. 1.7]. Steps 1–4 are
unchanged. Either version is complete. For the paper, Cor. 3 is the shorter citation; the leaf-row version
matches the Lean route (`LEAN-ROUTE.md`).

**Proof of 7.3.** (⇐) is 7.1(a). (⇒) Lemma 7.2 gives `v`, and 7.1(b) applies.

## 3. Changes to Section 8

**Algorithm 8.1, step 2 (new).** If `S` is positive semidefinite:
- For `v = 1..n` form `B̂_v` (`n+1` vertices).
- Run steps 1 and 3–6 on `B̂_v`. Step 1 is recomputed for `B̂_v` (its `k_ij`, `M(t)`, `S`, `f`). By 7.1(c) its
  `S` is indefinite, so step 2 is never re-entered.
- Answer *yes* iff some run answers *yes*.
- If `S` is positive definite, only `v = 1` is needed.

**Theorem 8.2 (correctness): proof changes.**
- *Yes answers.* A yes in step 2 comes from a run on `B̂_v`. By the existing argument (steps 3–6, Prop 4.6),
  `B̂_v` is mutation-acyclic, so `B` is mutation-acyclic by 7.1(a).
- *Mutation-acyclic inputs with `S` psd.* Corollary 7.3 gives `v` with `B̂_v` mutation-acyclic. `B̂_v` is
  connected with `S(B̂_v)` indefinite (7.1(c)), so the existing indefinite-case argument (Thm 4.8 etc.)
  applied to `B̂_v` produces *yes*.
- Thm 4.8 needs exactly: connected, mutation-acyclic, `S` indefinite. All three hold for `B̂_v`.

**Theorem 8.3 (running time).**
- If `S` is psd, then `|b_ij| ≤ 2` (2×2 minors `4 − b_ij^2 ≥ 0`). So `B̂_v` has `n+1` vertices and
  multiplicities at most `β' = 3`, and `λ' = log2((n+1)·5) = O(λ)`, since `λ ≥ log2(3n)`.
- One run on `B̂_v` costs `O((n+1)^26 λ'^4)`, and there are `n` runs. So the psd branch costs `O(n^27 λ^4)`,
  and the theorem becomes `O(n^27 λ^4)` bit operations, hence `O(N^{17.5})`; Thm 1.1 changes accordingly.
- If `S` is positive definite, the psd branch costs `O(n^26 λ^4)`. Only singular psd `S` (affine type)
  pays the extra factor `n`.
- The `O(n^5(n+1))` mutation bound and the `O(n^9)` cost of Alg 7.3 disappear from the proof of 8.3.
- Remark 8.4's improved figure becomes `O(n^19 λ^3)`.

**What is deleted.**
- From Section 7: Lemma 7.1 (switch), Cor 7.2, Alg 7.3, Lemma 7.4, Example 7.5, Prop 7.6, Remark 7.7.
- From the appendix: the "From Section 7" proofs, `appendix.tex` lines 502–636.
- Seven [Se] (Thms 1.3, 1.4, Def 1.6, Cor 1.8) leaves the bibliography and the "What we use" list. It is used
  only in Section 7.
- New references: [BMR08], [BMRRT06], [CK06], [HR81]; optional [BMRT07], [CL20], [Ha88].

## 4. Citations (exact; verification status)

| Key | Paper | Used | Checked against |
|---|---|---|---|
| BMR08 | Buan, Marsh, Reiten, *Cluster mutation via quiver representations*, Comment. Math. Helv. 83 (2008) 143–177 | **Cor. 5.3** (full subquivers of mutation-acyclic are mutation-acyclic); Thm 5.1; Thm 6.1(a) | published PDF `docs/papers/bmr-math0412077/cmh-published.pdf` (text: `leaf/tools/bmr-cmh.txt`). **Cor 5.3 is not in the arXiv source on hand** (math/0412077 `main.tex`); cite the published version |
| BMRRT06 | Buan, Marsh, Reineke, Reiten, Todorov, *Tilting theory and cluster combinatorics*, Adv. Math. 204 (2006) 572–618 | §1 (def. of `C`, `τP = I[−1]`, Hom formula), Prop 1.1, 1.3, 1.6, 1.7(c)(d), Thm 3.3(a)(ii), Prop 3.5 | arXiv source `bmrrt-math0402054/main.tex`; Prop 3.5 number confirmed by its citation in published BMR08 and CK06 |
| CK06 | Caldero, Keller, *From triangulated categories to cluster algebras II*, Ann. Sci. ÉNS (4) 39 (2006) 983–1009 | **Thm 4**, **Cor 3** (§5.3), Thm 5, proof of Cor 4 (def. of slice) | published PDF (numdam) `caldero-keller-II-math0510251/published.pdf`; same numbers in arXiv math/0510251 |
| HR81 | Happel, Ringel, *Construction of tilted algebras*, in: Representations of Algebras (Puebla 1980), LNM 903, Springer 1981, 125–144 | §1 p. 126 (tilting criterion, hereditary case); **Lemma (3.1)** p. 132 | scanned PDF `docs/papers/happel-ringel-construction-lnm903/paper.pdf` (OCR text `leaf/tools/hr-joined.txt`) |
| CB | Crawley-Boevey, *Lectures on representations of quivers* (1992), already [CB] in the paper | §4 Classification (1)–(3); §7 Definitions | `crawley-boevey-quiver-lectures/qmain.txt` |
| BMRT07 | Buan, Marsh, Reiten, Todorov, *Clusters and seeds in acyclic cluster algebras*, Proc. AMS 135 (2007) 3049–3060, with Appendix by Buan, Caldero, Keller, Marsh, Reiten, Todorov | Thm A.1 (seeds ↔ tilting seeds) | arXiv math/0510359 source `bmrt-seeds-math0510359/bmrt.tex` (unnumbered `thmA` "Theorem A.1") |
| CL20 | Cao, Li, *The enough g-pairs property and denominator vectors of cluster algebras*, Math. Ann. 377 (2020) 1547–1572 | Thm 6.2 (seeds containing given variables connected), optional | arXiv 1803.05281v2 compiled PDF says "Theorem 6.2"; published numbering **not verified** (no access) |
| Ha88 | Happel, *Triangulated categories in the representation theory of finite dimensional algebras*, LMS LN 119 (1988) | I.5.6 (ℤQ), quoted via BMRRT06 Prop 1.1 | **not on hand**; cite through BMRRT06 Prop 1.1 |

Not needed:
- Fu–Geng 1811.04735. Its Thm 1.2 (source label `t:main-2`) is connectivity of the cluster-tilting graph for
  any connected hereditary category with tilting object. For `mod H` that is BMRRT06 Prop 3.5. Its §3 quotes
  Iyama–Yoshino Thm 4.7/4.9 and "[FG, Thm 3.3]" (an earlier Fu–Geng paper): the IY reduction of `C(mod H)` at a
  rigid indecomposable is `C(mod H')`. This is a citable alternative to CK06 Thm 5.
- Hubery 0812.1475.

## 5. Notes and open points

- **Dynkin case citation.** The fact used is that the projectives form a section of `ℤQ` and that every
  vertex is a `τ`-translate of it. It is standard (Happel I.5.6; also "every indecomposable over a
  representation-finite hereditary algebra is preprojective", e.g. Assem–Simson–Skowroński Vol. 1, Ch. VIII).
  No exact textbook number was verified locally.

  A one-paragraph proof from [CB] facts is available. For Dynkin `Q` the Coxeter matrix has no nonzero fixed
  vector ([CB §7, proof of Lemma 1]: `c y = y` iff `y` is radical, and Dynkin forms have zero radical).
  Suppose `τ^m X ≠ 0` for all `m`. By finiteness (CB §5 Thm 2), `τ^p Y ≅ Y` for `Y = τ^a X` and some `p > 0`.
  Then `Σ_{i<p} c^i dim Y` is a nonzero fixed vector, a contradiction. So `X ≅ τ^{-m}P` (CB §6 Lemma 3).
- **Choosing `v` in advance (open; not used).** The argument shows that `v` works iff `T_v` is transjective
  (⇐ is step 4–5; ⇒ uses CK06 proof of Cor 4: acyclic seeds are slices of the transjective component).
  Via `c = L^{-1}ν = G^T ν` (tropical duality) and `g_v·δ = −defect(T_v)`, "transjective" should be the
  condition `c_v ≠ 0` of the old Cor 7.2(c). That is, "`S` minus row and column `v` is positive definite".
  This would remove the factor `n`, but it rests on Seven's admissibility theory and is not proved here.
- **Experiments consistency.** In the oriented triangle `1 →(2) 2 →(1) 3 →(1) 1` the vertex opposite the
  double edge fails. Mutations at the two endpoints of the double edge keep an oriented triangle whose double
  edge joins them. Deleting that vertex leaves a Kronecker quiver, which is affine, consistent with the remark
  above.
