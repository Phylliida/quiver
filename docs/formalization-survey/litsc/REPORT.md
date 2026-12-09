# LITSC: is SC's sign-coherence proof new, and was sign-coherence formalized before? (2026-12-08)

Read-only literature check by agent LITSC (report saved by the coordinator; working notes in `NOTES.md`).
Theorem numbers computed from the arXiv LaTeX sources.

## Short answer
- **Route:** GHKK's (consistent scattering element → mutation invariance → supports → sign-coherence), as organized
  by Nakanishi. Parts (a) and (c) are known arguments rewritten algebraically.
- **Apparently new:** the direct ψ-level-induction proof of the **cone lemma** in part (b): log(g_s Ψ_k⁻¹) and
  log(Ψ_k⁻¹ g_s) lie in N⁺_s ∩ N⁺_{μ_k^± s} (`MIFin2.lean`: `As_mem_coneP`, `Ab_mem_coneM`). This gives a **direct
  proof of Nakanishi III Cor 6.21** ("admissible region": g_z(D_s) ≠ id ⇒ b′_k ≥ 0 for all k) in the skew-symmetric
  case, without D_{μ_k s}. Nakanishi writes after Thm 6.9: "This property is nontrivial, and so far we have no direct
  proof", and after Cor 6.21: "It is an interesting problem to give a direct proof of this property" (he checks rank 2
  only, Ex 6.22). Sign conventions checked to match.
- **Not new:** the uniqueness step (two expansions of the same rational function agree) restates GHKK Thm 1.24
  Step II / Nakanishi Lem 6.18; SC's `rev_conv_iff` is a polynomial-reflection form of it.
- **Formalization:** no earlier machine formalization of sign-coherence, cluster scattering diagrams, or their
  mutation invariance found. Concurrent work: Mizuno's *Mei* (Lean, TauCeti) has KS diagrams/consistent completions,
  rank-2 consistency, A₂/B₂ diagrams, but no mutation invariance or sign-coherence found; TauCeti's cluster-algebra
  roadmap lists `cVector_signCoherent` as a `sorry` target.

## 1. Components vs closest published argument
**(a) Scattering element by ψ-coordinates** — same as GHKK Thm 1.21 proof via Prop 1.20 (= Kontsevich–Soibelman
2.1.6, Nakanishi III Thm 3.5). CT (wall element on e_k^⊥ is Ψ[e_k]) = Nakanishi III Prop 3.18. Group model (Poisson
operators by x-weight, exp-bijection without BCH) is formalization design.

**(b) Mutation invariance.** Published proof: GHKK Thm 1.24 (§1.3) via Thm 1.28 (App. C, Steps I–VII); Nakanishi III
§6 (Thm 6.9, Lem 6.16, Prop 6.17, Lem 6.18) follows it. Shared with GHKK: SC's level Σ_{i≠k} a_i = GHKK's d̄ (App. C)
= Nakanishi's deḡ; "finitely many terms per level" = GHKK Thm 1.28 / Nakanishi Lem 6.16(a), proved there by the
joint-by-joint KS construction + a rank-2 bound; same key computation (conjugation by Ψ multiplies a class by
(1+u)^α: GHKK Lem C.8 = Nakanishi Prop 1.24(a)); α ≥ 0 / α < 0 split mirrors GHKK's positive/negative joints.
Different: SC never uses walls, joints, loops, rank-2 factorization or consistency — a level induction on ψ-coordinates
of g_s alone, and it proves the stronger cone bound above. Uniqueness via ψ-injectivity (`thetaD_injective`,
`mi_unique`, `rho_As`) vs GHKK/Nakanishi's extended diagrams + support minimality: different in form, same idea.
`rho_As` ⇔ GHKK Thm 1.24 via KS; quantum/DT analogue = KS/Keller mutation rule (Keller 1102.4148 §4).
Other proofs checked, none both curve-free and direct: Davison–Mandel App. A (reduces to GHKK), Mou 2110.02416 (same
strategy), Mou 1910.13714 (rep theory of QPs), Bridgeland 1603.00416 (Hall algebras), Reading 1712.06968 §4.1 and
Muller 1503.04675 Lem 5.2.1 (cite GHKK), Reading 1806.05094 (acyclic finite type only), Cheung et al. 1508.01404 (rank
2). Not read in detail: KS 1303.3253, Gross–Siebert slab arguments.

**(c) Facet induction** — Nakanishi II Thm 3.3 (cf. Reading 1712.06968 Thm 4.10), not GHKK's own Cor 5.5 proof.
SC transports only "W ≠ 1 at one generic point per facet" and gets genericity from Lex(ℤⁿ): mild simplification /
formalization device.

## 2. Earlier machine formalizations
- Sign-coherence: none found (Lean/Mathlib, Coq/Rocq, Isabelle/AFP, HOL, Mizar). TauCeti roadmap #1858 (merged
  2026-11-10) lists it as a `sorry` target; says the cluster scattering diagram is "not yet statable".
- Scattering diagrams: Mizuno's Mei (≈1,000 commits Oct–Nov 2026) and TauCeti PRs of 2026-12-08 (directed scattering
  diagrams, finite KS complexes) — concurrent, heading for the same theorem by the GHKK route.
- Cluster algebras: AxiomMath/ClusterAlgebras (FWZ ch. 1–7, finite type assuming Cartan–Killing; no Laurent
  phenomenon, no c/g-vectors); TauCeti (exchange matrices, Y-seeds, Laurent rings); KTKAW/rank4-paper (rank-4
  mutation-acyclicity decidability).
- Laurent phenomenon: atlas-lean PR #6125 (merged 2026-11-22), rank 2 only.

## 3. Verdict
- Not new: the route; (a), CT; the two-expansion identity; (c).
- Reformulations: curve-free group-element form; uniqueness via ψ-injectivity.
- Apparently new: direct proof of the cone lemma and hence of Nakanishi III Cor 6.21 (skew-symmetric case).
  Confidence ≈ 60–70% that no published direct proof exists.
- First machine-checked proof of sign-coherence for every skew-symmetric B: confidence ≈ 85%.

**Expert checks:** (1) post-2021 direct proofs of Cor 6.21 (Nakanishi's book MSJ Memoirs 41 (2023); KS 1303.3253;
Zhou 1901.04166; Cheung–Kelley–Musiker 2110.08157); (2) statement fidelity (`csd` = GHKK's g_s; `RootSC`/`.cvec` =
FZ IV c-vectors, signs, B vs Bᵀ — coordinator verified `Seed.mutate` is the standard principal-coefficient
mutation from C = I); (3) does the cone lemma extend to skew-symmetrizable B (factor d_k)? If so, a direct proof of
the key step of GHKK Thm 1.24 in general — possibly worth a short note.

## Sources
- [GHKK 1411.1394](https://arxiv.org/abs/1411.1394) · [Nakanishi I 2201.11371](https://arxiv.org/abs/2201.11371) · [II 2103.16309](https://arxiv.org/abs/2103.16309) · [III 2111.00800](https://arxiv.org/abs/2111.00800)
- [Reading 1712.06968](https://arxiv.org/abs/1712.06968) · [Reading 1806.05094](https://arxiv.org/abs/1806.05094) · [Reading–Stella 2603.19391](https://arxiv.org/abs/2603.19391)
- [Mou 1910.13714](https://arxiv.org/abs/1910.13714) · [Mou 2110.02416](https://arxiv.org/abs/2110.02416)
- [Davison–Mandel 1910.12915](https://arxiv.org/abs/1910.12915) · [Bridgeland 1603.00416](https://arxiv.org/abs/1603.00416) · [Keller 1102.4148](https://arxiv.org/abs/1102.4148) · [Muller 1503.04675](https://arxiv.org/abs/1503.04675) · [Cheung et al. 1508.01404](https://arxiv.org/abs/1508.01404)
- [AxiomMath/ClusterAlgebras](https://github.com/AxiomMath/ClusterAlgebras) · [atlas-lean #6125](https://github.com/facebookresearch/atlas-lean/pull/6125) · [TauCeti roadmap #1858](https://github.com/TauCetiProject/TauCetiRoadmap/pull/1858) · [Mei](https://github.com/yuma-mizuno-lean/Mei) · [KTKAW/rank4-paper](https://github.com/KTKAW/rank4-paper)
