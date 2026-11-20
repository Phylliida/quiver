# Phase II blueprint: sign-coherence at every root of an acyclic mutation class

Goal: prove `FK.SCMutAcyclic` (equivalently `SCBoth B⁰` for every acyclic skew-symmetric `B⁰`) with the
definitions of `lean/QuiverMutation/FK/Defs.lean`, so that Phase I (`BLUEPRINT.md`, M1–M6) turns
`axiom fuKeller_gvec_mutation` into a theorem (§6(A) of `BLUEPRINT.md`). This is a scoping document; no
Lean was written. Journal: `phase2-scoping-journal.md`. Numerics: `phase2/check_phase2.py`.

Sources. **On hand** (`docs/papers/`): [DK] Dehy–Keller 0709.0882; [BMRRT] math/0402054; [FZ IV];
[NZ]; [DWZ II] 0904.0676; [ST]; [RS] Reading–Speyer, *Combinatorial frameworks* 1111.2652; [Palu];
[Pl] Plamondon 1004.0830; [Keller] 1202.4161. **Fetched for this blueprint** (text read, numbering checked
in the arXiv text unless marked): [Nak-II] T. Nakanishi, *Cluster algebras and scattering diagrams,
Part II*, arXiv:2103.16309 (89 pp); [Nak-III] *Part III*, arXiv:2111.00800 (110 pp) (both MSJ Mem. 41,
2023); [Fu] C. Fu, *c-vectors via τ-tilting theory*, J. Algebra 473 (2017), arXiv:1404.4260 (numbering
read from the ar5iv rendering, through a summarizer, so it is second-hand); [GHKK] arXiv:1411.1394
(abstract only; theorem numbers come from Nakanishi's citations of it). Numbers marked **(recalled)** were
not checked against a source.

---

## 0. Verdict

1. **No route is substantially cheaper than about 15k lines.** I found no proof in the literature, and
   no elementary argument, that gives sign-coherence at the *non-acyclic* roots of an acyclic class
   from the [ST] description at the acyclic root (§2). Every known proof goes through one of three
   theories: 2-CY categories (cluster categories, τ-tilting, cluster characters), quivers with
   potentials, or scattering diagrams. [RS]'s own table (l. 1139–1153) credits the conjecture only to
   [DWZ II] and to categorical works ([Demonet] for "a class including acyclic"). It says
   explicitly (l. 1313) that framework results refer to one specific `B`.
2. **The route that reuses the most of ST** is the cluster category of `kQ`, with [DK]'s indices.
   It is *not* the cheapest. Its bottleneck is the construction of a triangulated 2-CY category
   `C_Q`, and ST supplies none of that: Keller's orbit-category theorem needs dg methods, and nothing
   in Mathlib or the project is close (§3, route A). My estimate is 25–45k lines, with research-level
   risk in the construction.
3. **Recommended route: GHKK sign-coherence as reorganized in [Nak-II, §3] and [Nak-III], built
   interface-first.**
   * **Stage A** (5 milestones, about 1.6–2.6k lines, low to moderate risk) proves
     `∀ R skew, RootSC R` from an abstract `SupportSystem`. This is the support of the cluster
     scattering diagram, with exactly the three properties [Nak-II, Props 3.1, 3.2] uses. Stage A
     reuses Phase I M1–M4 almost verbatim: [Nak-II]'s induction is NZ's induction plus a chamber
     argument.
   * **Stage B** (25–43 milestones, about 12–25k lines, high risk) constructs the cluster scattering
     diagram following [Nak-III, §§1–4, 5.1–5.3, 6.1–6.4, 6.6] and instantiates the interface.
   * The route is not restricted to acyclic classes. Acyclicity buys nothing in it.
4. **Overall estimate: about 20k lines (range 14–30k), 30–50 one-agent milestones**, i.e. 5–10 times
   Phase I. The ST effort finished at about 0.5–0.7 of its estimate, but it had representation-theory
   foundations to build on. Stage B has none in the project (pro-nilpotent groups, formal power
   series automorphisms, cones in `ℝⁿ`), so I do not discount it.
5. **A fact the go/no-go must weigh** (§7): every consumer of `fuKeller_gvec_mutation` (`lemmaD`,
   hence `tauShift`, `theoremB'`, `select_*'`, `chain`) also depends on `clusterModel_exists`.
   Removing the FK axiom alone therefore makes **no** reported theorem axiom-free; it only shortens
   their axiom lists from two to one. In addition, `clusterModel_exists` already contains
   [DK, §3 Theorem] as the field `ind_mut`. With *one more* [DK] field (sign-coherence of indices,
   [DK, §2.4]), `SCBoth` for wild connected `B⁰` follows in a few hundred lines ("Option Z", §6). That
   is axiom trading and outside the brief, but it is the cheap alternative to Phase II.
6. **Recommendation:** conditional go. Run Stage A only if the user confirms full removal at the
   price in item 4. Then pass gate G1 and get an explicit second go before Stage B. Otherwise choose
   Option Z or `BLUEPRINT.md` §6(B) (§7).

---

## 1. Lean targets and trivial cases

Definitions (existing, `FK/Defs.lean`; unchanged):

```lean
def RootSC (R : Mat n) : Prop :=
  ∀ (q : List (Fin n)) (a : Fin n), (∀ i, 0 ≤ (seedOf R q).C i a) ∨ (∀ i, (seedOf R q).C i a ≤ 0)
def SCBoth (R : Mat n) : Prop := ∀ ks, RootSC (mutateSeq ks R) ∧ RootSC (mutateSeq ks (-R))
def SCMutAcyclic : Prop :=
  ∀ (m : ℕ) (B0 : Mat m), IsSkew B0 → IsAcyclic B0 → ∀ ks, RootSC (mutateSeq ks B0)
```

Phase II deliverable (new file `FK/Phase2.lean`, statements fixed now):

```lean
/-- Sign-coherence of `c`-vectors at every skew-symmetric root ([GHKK], via [Nak-II, Thms 3.3, 3.4]). -/
theorem rootSC_of_isSkew {n : ℕ} {R : Mat n} (hR : IsSkew R) : RootSC R
/-- The Phase II target. -/
theorem scMutAcyclic : SCMutAcyclic :=
  fun _ B0 hskew _ ks => rootSC_of_isSkew (isSkew_mutateSeq hskew ks)  -- name of the skew-preservation lemma to look up
/-- What the swap (BLUEPRINT §6(A)) consumes. -/
theorem scBoth_of_acyclic {B0 : Mat n} (hskew : IsSkew B0) (hacyc : IsAcyclic B0) : SCBoth B0 :=
  scBoth_of_scMutAcyclic scMutAcyclic hskew hacyc                              -- M1, exists
```

Acceptance is that of Phase I (no `sorry`/`axiom`/`native_decide`; `#print axioms` = the three
standard ones; the import closure avoids `Axioms.FuKeller`, `FKChain`, `ClusterIndex`, `ClusterCat`).

**What is trivial or already proved**
* *Acyclic roots.* `RootSC R` for acyclic skew `R` follows from relabelling to upper-labelled form
  and `rootSC_of_upperLabelled` (M1). The only extra piece is a relabelling lemma for `seedOf`,
  `(seedOf (relabel σ R) q).C = relabel σ (seedOf R (q.map σ)).C`, about 100–150 lines (check
  `ST/Reach.lean` and `Basic.lean` first).
* *Rank ≤ 2.* Every skew `R` of size `≤ 2` is acyclic, so `SCMutAcyclic` restricted to `m ≤ 2` is the
  previous item.
* *Finite type.* The exchange graph is finite, so a computational certificate (closure of a finite
  set of seeds under mutation) would do it. The consumers are wild, so this is not worth doing.
* *Nothing else is trivial.* Already in rank 3 there are non-acyclic roots: the oriented 3-cycle of
  type `A₃`, and wild cyclic triangles such as `(2,2,3)`. About one third of the random roots in
  `check_phase2.py` are non-acyclic.

---

## 2. Why the ST description does not re-root (sharpening `BLUEPRINT.md` §2)

These are elementary observations of mine. Their numerical checks are §8.

* **Row-wise tropical evolution (unconditional).** `Seed.mutate` updates `C` entrywise by
  `c'_{ij} = c_ij + [c_ik]₊[b_kj]₊ − [−c_ik]₊[−b_kj]₊`, so each **row** evolves on its own by a
  piecewise-linear map. With `Θ_{t→s}` the composite along the path, row `i` of `C_s^{B_t;t}` is
  `Θ_{t→s}(e_i)`. In the project's notation, the step at `l` is exactly `dkPhi (−B_q) l`
  (check N1). The maps compose along paths, and each step is an involution.
* **Hence** `RootSC(B_t)` ⟺ every `Θ_{t→s}` is linear on the positive orthant `O⁺_t`. [ST] (applied to
  `B⁰` and `−B⁰`) gives `Θ_{t₀→s}` only on `O⁺ ∪ O⁻`. Since `Θ_{t→s} = Θ_{t₀→s} ∘ Θ_{t→t₀}` and
  `Θ_{t→t₀}(O⁺_t)` is (granting the true dualities) the `G`-cone of `t` rooted at `t₀`, one needs the
  linearity of `Θ_{t₀→s}` on every `G`-cone. That is the content of the change-of-root formula
  (Conj 7.12), i.e. of the axiom itself.
* **Re-rooting at another acyclic seed `u` fails.** `Θ_{t→u}(O⁺_t) ⊆ O^±_u` means `C_u^{B_t;t} ≥ 0` or
  `≤ 0`. Under the dualities this forces `u ≅ t` or `u ≅ t[1]`, so `B_u` is `B_t` up to relabelling,
  and `u` acyclic means `t` acyclic.
* **Two-term silting in `D^b(kQ)` misses seeds.** Root `t` corresponds to a silting lift `S_t` of a
  cluster-tilting object `T_t`. The seeds that are 2-term relative to `S_t` are counted by the
  support τ-tilting modules of the *tilted* algebra `End_D(S_t)`, not of the *cluster-tilted* algebra
  `End_C(T_t)` (`A₃`: 12 vs 14). So the cluster category, or a scattering diagram, cannot be avoided.
* **Frameworks, Cambrian fans, semi-invariant pictures** ([RS]; Reading–Speyer sortable elements;
  Igusa–Orr–Todorov–Weyman) all model the pattern **rooted at the acyclic seed**. [RS] says so
  explicitly at l. 1313.

---

## 3. Route comparison

Sizes are new Lean lines on top of the current repo, including Phase I M1–M4 (done).

| Route | Reuses | Missing (main items) | Lines | Risk |
|---|---|---|---|---|
| **A** cluster category + [DK] indices (or τ-tilting) | ST rep(Q), Hom/Ext¹, LES, exceptional objects; `ClusterCat.lean` shapes | triangulated 2-CY `C_Q`, Krull–Schmidt, cluster-tilting theory, quiver mutation | 25–45k | very high (construction of `C_Q`) |
| **B** GHKK via [Nak-II/III] (**recommended**) | Phase I M1–M4 (dualities), `gMut`, NZ algebra | scattering diagrams: structure group, consistency, KS theorem, CSD, mutation invariance | 14–30k | high (Stage B), but a complete self-contained text exists |
| **C** [DWZ II, Thm 1.7] + [FZ IV, Prop 5.6] | rep(Q) only marginally | QPs over complete path algebras, splitting theorem, mutation, decorated reps, F-polynomials | 30–45k | high |
| **C′** [Fu, Thm A.1] framed-QP argument | — | DWZ I + Keller–Yang derived equivalences (or a QP-level corner lemma, not located) | 20–40k | high, plus an unlocated lemma |
| **D** [FK]/Palu cluster characters, [Pl], Nagao, [Demonet] | — | A plus Euler characteristics of quiver Grassmannians / DT theory | > 40k | very high |
| **E** elementary, acyclic-specific | all of ST | a proof (none known) | ? | research |

### Route A — cluster category of `kQ` (the most ST reuse)

**The argument (my packaging; each step is in the literature).** Work in a Hom-finite 2-CY
triangulated category `C` with a cluster structure, where seeds `t` correspond to cluster-tilting
objects `T_t` and the quiver of `End(T_t)` is `−B_t` (the project's convention, `quiv_proj`). Then:
1. **Rows of `C` are indices.** Fix the root `t`, with `T := T_t` and `T' := T_s`. Row `j` of
   `C_s^{B_t;t}` equals `ind_{T'}(T_j)`. Induct along the path from `t` to `s`. The base is
   `ind_T T_j = e_j` [Palu, Lemma 2.1(3)]. At each step both sides move by the same PL map: the left
   side by the row-wise rule (`dkPhi (−B_s) l`, check N1), the right side by
   [DK, §3, Theorem "thm:index-transform"] with multiplicities given by the quiver.
2. **Sign-coherence.** By [DK, §2.4], the indices of the direct summands of a rigid object are
   sign-coherent. That paragraph rests on the Proposition of [DK, §2.2]: the minimal
   `T'`-presentation of a rigid object has no common summands. Apply it to the rigid object
   `T = ⊕ T_j`: column `l` of `C_s^{B_t;t}` is sign-coherent.

In the arXiv source of [DK] all theorems are unnumbered (`\newtheorem*`). `AXIOMS.md` calls the index
theorem "Thm 3.1".

**Theorems needed and where they are stated**
* `C_Q` is triangulated: Keller, *On triangulated orbit categories* (Doc. Math. 2005) **(recalled)**.
* Objects of `C_Q` are `ind(mod H) ∪ H[1]`, with Hom/Ext¹ formulas: [BMRRT, Props 1.6, 1.7]. τ is
  the AR translation: [BMRRT, Prop 1.3]. Cluster-tilting = maximal rigid with `n` summands:
  [BMRRT, Thm 3.3]. Exactly two complements: [BMRRT, Thm 5.1]. (Numbers per `AXIOMS.md`, checked
  there against the arXiv source on hand.)
* `C = add T * add T[1]`: Keller–Reiten (cited in [DK, §1]) **(recalled)**. Exchange triangles and
  complements in general 2-CY categories: Iyama–Yoshino **(recalled)**.
* Quiver mutation: [BIRS] Buan–Iyama–Reiten–Scott, Compos. Math. 145 (2009), §II.1 cluster structure
  (`AXIOMS.md` cites "(4)"); quiver-mutation theorem under "no loops/2-cycles", Thm I.1.6
  **(recalled)**. No 2-cycles for `C_Q`: Buan–Marsh–Reiten, *Cluster mutation via quiver
  representations*, Comment. Math. Helv. 83 (2008) **(recalled)**.
* τ-tilting variant (instead of 1–2): Adachi–Iyama–Reiten, Compos. Math. 150 (2014). Thm 2.14 is
  left-right symmetry (as cited in [Fu]); the bijections with 2-term silting and with cluster-tilting
  objects are Thms 3.2 and 4.1 **(recalled)**. Then [Fu, Thm 3.1] (τ-tilting c-vectors are
  sign-coherent), [Fu, Prop 3.2] (criterion via bricks), and Treffinger, JPAA 223 (2019),
  arXiv:1711.01152 **(numbers not checked)**. This variant still needs `C_Q`, to identify the
  combinatorial seeds with support τ-tilting modules of `End_C(T_t)`, and it adds non-hereditary
  module theory (`τ = D Tr`, the AR formula) that ST does not have.

**Prerequisites.** Present: rep(Q) over any field, Hom/Ext¹, LES, exceptional pairs and sequences,
Happel–Ringel, universal extensions (ST). Missing:
* (A1) `D^b(rep Q)`, morphisms with Yoneda composition, τ and Serre duality: 3–5k.
* (A2) `C_Q` as a triangulated 2-CY category: 15–30k. Without dg-enhancements the octahedral axiom
  for the orbit category has to be proved by hand, and I know of no source that does that.
* (A3) Abstract 2-CY cluster-tilting theory (Keller–Reiten presentations, Palu index, [DK],
  Iyama–Yoshino, BIRS quiver mutation, no 2-cycles for `C_Q`): 6–10k. Mathlib's `Pretriangulated`
  and `IsTriangulated` API helps here.
* (A4) Steps 1–2 above: about 1k.

**Risks.** A2 is research-level formalization. Synergy: the same construction would discharge most
fields of `clusterModel_exists`. That axiom would then still need preprojective theory for wild `Q`
(`T_mod`, `T_shmod`) and Kerner's rigid-uniqueness lemma (`mod_rigid_inj`), which are themselves
substantial.

### Route B — GHKK via Nakanishi (recommended; details in §4)

* **Combinatorial core.** [Nak-II, §3.2, Thm 3.3] proves column sign-coherence of `C_t^{t₀}`
  **simultaneously** with the dualities, by induction on `d(t₀, t)` with both `t₀` and `t` varying.
  * Its claims `(a)_d` and `(c)_d` are NZ-type identities: (3.3)–(3.6) and (3.7)–(3.10). [Nak-II]
    proves them in Props 2.3 and 2.7, using sign-coherence only at vertices already treated
    (Remarks 2.4, 2.8).
  * Claim `(b)_d` is the chamber argument: the open `G`-cone is a chamber of the support `S(B_{t₀})`;
    each c-vector is the normal of a wall; walls have positive normals; so c-vectors are
    sign-coherent.
  * Singular `B` is handled by the principal extension [Nak-II, Thm 3.4]. Every odd-rank skew `B` is
    singular, rank 3 included.
* **Scattering input (only two statements).**
  * [Nak-II, Prop 3.1] = [GHKK, Thms 1.12, 1.28]: walls have positive normals; `e_i^⊥ ⊆ S(B)`; the
    open positive orthant is a chamber.
  * [Nak-II, Prop 3.2] = [GHKK, Thm 1.24]: the PL map `φ_{t₀}^{t₁}` maps `S(B_{t₀})` onto `S(B_{t₁})`.
* **Their proofs** (in [Nak-III]):
  * construction: Thm III.2.20 (= [KS], [GHKK, Thm 1.17]), Thm III.3.12 (existence and uniqueness of
    the CSD, [GHKK, Thm 1.21]), Prop III.3.19 ([GHKK, Thm 1.28]);
  * mutation invariance: Thm III.6.9 ([GHKK, Thm 1.24]), Cor III.6.21. Its proof uses the "positive
    realization" (Construction III.5.14, Thm III.5.17, Prop III.5.18), so §§5.1–5.3 are needed. §5.4
    and §7 (theta functions, positivity) are not.
  * Total: about 73 pages of [Nak-III] plus about 25 pages of [Nak-II] (of which §2 overlaps
    Phase I).
* **Prerequisites present:** all of Phase I's dualities (M1–M4), `gMut` (the integer `φ`; M4's
  `gvec_transition` is [Nak-II, Prop 2.22] in integer form), and the seed and matrix library.
  **Missing:** everything in [Nak-III].
* **Risks:**
  * the formalization of consistency. Path-ordered products along curves are the textbook
    definition; I recommend the algebraic characterization at general points ([Nak-III, §2.3,
    Prop 2.16, Thm 2.20]);
  * the joint and loop analysis of Construction III.5.14 and Thm III.5.17;
  * the extended structure group in §6.2–6.3;
  * the inverse limits over the degree truncations, everywhere.

### Route C — DWZ

[DWZ II, Thm 1.7] (on hand) proves FZ IV Conj 5.4 (constant term 1); with [FZ IV, Prop 5.6] (on
hand) this gives sign-coherence. Needed from DWZ I (arXiv:0704.0649; numbers **recalled**):
* complete path algebras and right-equivalences, i.e. automorphisms given by infinite compositions;
* the splitting theorem (Thm 4.6) and QP mutation;
* nondegeneracy. Acyclic classes get it free: `(Q, 0)` is rigid, rigidity is preserved by mutation
  (Thm 8.10), and rigid implies nondegenerate (Cor 8.2). This is the one simplification acyclicity
  brings.

From DWZ II: decorated representations and their mutation, and F-polynomials. Either Euler
characteristics of quiver Grassmannians, or the `E`-invariant route of §6–7, which still needs all of
the QP theory. Estimate 30–45k.

### Route C′ — Fu's short proof [Fu, Appendix A.6, Thm A.1]

* **The argument.** Frame the quiver: add a frozen vertex `i+n` with an arrow `i+n → i`. Take a
  nondegenerate potential and mutate at mutable vertices only. **No arrow ever appears between two
  frozen vertices**: in the derived category of the Ginzburg algebra the frozen projectives are
  fixed by the Keller–Yang equivalences, and there are no paths between them. Hence column
  sign-coherence: if column `k` had both signs, mutation at `k` would create a frozen–frozen arrow.
* **Combinatorial core** (worth recording): in the extended matrix `[[B, −Cᵀ], [C, 0]]`, the
  frozen–frozen block stays zero ⟺ sign-coherence.
* **What it needs.** DWZ I (Prop 7.1, quiver of a nondegenerate mutation) and Keller–Yang (Thm 3.2,
  **recalled**). For acyclic classes nondegeneracy is free, as in route C. Without Keller–Yang one
  would need a QP-level lemma: `(1−e_k) J(Q,W) (1−e_k) ≅ (1−e_k) J(μ_k(Q,W)) (1−e_k)`. I did not
  locate a source for it. That would be 12–20k (DWZ I) plus the lemma.
* **In the cluster category of an acyclic quiver,** the same idea works only if the framed quiver
  `(B_t; I)` is itself mutation-acyclic. I do not know whether it is, and the cluster category would
  still be needed. Not pursued.

### Route E — elementary, acyclic-specific

None known (§2). The only spike with a concrete target: instantiate Stage A's `SupportSystem`
(§4.2) for acyclic `B⁰` with ST-style data, i.e. King semistability walls
`D(V) = {θ : θ·dim V = 0, θ·dim V′ ≤ 0 for V′ ⊆ V}` of bricks `V` of `kQ`, transported by the
`φ`-maps. Properties (a) and (b) are easy at the acyclic root. The equivariance (c) is the open part.
It is equivalent in strength to mutation invariance of the stability scattering diagram, for which I
know only proofs through Bridgeland's Hall-algebra comparison plus [GHKK]. Odds: low. Not on the
recommended path.

---

## 4. Recommended route: milestones

Two stages. Stage A ends at gate G1 and is the cheap test of the whole route: after it, the only
missing input is `SupportSystem`. Stage B constructs it.

### 4.1 Conventions
* New directories `lean/QuiverMutation/FK/` (Stage A) and `lean/QuiverMutation/SD/` (Stage B),
  namespaces `QuiverMutation.FK` and `QuiverMutation.SD`. The Phase I acceptance rules apply
  (`BLUEPRINT.md` §4). Each milestone appends to `PROGRESS.md` and writes `P<k>-journal.md`.
* Real geometry lives in `Fin n → ℝ` with the dot product. For skew-symmetric `B` the skew-symmetrizer
  is `D = 1`, so [Nak-II]'s `( , )_D` is the dot product.
* `φ_k^B` is the real version of `FK.gMut`. [Nak-II, (2.71)] and M4's `gvec_transition` agree on
  integer `G`-cone generators (Phase I numerics). Confirm on reals in P2.

### 4.2 Stage A — sign-coherence from a support interface (`FK/`)

**P1 `FK/Graded.lean` — distance-graded NZ dualities (300–450 lines; needs Phase I M1–M4).**
[Nak-II, Props 2.3, 2.7 with Remarks 2.4, 2.8]: the dualities at distance `≤ d+1` follow from
sign-coherence at distance `≤ d`. `Duality.lean` (196 lines) proves the same under the global
`SCBoth R`, by induction on `q.length` (`nz_duality_len`). P1 copies it with a graded hypothesis.
```lean
def SCUpTo (R : Mat n) (d : ℕ) : Prop :=          -- sign-coherence for all roots of both classes, paths ≤ d
  ∀ ks (q : List (Fin n)), q.length ≤ d → ∀ a,
    ((∀ i, 0 ≤ (seedOf (mutateSeq ks R) q).C i a) ∨ (∀ i, (seedOf (mutateSeq ks R) q).C i a ≤ 0)) ∧
    ((∀ i, 0 ≤ (seedOf (mutateSeq ks (-R)) q).C i a) ∨ (∀ i, (seedOf (mutateSeq ks (-R)) q).C i a ≤ 0))
theorem nz_duality_upTo (hR : IsSkew R) (d : ℕ) (hsc : SCUpTo R d) (q) (hq : q.length ≤ d + 1) :
    (seedOf R q).C * oppC R q = 1 ∧ (gmat R q)ᵀ = oppC R q ∧
    ∀ k, (seedOf (mutate k R) (k :: q)).C = leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C
theorem SCBoth_iff_forall_upTo : SCBoth R ↔ ∀ d, SCUpTo R d
```
The off-by-one (`≤ d+1` vs `≤ d`) must be fixed from [NZ, §3] and [Nak-II, Remarks 2.4, 2.8]. Do
that first. Numerics: N2 and N3 in `check_phase2.py`, and the Phase I template `M1Num_t.lean`.

**P2 `FK/Cones.lean` — G-cones, φ and Prop 2.22 (400–650 lines; needs P1).**
```lean
def toR (v : Vec n) : Fin n → ℝ := fun i => v i
def gcone (R : Mat n) (q : List (Fin n)) : Set (Fin n → ℝ) :=        -- σ(G), simplicial cone on the columns
  {x | ∃ a : Fin n → ℝ, (∀ j, 0 ≤ a j) ∧ x = ∑ j, a j • toR (fun i => gmat R q i j)}
def phiR (B : Mat n) (k : Fin n) (x : Fin n → ℝ) : Fin n → ℝ :=        -- real gMut
  fun j => if j = k then -x k else x j + max (B j k) 0 * x k - B j k * min (x k) 0
theorem phiR_involutive (hB : IsSkew B) : phiR (mutate k B) k ∘ phiR B k = id
theorem continuous_phiR : Continuous (phiR B k)
theorem gcone_eq_dual (hR) (hsc : RootSC R) (q) :                    -- from GᵀC = 1 (M1)
    gcone R q = {x | ∀ a, 0 ≤ ∑ i, x i * (seedOf R q).C i a}
/-- [Nak-II, Prop 2.22], graded. -/
theorem phiR_image_gcone (hR) (hsc : SCUpTo R d) (q) (hq : q.length ≤ d) (k) :
    phiR R k '' gcone R q = gcone (mutate k R) (k :: q)
```
Proof of the last item: `phiR R k` is linear on each half-space `x_k ≥ 0` and `x_k ≤ 0`. Row `k` of
`gmat R q` is sign-coherent (P1), so the cone lies in one half-space. On the generators the map is
`gvec_transition` (M4, graded). Numerics: an integer check of the generator images (Phase I already
checked `gvec_transition`), plus random real points of the cone.

**P3 `FK/SupportIface.lean` — the interface (300–500 lines).**
```lean
structure Wall (n : ℕ) where
  normal : Vec n
  normal_ne : normal ≠ 0
  normal_sc : (∀ i, 0 ≤ normal i) ∨ (∀ i, normal i ≤ 0)        -- [Nak-II, Prop 3.1(a)]
  supp : Set (Fin n → ℝ)
  supp_sub : supp ⊆ {x | ∑ i, (normal i : ℝ) * x i = 0}
  supp_convex : Convex ℝ supp
  supp_closed : IsClosed supp
def Wall.UnionSupp (W : Set (Wall n)) : Set (Fin n → ℝ) := ⋃ w ∈ W, w.supp
/-- The support of the cluster scattering diagram, as used in [Nak-II, §3]. -/
structure SupportSystem (n : ℕ) where
  walls : Mat n → Set (Wall n)
  countable : ∀ R, (walls R).Countable
  coord : ∀ R, IsSkew R → R.det ≠ 0 → ∀ i, {x | x i = 0} ⊆ Wall.UnionSupp (walls R)   -- Prop 3.1(b)
  mut : ∀ R, IsSkew R → R.det ≠ 0 → ∀ k,
    phiR R k '' Wall.UnionSupp (walls R) = Wall.UnionSupp (walls (mutate k R))         -- Prop 3.2
def IsChamber (S : Set (Fin n → ℝ)) (U : Set (Fin n → ℝ)) : Prop :=
  U.Nonempty ∧ IsOpen U ∧ IsPreconnected U ∧ Disjoint U S ∧ frontier U ⊆ S
/-- A relatively open piece of a hyperplane `H` covered by countably many walls lies in the
hyperplane of one of them (measure zero of proper affine subspaces). -/
lemma exists_wall_normal_of_cover (hW : W.Countable) (U : Set (Fin n → ℝ)) (hU : U ⊆ H)
    (hUo : relatively open, nonempty in the hyperplane H = c^⊥) (hcov : U ⊆ Wall.UnionSupp W) :
    ∃ w ∈ W, ∃ r : ℚ, r ≠ 0 ∧ toR w.normal = (r : ℝ) • toR c
```
Mathlib: `MeasureTheory.Measure.addHaar_affineSubspace` (proper affine subspaces have measure zero), or
the Baire category theorem. Prop 3.1(c) (the open orthant is a chamber) is derived, not assumed.

**P4 `FK/SCFromSupport.lean` — [Nak-II, Thm 3.3] (450–700 lines; needs P1–P3).**
```lean
theorem chamber_gcone (S : SupportSystem n) (hR : IsSkew R) (hdet : R.det ≠ 0) (q) :
    IsChamber (Wall.UnionSupp (S.walls R)) (interior (gcone R q))           -- (b)(i)
theorem rootSC_of_supportSystem (S : SupportSystem n) (hR : IsSkew R) (hdet : R.det ≠ 0) :
    RootSC R                                                                  -- (b)(iii)
```
The induction is [Nak-II]'s order `(a)_d ⇒ (b)_d ⇒ (c)_d ⇒ (a)_{d+1}`. At step `(b)_{d+1}`:
* `phiR` is a homeomorphism that maps the support onto the support (`S.mut`), so it maps chambers
  to chambers;
* the facet `i` of the chamber is covered by walls, so `exists_wall_normal_of_cover` makes the
  c-vector a wall normal, and therefore sign-coherent.

Since `det` is preserved up to sign by mutation (`mutate k R = Eᵀ R E` with `E` unimodular, NZ
algebra), every root in the class is nonsingular. Numerics: none beyond N0–N3. This milestone is
real analysis on top of P1–P3.

**P5 `FK/PrincipalExt.lean` — singular roots (150–300 lines).**
```lean
def prinExt (R : Mat n) : Mat (n + n) := Matrix.fromBlocks R (-1) 1 0  -- reindexed by finSumFinEquiv
theorem prinExt_det : (prinExt R).det = 1 ∨ (prinExt R).det = -1
theorem prinExt_skew (hR : IsSkew R) : IsSkew (prinExt R)
theorem seedOf_prinExt_C (q : List (Fin n)) (i j : Fin n) :
    (seedOf (prinExt R) (q.map (Fin.castAdd n))).C (Fin.castAdd n i) (Fin.castAdd n j) = (seedOf R q).C i j ∧
    (seedOf (prinExt R) (q.map (Fin.castAdd n))).C (Fin.natAdd n i) (Fin.castAdd n j) = 0
theorem rootSC_of_isSkew_of_supportSystem (S : ∀ m, SupportSystem m) (hR : IsSkew R) : RootSC R
```
Columns `j < n` of the extended `C` are `(c_j; 0)` (check N4), so `RootSC (prinExt R)` gives
`RootSC R`. This is the elementary content of [Nak-II, Thm 3.4, (2.39)].

**Gate G1 (end of Stage A, about 1.6–2.6k lines).** Everything builds, with
`(∀ m, SupportSystem m) → ∀ R skew, RootSC R` axiom-free, and `scMutAcyclic` follows from it. Stop if
P1–P5 take more than 8 milestones or need more than 4k lines: the Stage B estimates would then be too
optimistic as well.

### 4.3 Stage B — the cluster scattering diagram (`SD/`), following [Nak-III]

Work packages. Each is split into one-agent milestones of 300–700 lines. Section numbers are those
of [Nak-III] (checked in the arXiv v6 text).

| WP | Content ([Nak-III]) | Key statements | Lines | Milestones |
|---|---|---|---|---|
| B1 | §1.1 fixed data `Γ`, `N⁺`, degree, truncations `N⁺_{≤ℓ}` (finite) | finiteness of degree slices | 300–500 | 1 |
| B2 | §1.2–1.3 graded Lie algebra `g = ⊕ k X_n`, `[X_n, X_n′] = {n, n′} X_{n+n′}`; nilpotent truncations; the group `G_{≤ℓ}` realized faithfully by automorphisms of truncated algebras (y-representation, Props III.1.8–1.12), avoiding BCH; inverse limit `G`; parallel subgroups | `G` a group, `G_n^∥` abelian | 1.5–3k | 3–5 |
| B3 | §1.4–1.6 dilogarithm elements `Ψ[n]`, pentagon relation (Props III.1.13, 1.14, 1.24), normalization (§1.5, Prop III.1.23) | pentagon identity | 0.8–1.5k | 2–3 |
| B4 | §2.1, §2.3 walls, scattering diagrams (finitely many walls mod `ℓ`), general points dense (Lemma III.2.9), wall elements at general points, decomposition of `G` at a general point (Lemma III.2.15, Prop III.2.16) | `g_z(D)` well defined | 1.2–2.4k | 3–4 |
| B5 | §2.4–2.5 consistency, equivalence (Lemmas III.2.11, 2.14), **Thm III.2.20** (KS: consistent diagrams ↔ elements of `G`), minimal support (Prop III.2.25) | KS existence/uniqueness | 1.5–3k | 3–5 |
| B6 | §3.1–3.4 parallel parametrization (**Thm III.3.5**), incoming/outgoing walls (Lemma III.3.8), **Thms III.3.10, 3.12** (CSD), constancy on `e_i^⊥` (§3.4), **Prop III.3.19** = interface fields (a), (b) | `D_s` exists; `e_i^⊥ ⊆ Supp`; positive normals | 1.5–3k | 3–5 |
| B7 | §4 principal extension, x-representation, faithfulness of wall elements (Prop III.4.7, Lemma III.4.8) | faithful representation | 0.5–1k | 1–2 |
| B8 | §5.1–5.3 positive realization (Prop III.5.1, Ordering Lemma III.5.4, Algorithm 5.7 with termination Lemma III.5.10 in rank 2), **Construction III.5.14, Thm III.5.17** (admissible loops at joints), **Prop III.5.18** | the CSD with positive wall elements | 2–4k | 4–6 |
| B9 | §6.1–6.4 seed mutation and CSD mutation (Def III.6.7), extended structure group and diagrams (§6.2–6.3), Lemmas III.6.18–6.20, **Thm III.6.9**, Cor III.6.21 | `T_k(D_s) ≅ D_{μ_k s}` | 2–4k | 4–6 |
| B10 | §6.6 chambers / G-fan, [Nak-II, Prop 3.2]; build `SupportSystem`; `FK/Phase2.lean` (§1 targets); the swap (`BLUEPRINT.md` §6(A)) | `rootSC_of_isSkew`, `scMutAcyclic` | 0.5–1k | 1–2 |

Stage B total: 12–25k lines, 25–43 milestones.

**Numerical testing in Stage B (before proving).** Write a small truncated-CSD calculator in Python,
reimplemented from [Nak-III]'s text and *not* from its Appendix A source code. Use it to check:
* rank-2 consistent diagrams: the finite types `(1,1)`, `(1,2)`, `(1,3)` give the pentagon, and the
  `(2,2)` Kronecker case gives the known central wall;
* for B6/B10, on rank 3, that the walls up to degree `ℓ` contain the facets of the G-cones with the
  c-vectors of `check_phase2.py` as normals;
* for B9, the mutation formula on truncations.

**Gates in Stage B.**
* G2 after B5: consistency and KS formalized within 1.5× the upper estimate, otherwise stop.
* G3 after B6: the interface fields (a) and (b) are proved for nonsingular `B`.
* G4 after B8: if Construction III.5.14 / Thm III.5.17 overrun 2×, look at GHKK's original proof of
  Thm 1.24 (Appendix C) as an alternative before continuing.

### 4.4 Dependency graph

```
Phase I M1–M4 ─▶ P1 ─▶ P2 ─▶ P4 ─▶ P5 ─▶ G1 ─────────────────────────────▶ B10 ─▶ swap
                         P3 ─┘                                            ▲
B1 ─▶ B2 ─▶ B3 ─▶ B4 ─▶ B5 ─▶ B6 ─▶ B7 ─▶ B8 ─▶ B9 ─────────────────────────┘
```
Stage B does not depend on Stage A until B10, so the two can run in parallel within the two-agent
limit.

---

## 5. Overall estimate

| Item | Lines | Milestones |
|---|---|---|
| Phase I remainder (M5–M7, `BLUEPRINT.md`) | 1–1.5k | 3–4 |
| Stage A (P1–P5) | 1.6–2.6k | 5–7 |
| Stage B (B1–B10) | 12–25k | 25–43 |
| **Phase II total** | **14–28k, best guess about 20k** | **30–50** |

No cheaper literature route exists (§3). The recommended route is not cheaper than the earlier
"≥ 15–20k" estimate, but it is the best-documented one: [Nak-III] is a self-contained,
proof-complete text written for this purpose. It also has the cleanest cut point: Stage A reduces
everything to three properties of a set of walls.

---

## 6. Option Z (outside the brief): the FK axiom from `clusterModel_exists` plus one [DK] field

Recorded because it changes the cost–benefit of Phase II. It is axiom trading, not removal: an
existing axiom gets an extra field, and `ClusterCat.lean` must be edited (user approval needed).

* **The field** ([DK, §2.4], same paper as the existing `ind_mut`):
  ```lean
  ind_signCoherent : ∀ T, D.IsCT T → ∀ U, D.IsCT U → ∀ l,
    (∀ j, 0 ≤ ind T (U j) l) ∨ (∀ j, ind T (U j) l ≤ 0)
  ```
* **The theorem** (for upper-labelled, connected, wild `B⁰`, the axiom's scope):
  `RootSC (mutateSeq ks B⁰)` for all `ks`.
  * Proof: route A, steps 1–2 of §3, inside the model. Use `ctOf`, the round
    `foldl_srcRound_P` as in `ClusterIndex.lean`, `quiv_mut` and `ind_self`. The identity "rows evolve
    by `dkPhi (−B_q)`" is check N1, and `quiv (ctOf ks) = −mutateSeq ks B⁰` by `quiv_proj` and
    `quiv_mut` along the source round.
  * The `−B⁰` class comes from the model for the order-reversed relabelling of `−B⁰`, plus
    relabelling invariance of `RootSC`.
  * About 300–600 lines.
* **Effect.** With Phase I M1–M4, `backFrom_neg_round` holds for the wild connected `B⁰` that the
  consumers use. The FK axiom disappears; `clusterModel_exists` gains one field. The axiom list of
  the sign-test theorems shrinks from two to one, and no reported theorem changes status. Compare
  `BLUEPRINT.md` §6(B), which swaps FK for `SCMutAcyclic` and also leaves two axioms.

---

## 7. Go / no-go

**Facts to weigh**
1. Phase II costs about 20k lines (14–28k), 30–50 milestones.
2. It removes `fuKeller_gvec_mutation`. Every consumer of it also uses `clusterModel_exists`
   (`AXIOMS.md`, "The axioms left are …"; `README.md` rows of `select_*'` and `chain`). So no
   reported theorem becomes axiom-free unless `clusterModel_exists` is removed as well. Route B does
   nothing toward that; route A would do much of it, at 25–45k lines and research-level risk.
3. Option Z removes the FK axiom for about 0.5k lines by strengthening `clusterModel_exists` with a
   statement from a paper already cited for it.

**Recommendation**
* If the aim is a smaller trusted base on the sign-test path at low cost: **no-go for Phase II**.
  Do Option Z, or `BLUEPRINT.md` §6(B).
* If the user wants the axiom proved from the literature regardless (the stated choice):
  * **go for Stage A** (5–7 milestones);
  * **decide again at G1** before committing to Stage B;
  * stop rules inside Stage B are G2–G4. A work package overrunning its upper estimate by 2×
    triggers a re-scope.
* Route A should be chosen over B only if removing `clusterModel_exists` becomes a goal. Even then,
  first scope the construction of `C_Q` as a triangulated category on its own. That is where the
  route lives or dies, and I have no source that does it without dg methods.

**Main risks (route B)**
1. Formalizing consistency of scattering diagrams. Prefer the general-point algebra of [Nak-III,
   §2.3] to path-ordered products.
2. The positive-realization construction (joints, admissible loops, termination of the Ordering
   Algorithm).
3. Inverse-limit bookkeeping over the truncations, everywhere.
4. Stage A's real-analysis step (`exists_wall_normal_of_cover`, chambers mapped to chambers).
5. Statement fidelity of the interface: whether [Nak-II, Props 3.1, 3.2] really suffice, including
   the closure and countability conventions. G1 tests exactly this.

---

## 8. Numerical checks (support only)

`phase2/check_phase2.py` (run `python3 -I check_phase2.py <seed> <cases>`) mirrors the Lean
definitions (`Seed.mutate`, `mutate`, `sgnCol`, `rowE`, the `gmat` recursion, `leftE`, `dkPhi`). It
uses random upper-labelled `B⁰` of rank 3 (75%) and rank 4, entries `0..3`, with roots
`mutateSeq ks (±B⁰)`, `|ks| ≤ 5` (about one third of them non-acyclic), `|q| ≤ 7`, and all `k`,
`l`. Seeds 1, 2 (400 cases each) and 3 (600 cases) gave **zero failures** of:
* **N0** column sign-coherence at the root (the target);
* **N1** row `i` of `(seedOf R (q++[l])).C` = `dkPhi (−(seedOf R q).B) l` (row `i` of
  `(seedOf R q).C`). This is unconditional; it is used in §2 and Option Z;
* **N2** `(seedOf R q).C = (gmat (−mutateSeq q R) q.reverse)ᵀ`: [Nak-II, (3.5)] in Lean conventions
  (P1);
* **N3** `gmat (mutate k R) (k :: q) = (leftE ε k R)ᵀ * gmat R q`, with `ε` the sign of row `k` of
  `gmat R q`, and that row sign-coherent: [Nak-II, (3.10)], `(b)(iv)` (P1, P2);
* **N4** principal extension `[[R, −I], [I, 0]]`: along mutable paths the `C`-matrix is
  `[[C(R,q), *], [0, *]]` and the top-left `B` block is `mutateSeq q R` (P5);
* **N5** `gMut (mutate k R) k (gMut R k g) = g` for random integer `g`, the integer form of
  `phiR_involutive` (P2).

(Final run: 1400 cases, 438 of them at non-acyclic roots, 4547 `(q, k)` checks each for N1, N3 and
N5.)

Phase I's numerics (`PROGRESS.md`, M1) already cover (1.12), (1.16), `gvec_transition` and (♠) at
non-acyclic roots.
