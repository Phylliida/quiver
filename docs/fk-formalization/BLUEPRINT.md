# Blueprint: removing the axiom `fuKeller_gvec_mutation`

Goal: replace `axiom fuKeller_gvec_mutation` (`lean/QuiverMutation/Axioms/FuKeller.lean`) by a theorem
with the same statement ([FK, Thm 6.3(e)] = [FZ IV, Conj 7.12] for acyclic `B⁰` with principal
coefficients, about the concrete `g`-vectors of `ClusterAlg.lean`). Scope (user, via the coordinator):
**Route A only**, i.e. formalize a literature proof; no search for ways around the axiom. Planning
journal: `blueprint-journal.md`.

Sources (all on hand in `docs/papers/`, arXiv numbering checked against the LaTeX counters):
[FZ IV] `fomin-zelevinsky-IV-math0602259/ca4.tex`; [NZ] `nakanishi-zelevinsky-1101.3736/main.tex`;
[FK] `fu-keller-0710.3152/FuKellerClusterCoeff.tex`; [DWZ II] `dwz-0904.0676/main.tex` (downloaded for
this blueprint); [Pl] `plamondon-1004.0830`; [ST] `speyer-thomas-1203.0277`.

---

## 0. Verdict (read this first)

1. **Use of the axiom.** It is used once, in `hasGVecAt_backFrom` (`FKChain.lean`), and only to prove
   `backFrom_neg_round`, a statement about integer matrices with no cluster algebra in it (§1).
2. **The cheapest literature proof** on top of the current Lean is the Nakanishi–Zelevinsky
   derivation: [NZ, Thm 1.2, Prop 1.4, Prop 4.2(v)], plus [FZ IV, Thm 3.7, Prop 3.9, Prop 7.8] for the
   concrete algebra. Fu–Keller's own proof (cluster characters, Euler characteristics of quiver
   Grassmannians), DWZ (quivers with potentials) and GHKK (scattering diagrams) are each one or more
   orders of magnitude more expensive.
3. **There is a gap the coordinator's brief does not mention.** Lean's sign-coherence
   (`cvec_signCoherent`, `ST.cvec_signCoherent'`) covers only the pattern **rooted at an
   upper-labelled acyclic `B⁰`**. NZ assume sign-coherence for the principal-coefficient pattern
   **rooted at every seed**. Here that means every seed of the mutation classes of `B⁰` and of `-B⁰`,
   and most of those seeds are not acyclic. This assumption cannot be avoided. Every formulation of
   Conj 7.12 for a pair `(t, μ_l t)` involves the pattern rooted at `t` (§2). The [ST]
   categorification is attached to the acyclic seed and does not re-root.
4. **Plan.**
   * **Phase I (M1–M6, about 2.2–3.0k lines, 6–9 sessions, no research risk):** prove the axiom's
     exact statement from the hypothesis `SCBoth B⁰` ("sign-coherence at every root of the classes
     of `B⁰` and `-B⁰`"). All of it is elementary: matrix recursions and field algebra. The four
     identities used have been checked numerically in Lean's exact conventions (§8).
   * **Phase II (prove `SCBoth B⁰` for acyclic `B⁰`):** every known proof is heavy: [DWZ II, Thm 1.7]
     with [FZ IV, Prop 5.6], [Pl], Nagao, GHKK, or Fu–Keller/Palu cluster characters. My estimate is
     at least 15–20k lines (§5). **Route A cannot remove the axiom without Phase II.**
5. **Decision point after Phase I (for the coordinator and user).**
   * (a) Swap `fuKeller_gvec_mutation` for a single axiom `SCMutAcyclic`: sign-coherence of
     `c`-vectors for every initial seed of an acyclic mutation class, [DWZ II, Thm 1.7] + [FZ IV,
     Prop 5.6]. The axiom count is unchanged, but the trusted statement becomes a famous,
     numerically testable statement about integer matrices instead of one about presentations in
     `ℚ(x, y)`.
   * (b) Commission Phase II with its own scoping blueprint.
   * (c) Outside this scope, as one line only: Route B, which the user excluded, is the remaining
     alternative if (a) and (b) are both rejected.
6. **First milestone to launch: M1** (§4).

---

## 1. What the axiom is used for (brief)

`#print axioms` (checked 2026-11-20): `backFrom_neg_round` uses `fuKeller_gvec_mutation`, and nothing
else in its own proof does. `gmat_neg_round`, `hasGVecAt_init_gmat`, `cvec_signCoherent` and
`leftEnd` use the standard axioms only. The chain is

```
fuKeller_gvec_mutation ─▶ hasGVecAt_backFrom ─▶ backFrom_neg_round   (FKChain.lean)
   ─▶ lemmaD_of_index / ClusterModel.lemmaD (ClusterIndex.lean) ─▶ tauShift, theoremB', select_*', perronNO', chain
```

The statement actually needed is combinatorial:

```lean
theorem backFrom_neg_round (hskew : IsSkew B0) (hup : UpperLabelled B0) (ks : List (Fin n)) (l : Fin n) :
    backFrom gMut (-B0) (srcRound n ++ ks) (simple l) = fun i => -gmat B0 ks i l
```

Since `gmat_neg_round` (proved) gives `gmat (-B0) (srcRound n ++ ks) = -gmat B0 ks`, this is the
case `R = -B⁰`, `p = srcRound n ++ ks` of

> **(♠)** `backFrom gMut R p (simple l) = fun i => gmat R p i l`: the backward tropical composition
> of `e_l` along `p` is the `l`-th column of the `G`-matrix. In literature terms this is
> [NZ, (1.13)] `(G_t^{B;t₀})ᵀ = C_{t₀}^{-B_t;t}`, read row by row.

(♠) is weaker than the axiom (no fraction field, no `HasGVecAt`). It saves the bridge milestones
M5–M6, but **not** the gap: its proof also needs sign-coherence at the non-acyclic roots along `p`
(§2). So a weaker literature statement does not change the plan's feasibility. It only allows the
cheaper swap (C) in §6.

---

## 2. Why sign-coherence at the acyclic root is not enough

The notation follows [NZ]: `C_t^{B;t₀}` and `G_t^{B;t₀}` are the C- and G-matrices of the
principal-coefficient pattern **rooted at** `t₀` (exchange matrix `B` there), evaluated at `t`. In
Lean, with `t` reached from the root by the list `q`, these are `(seedOf B q).C` and `gmat B q`.

* **FZ's own reduction.** [FZ IV, Prop 6.8] (unconditional) relates `g = g_{ℓ;t}^{B⁰;t₀}` and
  `g' = g_{ℓ;t}^{B¹;t₁}` through an integer `h'_k` defined by a tropical evaluation of
  `F^{B¹;t₁}_{ℓ;t}`. [FZ IV, Prop 6.9] gives `g_k = h_k - h'_k`. [FZ IV, Rem 7.13] then says that
  Conj 7.12 for cluster variables follows from Conj 6.10 (`h'_k = -[g_k]_+`, `h_k = min(0, g_k)`).
  For the axiom's pair `(t, μ_l t)`, `h_k` is a property of the F-polynomials of the pattern
  **rooted at `t`**.
* **NZ's proof of Conj 7.12** ([NZ, Prop 4.2(v)]) transposes and uses (1.13)
  `(G_t^{B;t₀})ᵀ = C_{t₀}^{B_tᵀ;t}`. That is a pattern rooted at the target seed `t`, and it needs
  sign-coherence there. (1.13) comes from (1.11) `(G_t^{B;t₀})ᵀ = (C_t^{B;t₀})^{-1}` (in Lean:
  `gmat_transpose_mul_cmat`, only at an upper-labelled root) and (1.12)
  `C_t^{B;t₀} = (C_{t₀}^{-B_t;t})^{-1}`. The proof of (1.12) in [NZ, §3] uses sign-coherence of
  `C^{B;t₀}`, `C^{μ_k B;t₁}` and `C^{-B_t;t}` for all `t`.
* **The consumer (♠)** for the path `t₀ → … → t_m`: the intermediate vectors are the `g`-vectors of
  `x_{l;t_m}` in the patterns rooted at the intermediate seeds `t_j`. These seeds are non-acyclic as
  soon as `p` leaves the source round.
* **Why sign-coherence at `t₀` does not bootstrap.** The left-end formula (Prop 1.4) only rewrites
  row `k`: `C^{(t₁)}_s = (J_k + [-ηB]_+^{k•}) C^{(t₀)}_s`. Sign-coherence at `t₁` says that this new
  row agrees in sign with each column. [NZ] prove the formula itself *using* sign-coherence at `t₁`
  (Case 1 of the proof of (II_{d+1})). `LeftEnd.lean` makes the same assumption (hypotheses `hsc1`
  and `hrow`). The row signs `η` also need row sign-coherence of `G` (FZ Conj 6.13), which is not in
  Lean either, even at the acyclic root.
* **A loose remark in [ST].** The introduction of [ST] (l. 100–105, 140–146) says that NZ deduce
  DWZ Conj 1.1–1.4 from sign-coherence. That holds for sign-coherence at *all* roots. [ST] prove it
  only at acyclic roots.

Numerics (§8) confirm all identities below at roots in both classes, including non-acyclic ones.
That supports the statements but proves nothing about which hypotheses a proof needs.

---

## 3. The proof to formalize (Route A = NZ + FZ IV)

### 3.1 Lean notation

| Math | Lean |
|---|---|
| root `t₀` with exchange matrix `R`; seed `t` reached by `q` | `seedOf R q` (`B` part `mutateSeq q R`) |
| `C_t^{R;t₀}`, `G_t^{R;t₀}` | `(seedOf R q).C`, `gmat R q` (NZ recursion with `sgnCol`) |
| `C_{t₀}^{-B_t;t}` (pattern rooted at `t` with `-B_t`, evaluated at `t₀`) | `oppC R q := (seedOf (-(mutateSeq q R)) q.reverse).C` (new) |
| `t₁ = μ_k t₀`, `C_t^{μ_k R;t₁}` (`t` reached from `t₁` by `k :: q`) | `(seedOf (mutate k R) (k :: q)).C` |
| `J_k + [-εR]_+^{k•}` | `leftE ε k R = 1 + rowE (-ε) k R` (`LeftEnd.lean`) |
| FK/FZ transformation | `gMut b l g` (`Axioms/FuKeller.lean`); copy `FK.gMut` (§4, M1) |
| backward composition | `backFrom` (`FKChain.lean`); copy `FK.backFrom` |
| cluster algebra, `g`-vectors [FZ IV, Def 7.9] | `clusOf`, `CSeed.yhat`, `HasGVecAt` (`ClusterAlg.lean`) |

### 3.2 Chain of statements

Here **RootSC R** means that every column of every `(seedOf R q).C` is sign-coherent, and
**SCBoth R** means `∀ ks, RootSC (mutateSeq ks R) ∧ RootSC (mutateSeq ks (-R))`. SCBoth is closed
under `R ↦ mutate k R` and `R ↦ -(mutateSeq q R)`. The first column of the table below gives the
milestone that proves each statement.

| # | Statement | Source | Needs | Status |
|---|---|---|---|---|
| S1 (M1) | at any skew root `R` with RootSC R: `C' = C F`, `G' = G Fᵀ`, `GᵀC = 1`, `B_q = CᵀRC`, `G B_q = R C`, `CoherentPath R q` | [NZ, Prop 1.3, (1.11)], [FZ IV, (6.14)] | RootSC R | proved in Lean for upper-labelled roots only (`gmat_transpose_mul_cmat`, `exchange_eq_cT_mul_mul_c`, `gmat_mul_B`); the proofs use sign-coherence only through `cvec_signCoherent`, so they copy over |
| S2 (M2, M3) | (1.12) `C(R,q) · oppC R q = 1` and (1.16) `C(μ_k R, k::q) = leftE ε k R · C(R,q)`, `ε = sgnCol (oppC R q) k` | [NZ, Thm 1.2, Prop 1.4], proof [NZ, §3] (simultaneous induction (I_d), (II_d), Cases 1–2) | SCBoth R | new; `LeftEnd.lean` is the source-vertex case of (1.16) with these hypotheses |
| S3 (M3) | (1.13) `(gmat R q)ᵀ = oppC R q`; row sign-coherence of `G` | [NZ, (1.13), Prop 4.2(iii)] = [FZ IV, Conj 6.13] | S1, S2 | new |
| S4 (M4) | Conj 7.12, G-form: `gmat (mutate k R) (k::q)` col `l` `= gMut R k (gmat R q col l)` | [NZ, Prop 4.2(v)] | S2, S3 | new (short) |
| S5 (M4) | (♠) and `backFrom_neg_round` under SCBoth | iterate S4 | S4 | new (short) |
| S6 (M5) | field endomorphisms `Φ_ks : x_i ↦ x_{i;ks}`, `y ↦ y`, and `T_ks = Φ_ks ∘ τ_{C_ks}` (`y_j ↦ y^{c_j}`); every cluster variable and exchange binomial is nonzero (no hypotheses) | birationality of mutation | — | new |
| S7 (M6) | `ŷ` mutate by the `y`-rule in the field; `T_ks` maps the pattern rooted at `(B_ks; I)` to the `B⁰`-pattern from `ks`: `x ↦ x·y^h`, `ŷ ↦ ŷ` (separation of additions) | [FZ IV, Prop 3.9, Thm 3.7] | S6 | new |
| S8 (M6) | at the seed `ks`: `HasGVecAt (clusOf B⁰ ks) (x_{ℓ;ks'}) g ↔ g = gmat B_ks (ks.reverse ++ ks')` col `ℓ` | [FZ IV, Cor 6.3, Prop 7.8, (eq:g-cluster-variable)] at root `ks` | S1 at `B_ks`, S6, S7, `hasGVecAt_init_gmat`, `hasGVecAt_init_unique` | new; the initial-seed case is proved |
| S9 (M6) | **the axiom's exact statement**, from `SCBoth B⁰` | [FK, Thm 6.3(e)] = S4 + S8 | S4, S8 | new |
| Gap (Phase II) | `SCBoth B⁰` for acyclic skew `B⁰` | [DWZ II, Thm 1.7] + [FZ IV, Prop 5.6]; [Pl]; Nagao; GHKK | — | **not in Lean; heavy** |

Remarks.
* S8 is where FK's single-algebra form (`g_t(z)` in `A_prin(B⁰)` for arbitrary `t`) is converted to
  the two-algebra form of FZ, NZ and DWZ (`g^{B_t;t}` in `A_prin(B_t)`). The seed `ks` of
  `A_prin(B⁰)` has extended matrix `(B_ks; C_ks)` with `C_ks` unimodular (S1). `T_ks` identifies
  `A_prin(B_ks)` with `A_prin(B⁰)` up to frozen monomials, and `HasGVecAt` absorbs them (`ymon h`).
* S9's proof: `z = x_{ℓ;ks'}`; S8 at `ks` gives `g = gmat B_ks (ks.reverse ++ ks')` col `ℓ`. S4 at root
  `B_ks` turns `gMut B_ks l g` into `gmat (mutate l B_ks) (l :: ks.reverse ++ ks')` col `ℓ`, which is
  the S8 value at `ks ++ [l]`, because `(ks ++ [l]).reverse = l :: ks.reverse` and
  `(clusOf B0 ks).s.B = mutateSeq ks B0`. The final theorem needs **only `SCBoth B⁰`**. `IsAcyclic`
  enters only through Phase II.

---

## 4. Milestones (Phase I)

Common rules for every milestone:
* New files in `lean/QuiverMutation/FK/`, namespace `QuiverMutation.FK`, so that `gMut`, `backFrom`
  and `leftEnd` do not clash.
* Build with `cd lean && PATH=~/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin:$PATH lake build
  QuiverMutation.FK.<Module>`.
* **Acceptance:**
  * builds with no warnings from `FK/`;
  * no `sorry`, `admit`, `native_decide` or `axiom`;
  * `#print axioms` on every listed theorem gives `[propext, Classical.choice, Quot.sound]`;
  * the import closure of every `FK/` module must not contain `QuiverMutation.Axioms.FuKeller`,
    `FKChain`, `ClusterIndex`, `ClusterCat` or any module downstream of them (check with
    `Environment.getModuleIdx?` as in the ST effort);
  * no existing file is edited before M7;
  * each milestone appends to `docs/fk-formalization/PROGRESS.md` (actual statements, deviations,
    notes for the next agent) and writes `M<k>-journal.md`.
* Allowed imports: `QuiverMutation.ClusterDegree`, `QuiverMutation.NegPattern`,
  `QuiverMutation.LeftEnd`, `QuiverMutation.GMat` and their dependencies. All of them are axiom-free
  (`NZ` imports `Axioms.Literature`, whose `speyerThomas` is now a theorem).
* Reuse from `LeftEnd.lean`: `leftE`, `leftInv_mul`, `leftInv_unique`, `rowG_of_col`, `col_of_rowG`,
  `sgnCol_of_col`, `mul_one_add_rowE_apply`. Reuse from `GMat.lean`: `one_add_rowE_sq`, `sgnCol_spec`,
  `gmat_append_singleton`. Reuse from `NZ.lean`: `mutate_C_eq_mul`, `mutate_eq_transpose_mul_mul`.
  Reuse from `NegPattern.lean`: `mutateSeq_neg`, `rowE_neg`, `gmat_neg_round`.

### M1 — roots, hypotheses and NZ basics at any root (`FK/Defs.lean`, `FK/RootNZ.lean`; 300–400 lines; 1 session)

```lean
namespace QuiverMutation.FK
def RootSC (R : Mat n) : Prop :=
  ∀ (q : List (Fin n)) (a : Fin n), (∀ i, 0 ≤ (seedOf R q).C i a) ∨ (∀ i, (seedOf R q).C i a ≤ 0)
def SCBoth (R : Mat n) : Prop := ∀ ks, RootSC (mutateSeq ks R) ∧ RootSC (mutateSeq ks (-R))
/-- The Phase II statement (the gap). -/
def SCMutAcyclic : Prop :=
  ∀ (m : ℕ) (B0 : Mat m), IsSkew B0 → IsAcyclic B0 → ∀ ks, RootSC (mutateSeq ks B0)
def gMut (b : Mat n) (l : Fin n) (g : Vec n) : Vec n := fun j =>      -- verbatim copy
  if j = l then -g l else g j + pos (b j l) * g l - b j l * min (g l) 0
def backFrom (φ : Mat n → Fin n → Vec n → Vec n) : Mat n → List (Fin n) → Vec n → Vec n  -- verbatim copy
def oppC (R : Mat n) (q : List (Fin n)) : Mat n := (seedOf (-(mutateSeq q R)) q.reverse).C

theorem SCBoth.rootSC (h : SCBoth R) : RootSC R
theorem SCBoth.mutate (h : SCBoth R) (k : Fin n) : SCBoth (mutate k R)
theorem SCBoth.neg (h : SCBoth R) : SCBoth (-R)
theorem SCBoth.negSeq (h : SCBoth R) (q : List (Fin n)) : SCBoth (-(mutateSeq q R))
theorem scBoth_of_scMutAcyclic (hSC : SCMutAcyclic) (hskew : IsSkew B0) (hacyc : IsAcyclic B0) : SCBoth B0
theorem rootSC_of_upperLabelled (hskew : IsSkew B0) (hup : UpperLabelled B0) : RootSC B0
theorem mutateSeq_append_reverse (R : Mat n) (q : List (Fin n)) : mutateSeq (q ++ q.reverse) R = R
theorem gmat_transpose_mul_cmat' (hR : IsSkew R) (hsc : RootSC R) (q) : (gmat R q)ᵀ * (seedOf R q).C = 1
theorem cmat_mul_gmat_transpose' (hR) (hsc) (q) : (seedOf R q).C * (gmat R q)ᵀ = 1
theorem exchange_eq' (hR) (hsc) (q) : (seedOf R q).B = (seedOf R q).Cᵀ * R * (seedOf R q).C
theorem gmat_mul_B' (hR) (hsc) (q) : gmat R q * (seedOf R q).B = R * (seedOf R q).C
theorem coherentPath' (hR) (hsc) (q) : CoherentPath R q
theorem cmat_det_isUnit (hR) (hsc) (q) : IsUnit (seedOf R q).C.det
```

Notes.
* The proofs are those of `GMat.lean`, `NZ.lean` and `NegPattern.gmat_mul_B`, with
  `cvec_signCoherent` replaced by `hsc`.
* `scBoth_of_scMutAcyclic` needs `IsAcyclic (-B0)` from `IsAcyclic B0`: relabel by `σ` followed by
  the order reversal. The existing `isAcyclic_neg` assumes `UpperLabelled`.
* `mutate_mutate` is unconditional, so `mutateSeq_append_reverse` needs no skew-symmetry.
* Optional sanity check: for `n ≤ 2`, `SCBoth` holds by `rootSC_of_upperLabelled` and relabelling.

### M2 — the left-end step for arbitrary `k` (`FK/LeftEndGen.lean`; 350–450 lines; 1 session; needs M1)

M2 generalizes the algebra of `LeftEnd.lean` by dropping `hk : ∀ j, 0 ≤ B k j`. The targets are the
step lemmas used by the induction in M3:

```lean
lemma leftE_mul_apply' (hkk : R k k = 0) (hε : ε = 1 ∨ ε = -1) (X : Mat n) (i j : Fin n) :
    (leftE ε k R * X) i j =
      if i = k then -X k j + ∑ a, (if a = k then 0 else pos (-ε * R k a)) * X a j else X i j
/-- [NZ, (3.8)–(3.9)]: for `C * D = 1`, column `ℓ` of `C` has a nonzero entry off row `k` iff
column `k` of `D` has a nonzero entry off row `ℓ`. -/
lemma offRow_iff (h : C * D = 1) (k ℓ : Fin n) : (∃ i, i ≠ k ∧ C i ℓ ≠ 0) ↔ (∃ i, i ≠ ℓ ∧ D i k ≠ 0)
/-- Case 1: only row `k` changes, so the sign of a column with an off-`k` entry is kept. -/
lemma sgnCol_leftE_mul (hcohX : sign-coherent col ℓ of X) (hcohY : sign-coherent col ℓ of leftE ε k R * X)
    (hoff : ∃ i, i ≠ k ∧ X i ℓ ≠ 0) : sgnCol (leftE ε k R * X) ℓ = sgnCol X ℓ
/-- Case 2 ([NZ, (3.10)]; `leftE_flip` without the source hypothesis). -/
lemma leftE_flip' (hkk : R k k = 0) (hs : s = 1 ∨ s = -1) (hcol : ∀ i, C i ℓ = if i = k then s else 0)
    (hrowB : ∀ j, Bt ℓ j = s * ∑ a, R k a * C a j) (hℓℓ : Bt ℓ ℓ = 0) :
    leftE s k R * (C * (1 + rowE (-s) ℓ Bt)) = leftE (-s) k R * (C * (1 + rowE s ℓ Bt))
/-- `hrowB` from `G B_t = R C` and row `k` of `G` equal to `s e_ℓᵀ` ([NZ, (3.12)]). -/
lemma rowB_of_rowG (hGB : G * Bt = R * C) (hrow : ∀ j, G k j = if j = ℓ then s else 0) (hs) :
    ∀ j, Bt ℓ j = s * ∑ a, R k a * C a j
```

NZ's route to `leftE_flip'` is short. One expands
`(J_k + [sR]^{k•}_+)(J_k + [-sR]^{k•}_+) = I + sR^{k•}` ((2.2) `b+identity`) and reduces to
`R^{k•} C = C B_t^{ℓ•}`, which is `hrowB`. This is easier than the entrywise proof in `LeftEnd.lean`.

### M3 — NZ duality by simultaneous induction (`FK/Duality.lean`; 400–600 lines; 1–2 sessions; needs M1, M2)

```lean
/-- **[NZ, Thm 1.2 (1.12) and Prop 1.4 (1.16)]**, proved as in [NZ, §3]. -/
theorem nz_duality {R : Mat n} (hR : IsSkew R) (hsc : SCBoth R) (q : List (Fin n)) :
    (seedOf R q).C * oppC R q = 1 ∧
    ∀ k, (seedOf (mutate k R) (k :: q)).C = leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C
/-- [NZ, (1.13)]. -/
theorem gmat_transpose_eq_oppC (hR) (hsc : SCBoth R) (q) : (gmat R q)ᵀ = oppC R q
/-- [FZ IV, Conj 6.13] = [NZ, Prop 4.2(iii)], with the sign used in (1.16). -/
theorem gmat_row_sign (hR) (hsc : SCBoth R) (q) (k : Fin n) : ∀ j, 0 ≤ sgnCol (oppC R q) k * gmat R q k j
```

Proof plan: strong induction on `q.length`, generalizing `R` over all `R` with `SCBoth R`.
* **Base `q = []`.** `oppC R [] = 1`. `(seedOf (mutate k R) [k]).C = 1 + rowE 1 k (mutate k R)`
  `= leftE 1 k R`, by `mutate_apply_k_left`.
* **(I_{d+1}) for `(R', k :: q)`.** Put `R := mutate k R'`, so `mutate k R = R'`. Then
  `oppC R' (k :: q) = oppC R q * (1 + rowE ε k (-R))`. This is the right-end step in the pattern
  rooted at `t` with `-B_t`: the matrix at `t₀` is `mutateSeq q.reverse (-B_t) = -R`, and the step
  uses sign-coherence of column `k` of `oppC R q` (RootSC of `-B_t`, from SCBoth). By `rowE_neg`,
  `1 + rowE ε k (-R) = leftE ε k R`. Then `C · oppC = E · C · oppC · E = E² = 1`.
* **(II_{d+1}) for `(R, k, q ++ [ℓ])`.** Use (II_d) at `(R, k, q)` and at the root `-B_t` with
  neighbour `ℓ` and path `q.reverse`. The latter gives `oppC R (q ++ [ℓ]) = (1 + rowE σ ℓ B_t) · oppC R q`
  with `σ = sgnCol C(R,q) ℓ`, because `oppC (-B_t) q.reverse = C(R, q)`. Add the right-end steps at
  the roots `R` and `mutate k R` (M1, S1). Then split on whether column `ℓ` of `C(R,q)` has an entry
  off row `k`.
  * Case 1: `sgnCol_leftE_mul` twice, `offRow_iff` with (I_d).
  * Case 2: `rowG_of_col`, `rowB_of_rowG`, `leftE_flip'`.
* **Corollaries.** `gmat_transpose_eq_oppC` is (1.12) plus `leftInv_unique` with
  `gmat_transpose_mul_cmat'`. `gmat_row_sign` holds because row `k` of `gmat` is column `k` of
  `oppC`, which is sign-coherent (`sgnCol_spec`).
* **Bookkeeping.** Lists may backtrack (`k, k`). None of the steps above uses geodesic paths.
  Columns of `C` are never zero, since `C` is invertible.

### M4 — Conj 7.12 for `G`-matrices, (♠), and the consumer (`FK/Transition.lean`; 200–300 lines; ≤ 1 session; needs M3)

```lean
theorem gmat_cons_mutate (hR) (hsc : SCBoth R) (k) (q) :
    gmat (mutate k R) (k :: q) = (leftE (sgnCol (oppC R q) k) k R)ᵀ * gmat R q
/-- **[FZ IV, Conj 7.12] for `G`-matrices** = [NZ, Prop 4.2(v)]. -/
theorem gvec_transition (hR) (hsc : SCBoth R) (k : Fin n) (q) (l : Fin n) :
    (fun i => gmat (mutate k R) (k :: q) i l) = gMut R k (fun i => gmat R q i l)
/-- (♠). -/
theorem backFrom_gMut_simple (hR) (hsc : SCBoth R) (p : List (Fin n)) (l : Fin n) :
    backFrom gMut R p (simple l) = fun i => gmat R p i l
theorem backFrom_neg_round_of_SC (hsc : SCBoth B0) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) (l : Fin n) :
    backFrom gMut (-B0) (srcRound n ++ ks) (simple l) = fun i => -gmat B0 ks i l
```

Proofs.
* `gmat_cons_mutate`: apply `leftInv_unique` to M1 at the root `mutate k R` and to
  `(Eᵀ G)ᵀ (E C) = Gᵀ E² C = 1`.
* `gvec_transition`: `(Eᵀ g)_i = g_i + pos(-ε R_ki) g_k = g_i + pos(ε R_ik) g_k` and
  `(Eᵀ g)_k = -g_k`. This equals `gMut R k g` because `ε g_k ≥ 0` (`gmat_row_sign`).
* `backFrom_gMut_simple`: induction on `p` (cons). Use the induction hypothesis at the root
  `mutate k R` (`SCBoth.mutate`) and `gvec_transition` at that root with
  `mutate k (mutate k R) = R`.
* `backFrom_neg_round_of_SC`: `SCBoth.neg` and `gmat_neg_round`.

After M4, swap (C) of §6 is available.

### M5 — transport endomorphisms of `ℚ(x, y)` (`FK/Transport.lean`; 400–550 lines; 1–1.5 sessions; needs only `ClusterAlg`)

```lean
noncomputable def exchPoly (B C : Mat n) (k : Fin n) : LPoly n      -- y^{[c_k]_+} x^{[b_k]_+} + y^{[-c_k]_+} x^{[-b_k]_+}
lemma exchPoly_ne_zero (B C : Mat n) (k : Fin n) : exchPoly B C k ≠ 0
noncomputable def exchSubst (B C : Mat n) (k : Fin n) : Amb n →+* Amb n    -- x_k ↦ E_k / x_k, others fixed
lemma exchSubst_xinit (i) : exchSubst B C k (xinit i) =
    if i = k then algebraMap _ _ (exchPoly B C k) / xinit k else xinit i
lemma exchSubst_ymon (h) : exchSubst B C k (ymon h) = ymon h
noncomputable def clusSubst (B0 : Mat n) (ks : List (Fin n)) : Amb n →+* Amb n
  -- clusSubst B0 (ks ++ [k]) = (clusSubst B0 ks).comp (exchSubst (seedOf B0 ks).B (seedOf B0 ks).C k)
theorem clusSubst_xinit (B0 ks i) : clusSubst B0 ks (xinit i) = (clusOf B0 ks).x i
theorem clusSubst_ymon (B0 ks h) : clusSubst B0 ks (ymon h) = ymon h
theorem clusOf_x_ne_zero (B0 : Mat n) (ks) (i) : (clusOf B0 ks).x i ≠ 0        -- no hypotheses
theorem clusOf_exch_ne_zero (B0 : Mat n) (ks) (k) : (clusOf B0 ks).exch k ≠ 0  -- no hypotheses
noncomputable def coefSubst (M : Mat n) (hM : IsUnit M.det) : Amb n →+* Amb n   -- y^h ↦ y^{M h}, x fixed
noncomputable def transp (B0 : Mat n) (ks) (hC : IsUnit (seedOf B0 ks).C.det) : Amb n →+* Amb n :=
  (clusSubst B0 ks).comp (coefSubst _ hC)
theorem transp_xinit : transp B0 ks hC (xinit i) = (clusOf B0 ks).x i
theorem transp_ymon : transp B0 ks hC (ymon h) = ymon ((seedOf B0 ks).C *ᵥ h)
theorem transp_yhat_init : transp B0 ks hC ((clusOf (mutateSeq ks B0) []).yhat j) = (clusOf B0 ks).yhat j
```

Construction of `exchSubst`. Let `E = exchPoly B C k`, which does not involve `x_k`. Define
`σ₀ : LPoly → Localization.Away E` by `AddMonoidAlgebra.lift`: `x^a y^h ↦ (E/x_k)^{a_k} ∏_{i≠k} x_i^{a_i} y^h`.
Monomials go to units, because `E` is invertible in the localization.
* `σ₀ E = E`, so `σ₀` extends to `σ : Localization.Away E → Localization.Away E`
  (`IsLocalization.Away.lift`).
* `σ ∘ σ = id`, checked on generators: `x_k ↦ E/x_k ↦ E/(E/x_k) = x_k`. So `σ` is bijective.
* Hence `LPoly → Localization.Away E → Amb` is injective, and `IsFractionRing.lift` gives
  `Amb →+* Amb`.

Facts used:
* `LPoly n` is a domain. `exchPoly ≠ 0` because it is a sum of two monomials with coefficient `1`
  over `ℚ`, or twice one monomial.
* `coefSubst` is injective on `LPoly` because `(a, h) ↦ (a, M h)` is injective on `ℤⁿ × ℤⁿ`
  (`Finsupp.mapDomain_injective`).
* Ring homomorphisms out of a field are injective. This gives `clusOf_x_ne_zero` and
  `clusOf_exch_ne_zero` for free, and makes `CSeed.mutate_mutate` unconditional for skew `B0`.

API probe: `AddMonoidAlgebra.lift`, `IsFractionRing.lift` and `IsLocalization.lift` exist in the
project's Mathlib (checked 2026-11-20).

### M6 — separation of additions, `g`-vectors at any seed, and the theorem (`FK/Separation.lean`, `FK/Main.lean`; 500–700 lines; 1–2 sessions; needs M1, M4, M5)

```lean
theorem exch_eq_yhat (t : CSeed n) (k) (hx : ∀ i, t.x i ≠ 0) :
    t.exch k = ymon (fun j => pos (-t.s.C j k)) * (∏ i, t.x i ^ pos (-t.s.B i k)) * (1 + t.yhat k)
/-- [FZ IV, Prop 3.9] in the field. -/
theorem yhat_mutate (t : CSeed n) (k) (hB : IsSkew t.s.B) (hx : ∀ i, t.x i ≠ 0) (hex : t.exch k ≠ 0) (j) :
    (t.mutate k).yhat j = if j = k then (t.yhat k)⁻¹
      else t.yhat j * t.yhat k ^ pos (t.s.B k j) * (1 + t.yhat k) ^ (-t.s.B k j)
/-- [FZ IV, Thm 3.7] for the seed `ks`. -/
theorem transp_clusOf (hskew : IsSkew B0) (hC) (q : List (Fin n)) :
    (∀ i, ∃ h : Vec n, transp B0 ks hC ((clusOf (mutateSeq ks B0) q).x i) = (clusOf B0 (ks ++ q)).x i * ymon h) ∧
    ∀ j, transp B0 ks hC ((clusOf (mutateSeq ks B0) q).yhat j) = (clusOf B0 (ks ++ q)).yhat j
theorem hasGVecAt_transp_iff (hC) (hCinv : ∃ M : Mat n, (seedOf B0 ks).C * M = 1) (z' : Amb n) (h g : Vec n) :
    HasGVecAt (clusOf B0 ks) (transp B0 ks hC z' * ymon h) g ↔ HasGVecAt (clusOf (mutateSeq ks B0) []) z' g
theorem clusOf_append_reverse (hskew : IsSkew B0) (ks ks' : List (Fin n)) :
    clusOf B0 (ks ++ ks.reverse ++ ks') = clusOf B0 ks'
/-- [FZ IV, Cor 6.3 + Prop 7.8] at the seed `ks`: `g_{ks}(x_{ℓ;ks'}) = g^{B_ks; ks}_{ℓ; ks'}`. -/
theorem hasGVecAt_clusterVar_iff (hskew) (hsc0 : RootSC B0) (hsct : RootSC (mutateSeq ks B0))
    (ks' : List (Fin n)) (ℓ : Fin n) (g : Vec n) :
    HasGVecAt (clusOf B0 ks) ((clusOf B0 ks').x ℓ) g ↔
      g = fun i => gmat (mutateSeq ks B0) (ks.reverse ++ ks') i ℓ
/-- **[FK, Thm 6.3(e)]**, exact statement of the axiom, from sign-coherence at all roots. -/
theorem fuKeller_gvec_mutation_of_SC {n : ℕ} (B0 : Mat n) (hsc : SCBoth B0) (hskew : IsSkew B0)
    (ks : List (Fin n)) (l : Fin n) (z : Amb n) (hz : IsClusterVar B0 z) (g : Vec n)
    (hg : HasGVecAt (clusOf B0 ks) z g) :
    HasGVecAt (clusOf B0 (ks ++ [l])) z (gMut (clusOf B0 ks).s.B l g)
```

Proofs.
* **`transp_clusOf`.** Induction on `q`. Carry `x ↦ x·ymon h` and `ŷ ↦ ŷ`. The base case is M5. In
  the step, the two patterns have the same `B` parts (`mutateSeq_append`).
  * `ŷ` is preserved because both sides mutate by `yhat_mutate` and `transp` is a ring homomorphism.
  * For `x'_k`: `transp(x'^{(t)}_k) = transp(exch^{(t)}) / transp(x^{(t)}_k)`, rewritten with
    `exch_eq_yhat` on both sides. The ratio with `x'_k` is `ymon(...)`.
  * No sign-coherence is needed here: nonvanishing comes from M5.
* **`hasGVecAt_clusterVar_iff`.**
  * `⇐`: `hasGVecAt_init_gmat` at the root `B_ks`, with `coherentPath'`, transported by
    `transp_clusOf` and `clusOf_append_reverse`.
  * `⇒`: transport both presentations to the initial seed of `B_ks` and apply
    `hasGVecAt_init_unique`.
  * `C_ks⁻¹ = G_ksᵀ` (M1, at the root `B0`) absorbs the frozen monomial.
* **The final theorem.** As in §3.2, S9. It needs no `IsAcyclic`; the swap supplies `SCBoth B0`.

### M7 — the swap (≤ 0.5 session; edits existing files; see §6)

---

## 5. Phase II: sign-coherence at non-acyclic roots (the gap)

Target: `theorem scMutAcyclic : SCMutAcyclic`, or just `SCBoth B0` for acyclic skew `B0`. Rank `≤ 2`
is trivial, since every seed there is acyclic. Literature proofs:

| Route | What it needs | Estimate |
|---|---|---|
| [DWZ II, Thm 1.7] (Conj 1.1 = constant term `1`) + [FZ IV, Prop 5.6] | [DWZ I]: QPs over complete path algebras, right-equivalence, splitting theorem, mutation, nondegenerate potentials (DWZ I, Cor 7.4 needs an uncountable field; for acyclic classes an explicit argument would be needed). [DWZ II]: decorated representations, their mutation, `F_M` via Euler characteristics of quiver Grassmannians for the constant term. DWZ's proof of Conj 7.12 itself (via the `E`-invariant, §6 of [DWZ II]) avoids Euler characteristics but still needs all of the QP theory | ≥ 20k lines |
| GHKK (*Canonical bases for cluster algebras*, JAMS 2018, arXiv:1411.1394; theorem number not checked) | consistent scattering diagrams (Kontsevich–Soibelman), mutation invariance, chambers = seeds | ≥ 20k lines |
| Categorical, acyclic classes only ([FK], [DK], [Palu]; or τ-tilting: BMR, Adachi–Iyama–Reiten, Treffinger/Fu) | a concrete triangulated `D^b(mod kQ)` and cluster category (the project has only the axiomatic `DerivedModel`/`ClusterModel`), then either cluster characters (Euler characteristics) or cluster-tilted algebras and `c`-vectors as brick dimension vectors | ≥ 20k lines |
| [Pl], Nagao | generalized cluster categories / Donaldson–Thomas theory | heavier |

Possible research spike, by analogy with the ST effort's M11. Look for an elementary proof that the
row-wise tropical evolution `Θ_{t→s}` keeps `[Θ(e_i)]_i` column sign-coherent, using the complete
[ST] description of `c`-vectors at the acyclic root (e.g. one re-rooting step `t₁ = μ_k t₀` at a
time). I expect low odds: an elementary proof of sign-coherence at arbitrary seeds of mutation-acyclic
quivers would itself be a new result, as far as I know. Each step beyond distance 1 leaves the
territory of the [ST] description. **Recommendation:** do not start Phase II without a separate
scoping blueprint and the user's go-ahead.

---

## 6. The final swap: what changes

Three options; the coordinator chooses.

* **(A) Full removal** (needs Phase II's `scMutAcyclic`). In `Axioms/FuKeller.lean`, replace
  `axiom fuKeller_gvec_mutation` by
  `theorem fuKeller_gvec_mutation … := FK.fuKeller_gvec_mutation_of_SC B0 (FK.scBoth_of_scMutAcyclic scMutAcyclic hskew hacyc) hskew …`.
  * The statement stays the same. Keep the file path, as was done for `speyerThomas` in
    `Literature.lean`.
  * `gMut` stays defined there. Prove `FK.gMut = gMut` by `rfl`, or move the definition into
    `FK/Defs.lean` and re-export it.
  * The file now imports `QuiverMutation.FK.Main`. There is no cycle, since no `FK/` module imports
    `FKChain` or `ClusterIndex`.
  * Add the `FK/` modules to `QuiverMutation.lean`.
  * Update `README.md` (results table: `theoremB'`, `tauShift`, `select_*'`, `perronNO'`, `chain`,
    `backFrom_neg_round` lose `fuKeller_gvec_mutation`), `AXIOMS.md` (strike the row, as for
    `speyerThomas`), `Tests/Axioms.lean`, and `docs/fk-formalization/PROGRESS.md`.
* **(B) Interim, after Phase I only** (adds an axiom; needs the user's approval). New file
  `Axioms/SignCoherence.lean` with
  `axiom cvec_signCoherent_mutationAcyclic : FK.SCMutAcyclic`. Source: [DWZ II, Thm 1.7] (Conj 1.1)
  with [FZ IV, Prop 5.6] ((i) ⇔ (ii′)); also [Pl] and GHKK. `fuKeller_gvec_mutation` becomes a
  theorem as in (A). The number of axioms is unchanged (`clusterModel_exists` and the new one). The
  trusted statement shrinks from FK's statement about presentations in `ℚ(x, y)` to a purely
  combinatorial one.
* **(C) Consumer-level variant of (A) or (B)** (after M4; M5–M6 not needed):
  * delete `fuKeller_gvec_mutation` and `hasGVecAt_backFrom`;
  * prove `backFrom_neg_round` (unchanged statement) from `FK.backFrom_neg_round_of_SC`, with
    `FK.backFrom = backFrom` and `FK.gMut = gMut` by `rfl`;
  * `FKChain.lean` keeps `backFrom` and `backFrom_neg_round`.

  It saves about 2–3 sessions, but the literature theorem about the concrete cluster algebra is then
  no longer stated in Lean. I recommend doing M5–M6 anyway, unless time is short.

---

## 7. Risks

1. **(Blocker for removal) Phase II.** No light proof of sign-coherence at non-acyclic roots is
   known (§5). Phase I alone does not reduce the number of axioms.
2. **M3 bookkeeping.**
   * The induction is over roots in two mutation classes (`R` and `-B_t`), with list paths that may
     backtrack, and with `sgnCol` as a convention for the sign.
   * [NZ, §3] is two pages, but `LeftEnd.lean` (350 lines) shows that the source case alone is
     already fiddly.
   * Mitigation: M2 isolates the algebra. The orientation of every statement in §4 has been checked
     numerically (§8).
3. **M5 Mathlib plumbing**: localizations, `IsFractionRing.lift`, `zpow` under ring homomorphisms,
   coercions between `LPoly` and `Amb`.
4. **M6 algebra**: `yhat_mutate` ([FZ IV, Prop 3.9]) and `exch_eq_yhat` involve `zpow`
   manipulations with `pos` and `-pos` exponents. Follow `ClusterDegree.exch_div_rep`.
5. **Name clashes and import hygiene.** `gMut` and `backFrom` live in files that import the axiom.
   Hence the namespace `FK` and verbatim copies (§4, common rules).
6. **Statement fidelity.** S8 and S9 are FK's single-algebra form. Keep the swap's statement
   byte-identical to the axiom.

---

## 8. Numerical checks (guidance only)

Script (Python, run with `python3 -I`): `seedOf`, `gmat` (with `sgnCol`), `gMut` and `backFrom`
exactly as in Lean. The test data are random upper-labelled `R` of rank 3–4 with entries `0..3`. For
each one: a random root `mutateSeq ks R` or `mutateSeq ks (-R)` with `|ks| ≤ 5`, which is often
non-acyclic, a random `q` with `|q| ≤ 7`, and every `k` and `l`. Over 1600 cases (seeds 1 and 2),
there were zero failures of:
* sign-coherence at the root;
* (1.12) `C(R,q) · oppC R q = 1`;
* (1.16) `C(mutate k R, k::q) = leftE ε k R · C(R,q)` with `ε = sgnCol (oppC R q) k`;
* row sign-coherence of `gmat R q`, with sign `ε`;
* `gvec_transition`;
* (♠).

The script, which can be rerun by later agents, is in the session scratchpad. Its core:

```python
def seedmut(k,B,C):  # Seed.mutate
    n=len(B); return mutate(k,B), [[(-C[i][j] if j==k else C[i][j]+pos(C[i][k])*pos(B[k][j])-pos(-C[i][k])*pos(-B[k][j])) for j in range(n)] for i in range(n)]
def gmat(R,q):       # G' = G (1 + rowE (sgnCol C k) k B)^T
    B,C,G=R,I(n),I(n)
    for k in q: G=G@T(I+rowE(sgnCol(C,k),k,B)); B,C=seedmut(k,B,C)
    return G
# checks: C(R,q)@C(-B_t,q[::-1]) == I ;  C(mutate(k,R),[k]+q) == (I+rowE(-eps,k,R))@C(R,q), eps = sgnCol(oppC,k)
#         col(gmat(mutate(k,R),[k]+q),l) == gMut(R,k,col(gmat(R,q),l)) ;  backFrom(gMut,R,q,e_l) == col(gmat(R,q),l)
```

---

## 9. Errata noticed (documentation only; not fixed here)

* In the arXiv version of [FZ IV] (theorem counter shared by all environments), the `g`-vector
  definition is **Def 7.9**. Prop 7.8 is uniqueness, Conj 7.10 is the basis conjecture, and Rem 7.13
  is "7.12 follows from 6.10 and 6.13". `ClusterAlg.lean`, `README.md` and `AXIOMS.md` cite
  "Def 7.10". [FK, Thm 6.3(d)] and [DWZ II] cite Conj 7.10 for the basis statement, consistent with
  Def 7.9.
* The `AXIOMS.md` row for `fuKeller_gvec_mutation` describes [FK, Thm 6.3(e)] correctly as the
  single-algebra statement. [FZ IV, Conj 7.12], [NZ, Prop 4.2(v)] and [DWZ II, Conj 1.6] are the
  two-algebra statement (`g^{B;t₀}` vs `g^{B';t₁}`). The bridge between them is S8 and is not
  trivial: it is [FZ IV, Thm 3.7 + Prop 7.8].
