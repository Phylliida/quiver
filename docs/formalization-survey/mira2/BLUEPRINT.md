# MIRA2 blueprint: a PA-independent family of mutation-equivalent quiver pairs

Agent MIRA2, 2026-12-07/08. Lean directory `lean/QuiverMutation/PAIndep/`, journal `agents/MIRA2.md`.

**Sources (cited; no code copied).** Mira-Cult/math, `turing-machines/pa-independent-beepers/` (Stair26; Lean
4.33.1, no Mathlib, no licence). The user's rule: we follow their *proof skeleton* and write all code ourselves.
Their skeleton has two independent halves:
* **PA half** (`Spec.lean`, `CutElim/{InfForm,InfProof,PAEmbed,Bounding,OrdinalProps}.lean`, `Ordinal.lean`,
  `PAOrdinalAnalysis.lean`, about 5.5k lines): Hilbert-calculus PA, ordinals below ε₀ in Cantor normal form, the
  fast-growing hierarchy `F_α`, a Buchholz-style normed infinitary Tait calculus, cut elimination below ε₀, and
  Σ₁-witness bounding: `PA ⊢ ∀x ∃y φ` (φ Σ₁) ⇒ `∃ α < ε₀, ∀ n, ∃ y ≤ F_α(max n 1), φ(n, y)`.
  Background: W. Buchholz and S. Wainer, *Provably computable functions and the fast growing hierarchy* (1987);
  H. Schwichtenberg and S. Wainer, *Proofs and Computations* (2012), ch. 4.
* **Stair26 half** (`Machine26Stair/*`, `Worm/*`, `Stair26/*`, `WormEngine`, `EngineMain`, `Main`,
  bridges; about 18.6k lines): the 26-state machine beeps forever, and its beep times eventually dominate every
  `F_α`, α < ε₀ ("quiet intervals"). Credited sources: A. Kapila, *The 51-state beeper* (hexagon:2611.00281,
  worm architecture and Hardy bound); L. Beklemishev, *The worm principle*; Buchholz–Wainer.
* Their libraries `pa-logic`, `l2-logic`, `buchholz-ordinals` serve the Buchholz-hydra beeper and are **not needed**.

## STATUS (2026-12-08): milestones (1)–(3) DONE

`lean/QuiverMutation/PAIndep/` has 16 files and 4,266 lines. Build with
`lake build QuiverMutation.PAIndep.CheckAxioms`. Every headline theorem depends only on
[propext, Classical.choice, Quot.sound].

* **Family (Hardy instance, `Main.lean`).** `Q n = tangB0`, `Q' n = tangQuiver c★ n`, where `c★ = cStar hardySource`
  is the **guarded wrapper**. On input `n` it runs the Hardy iteration from `(τ_{n+1}, n)` and halts when the
  iteration reaches 0. Before each step `t` it checks whether a mutation word of length ≤ t connects its own
  pair, and loops forever if one does. The guard provably never fires, so extensionally c★ is "halt when the
  iteration ends". The family is `Computable` (`hardy_family_computable`). c★ comes from
  `Nat.Partrec.Code.fixed_point₂` (an existence theorem), so it is a fixed but non-explicit code: the family is
  **not `#eval`-able**.
* `hardy_family_mutEquiv`: every pair is mutation equivalent. `hardy_family_skew`: all quivers are skew-symmetric.
* `hardy_independence`: there is a standard Σ₁ formula `Chk(x₀, x₁)` with these properties:
  - it defines "a mutation word of length ≤ x₁ connects `Q x₀` and `Q' x₀`";
  - `∀x₀ ∃x₁ Chk` is closed and true in ℕ;
  - PA does not prove it, and PA does not prove its negation.
* `hardy_pa_independent` gives the same conclusion for **every** Σ₁ definition `Chk`.
* `hardy_pa_not_proves` (robust form): no standard Σ₁ `Φ` whose true instances give connecting words of length
  ≤ x₁ has `∀x₀ ∃x₁ Φ` provable in PA.
* The generic theorems (`Family.lean`) are stated for any `GrowthSource`, so Stair26 plugs in unchanged.
* The Σ₁ class is the standard one: bounded `∀x<t`, `∃x<t` with arbitrary terms, through the liftOrd-style
  `Lift.lean`. PA is first-order PA with `<` as a primitive governed by two axioms, which is a definitional,
  conservative extension of the usual language.
* Not done: the Stair26 source (separate milestone); the plain (unguarded) wrapper, which would need
  quantitative compiler soundness (§1.3); Σ₁-completeness, i.e. PA proving each true instance (optional).

## 1. The crux: why "compiler correctness in PA" is the wrong target, and what replaces it

Write `Φ(n)` for a Σ₁ formula "∃ s, s codes a mutation certificate for (Q_n, Q'_n)", so the family sentence is the
Π₂ sentence `∀n Φ(n)`.

1. **Per-component equivalences do not transfer.** Every `Φ(n)` and every "W_n halts" is a true Σ₁ sentence, so
   PA proves each one and each equivalence `Φ(n) ↔ Halt(W_n)` (Σ₁-completeness). That says nothing about
   `∀n Φ(n)`. A transfer needs the *uniform* implication `PA ⊢ ∀n (Φ(n) → Halt(W_n))`, which is the soundness half
   of the TM→quiver compiler proved *inside PA*.
2. **PA-internal compiler soundness is out of reach.** Our soundness proof runs StdTM → modular machine →
   Aanderaa–Cohen HNN presentation (Mathlib HNN extensions, Britton) → Tang's reduction (about 24k lines in
   `WordProblem/` and `Tang/`). Re-deriving it as Hilbert-calculus PA derivations would be a project far larger
   than this whole plan (more than 100k lines).
3. **What witness bounding actually needs.** If `PA ⊢ ∀n Φ(n)`, bounding gives certificates of code
   `≤ F_α(n)`. A contradiction needs a **lower bound on certificate length**: "a certificate for (Q_n, Q'_n) has
   length > T(n)", where T is the beep-time function that eventually beats every `F_α`. For the plain wrapper
   W_n ("halt at the (n+1)-th beep") this is a *quantitative* soundness theorem for the compiler: "a mutation word
   of length L between the instance quivers gives a halting run of length ≤ h(L)". Our AC/Tang proofs are
   qualitative (semantic HNN normal forms), and a quantitative version is research-level: an area lower bound
   for Aanderaa–Cohen groups, transported through Tang. This plan does **not** take that route.
4. **The way out: Kleene's recursion theorem.** It turns qualitative soundness into the needed lower bound at
   almost no cost. Our library already has everything:
   * `Tang.tangQuiver (c : Nat.Partrec.Code) (n : ℕ) : Mat tangN` (universal compiled quiver, fixed size),
     `Tang.tangQuiver_spec : (c.eval n).Dom ↔ MutEquiv tangB0 (tangQuiver c n)`,
     `Tang.tangQuiver_computable : Computable₂ tangQuiver` (`Tang/Main.lean`);
   * `KDesc.computablePred_within` (`KDesc/BusyBeaver.lean`): `MutEquivWithin L B₀ B` is decidable by a
     computable function of `(B, L)`;
   * Mathlib `Nat.Partrec.Code.fixed_point₂ : Partrec₂ f → ∃ c, eval c = f c`.

   **The guarded wrapper.** Let `stage n t : Bool` be "the (n+1)-th beep has happened by time t" (for any
   computable "growth source", §3). Define the partial function
   `f c n := search t = 0,1,2,…; at stage t: if MutEquivWithin t tangB0 (tangQuiver c n) then loop forever,
   else if stage n t then halt with 0`.
   It is `Partrec₂`, so a fixed point `c★` exists with `c★.eval = f c★`. Put `Q_n := tangB0` and
   `Q'_n := tangQuiver c★ n`. Then:
   * **Every pair is equivalent.** If the guard fired at some stage, then `MutEquiv`, so by `tangQuiver_spec`
     the program `c★` halts on n, yet it loops: a contradiction. So the guard never fires, `c★` halts on n at the
     first stage where `stage n t` holds, and `tangQuiver_spec` gives `MutEquiv (Q_n) (Q'_n)`.
   * **Lower bound.** Let `T(n)` be the least t with `stage n t`. If `MutEquivWithin L` with `L ≤ T(n)`, the
     search meets a stage `≤ L` at which the guard fires (the guard is tested first), which is impossible as above.
     Hence **every certificate has length > T(n)**.

   Extensionally `c★` is "halt at the (n+1)-th beep". The guard is provably inert, and its only job is to make
   the size bound provable. **This is the one deviation from the task statement** ("plain wrapper machines").
   The plain-wrapper version would need item 3's quantitative soundness, which this plan does not attempt.
   Caveat: `c★` comes from `fixed_point₂` (an `∃`), so it is a fixed but non-explicit code. The family is
   `Computable` in Mathlib's sense, but not `#eval`-able.

## 2. The arithmetized statement (faithfulness)

Our own first-order PA (§4.1). The certificate predicate is
`Cert n s :⇔ ∃ ks : List (Fin tangN), decode s = some ks ∧ ∃ π, mutateSeq ks Q_n = relabel π Q'_n`
(this is `MutEquiv`'s own witness format, so `MutEquiv Q_n Q'_n ↔ ∃ s, Cert n s`, and `Cert n s → ks.length ≤ s`
by Mathlib's `Encodable.length_le_encode`).

**Headline theorems (target):**
* `family_mutEquiv : ∀ n, MutEquiv (Q n) (Q' n)`, and `family_computable : Computable Q'` (`Q` is constant).
* `pa_not_proves (Chk) (hΣ : Sigma1 Chk) (hfv : freeVars ⊆ {0,1})
   (hdef : ∀ env, Chk.holds env ↔ Cert (env 0) (env 1)) :
   ¬ PA.Derives (∀x₀ ∃x₁ Chk) ∧ ¬ PA.Derives (¬ ∀x₀ ∃x₁ Chk)`.
  This covers **every** Σ₁ formalization of "s is a certificate for pair n". `hdef` is not an unproved
  hypothesis: it *defines* what a formalization is. Non-vacuity comes from the next theorem.
* `exists_sigma1_cert : ∃ Chk, Sigma1 Chk ∧ freeVars ⊆ {0,1} ∧ (∀ env, Chk.holds env ↔ Cert (env 0) (env 1))`,
  from a semantic representability theorem (§4.5). The combined unconditional statement is
  `∃ Chk, [Σ₁ definition of Cert] ∧ ¬PA ⊢ ∀∃Chk ∧ ¬PA ⊢ ¬∀∃Chk`.
* Negation: `¬∀x∃s Chk` is false, and PA is sound for ℕ, so PA does not prove it.

**Proof of `pa_not_proves`.** From `PA ⊢ ∀x∃s Chk`, bounding (§4.4) gives an α with `∀n ∃s ≤ F_α(max n 1),
Cert n s`. Then `MutEquivWithin (F_α(max n 1))`, so `T(n) < F_α(max n 1)` for all n. That contradicts growth
(§3): `∃ n, F_α(max n 1) ≤ T(n)`.

## 3. Growth sources (the only place Stair26 enters)

The main theorem is proved for an abstract **growth source**: a `Primrec₂` (or `Computable₂`) `stage : ℕ → ℕ → Bool`,
monotone in t, with `∀n ∃t stage n t`, and with `∀ α < ε₀, ∃ n, F_α(max n 1) ≤ T(n)`.

* **Source F (cheap, planned first).** Hardy iteration on our own CNF ordinals. The step is
  `(α, x) ↦ (α−1, x+1)` for a successor α and `(α[x], x)` for a limit α. Then
  `stage n t := (step^[t] (τ_{n+1}, n)).1 = 0` with `τ_0 = 0, τ_{k+1} = ω^{τ_k}`. Termination follows from the
  well-foundedness of our E0. Growth: `T(n) ≥ H_{τ_{n+1}}(n) − n`, `H_{ω^β} ≥ F_β`, and the norm-controlled
  monotonicity `β < α, N(β) ≤ x ⇒ F_β(x) ≤ F_α(x)` (needed for cut elimination anyway). Computability: encode CNF
  trees in ℕ (`zero ↦ 0`, `cons e r ↦ pair(e, r) + 1`) and prove the step `Primrec` with `Primrec.nat_strong_rec`.
* **Source S (Stair26, as requested; expensive).** `stage n t := beepCount(Stair26, t) ≥ n+1`. Primrec of a
  26-row TM step is easy (~300 lines). But "beeps forever" plus "beep times dominate every F_α" means rewriting
  Mira-Cult's Stair26 half: the tape-level phase lemmas (cut law, comparator, copy, restart: ~5k lines) and the
  smoothed-greedy worm engine plus Kapila's Hardy lower bound (~12–13k lines). The rewrite could be shorter with
  Mathlib, but probably not below ~12k lines.

Both sources produce the same quiver family shape (the quiver size `tangN` is fixed, because the program is a
Mathlib code run by the universal machine). The 26-state size of Stair26 therefore does **not** make the quivers
smaller. Stair26 matters only as a narrative and attribution choice.

## 4. Module plan (`lean/QuiverMutation/PAIndep/`) and size estimates

| # | File | Content | Est. lines |
|---|------|---------|-----------:|
| 1 | `Syntax.lean` | terms (0,S,+,·,var), formulas (=,<,→,¬,∀; derived ∧,∨,∃, bounded ∀/∃), eval, holds, freeVars, safe substitution, Hilbert-calculus `Derives` (MP, Gen, K/S/contraposition, ∀-dist, vacuous ∀, ∀-elim, =refl, Leibniz, Q-axioms, two `<` axioms, induction schema) | 300 |
| 2 | `Sound.lean` | soundness in ℕ, consistency | 250 |
| 3 | `E0.lean` | CNF ordinals below ε₀: order, well-foundedness, ω^, +, natural sum (if needed), norm, fundamental sequences, `F`, `H` | 900 |
| 4 | `E0Props.lean` | F monotone/inflationary, norm-controlled dominance, stepParam/lift bounds used by cut elimination and bounding | 1300 |
| 5 | `InfForm.lean` | closed infinitary NNF formulas, negation, rank, translation of PA formulas under an environment, substitution lemma | 350 |
| 6 | `InfProof.lean` | normed calculus `⊢^α_r,k Γ` (rules and/or/all/ex/cut/bump), weakening, inversion, reduction, cut elimination | 900 |
| 7 | `Embed.lean` | every PA derivation embeds (induction via ω-rule chains), giving cut-free derivations below ε₀ | 600 |
| 8 | `Bound.lean` | Σ₁ class, cut-free witness bounding, the Π₂ bounding theorem | 550 |
| 9 | `Repr.lean` | semantic Σ₁ representability of `Nat.Primrec` graphs (Mathlib `Nat.beta`/`unbeta`, variable renaming); extension to `Computable` via `Code.evaln` (`primrec_evaln`, `evaln_complete`) | 1000 |
| 10 | `Growth.lean` | source F: CNF codes, Primrec step, termination, `H ≥ F`, domination | 900 |
| 11 | `Family.lean` | `Cert` computable, `Partrec₂` guard, fixed point, equivalence plus lower bound | 500 |
| 12 | `Main.lean`, `CheckAxioms.lean` | headline theorems, `#print axioms` | 200 |
| | **Total (source F)** | | **≈ 7.7k (range 7–10k)** |
| 13 | `Stair26/…` (optional) | source S: machine, Primrec step, beeps forever, domination (rewrite of their skeleton) | **+12–19k** |

Files 1–8 follow Mira-Cult's PA-half skeleton, in our own code and with our own naming. Files 9–12 are new: they
are not in Mira-Cult and are specific to the quiver compiler. Only files 9–11 touch our quiver library, and only
through its public API: `tangQuiver*`, `computablePred_within`/`MutEquivWithin`, `MutEquiv`, `mutateSeq`,
`relabel`, and the `Primcodable (Mat n)` instance from `Tang/REMutEquiv.lean`.

## 5. Barriers and risks

* **Cut elimination with norms (files 4, 6, 7).** This is the bulk of the PA half. Their skeleton shows a
  workable bookkeeping (`norm β ≤ k` side conditions, a "bump" rule raising k), and we mirror that structure.
  Risk is moderate: the work is long rather than deep.
* **`Partrec₂` of the guard (file 11).** It needs a computable `Bool` version of `MutEquivWithin`
  (`computablePred_within` gives a `DecidablePred` witness; we use it, not the classical instance) composed with
  `tangQuiver_computable`. Risk is low.
* **Primrec of the Hardy step on tree codes (file 10).** Course-of-values recursion is tedious but standard.
* **Representability (file 9).** It is purely semantic (no PA derivations), because bounding only needs truth
  plus Σ₁ syntax. That is the reason this part is small.
* **Not attempted:** quantitative soundness of the AC/Tang compiler (§1.3), formal Σ₁-completeness of PA (each
  instance `Φ(n)` is PA-provable; that would be an optional extra of about 1.5k lines).

## 6. Order of work (Phase 2)

1 → 2 → 3 → 4 → 5 → 6 → 7 → 8 (PA half, needed by every option) ∥ 9, 10, 11 → 12. Source S only after the
coordinator or user decides.
