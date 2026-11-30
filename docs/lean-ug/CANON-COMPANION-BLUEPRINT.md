# Blueprint: canonical companions in Lean (2026-11-29)

Goal: a Lean version of the "canonical companions" theorem in `docs/mutation-equivalence/PAPER-DRAFT.md`, with
standard axioms only and no explicit hypotheses.

**Caldero–Keller is not available.** In Lean it is only the proposition `CalderoKeller n` (`ReflClass.lean`), and
our rule forbids it as a hypothesis. So the Lean theorem is stated for the *reflection class*:
* the slope references reflection-equivalent to a given one are exactly its rotations;
* via `relSeed` and `decideME_iff` (CK-free, `RelCert.lean`), the certificate quivers of mutation-equivalent inputs
  lie in one reflection class.

That is what the decider uses.

## Done
* **L1** `BraidCompanion.lean` (df6b406): the signed braid action on sequences (`braidSig`, `braidRho`, `braidRun`,
  `gramSeq`), `braidRun_simple`, **`tau_companion`** (rotation = `ρ_{n−1}σ_{n−2}⋯σ_0` on companions), and
  `upper_rot_mutate_zero`.

## Status (2026-11-29)
**Done, standard axioms.** About 450 lines in `SecRefl.lean`, `SecSlope.lean` and `SlopeRefRot.lean`.
* `reflPath_eq_secQ` (L2b).
* `secQ_ratY` (L2a).
* `window_levels` (L2c).
* `ratY_relabel_upper`.
* `slopeRef_refl_initial` (L2 main).
* `reflect_sorted` and **`slopeRef_refl_rotations`** (L2d): if two slope references are reflection-equivalent,
  one is a relabelling of the other after source reflections at a lower slope segment, taken in increasing slope
  order. These are iterated rotations, and each one acts on companions as `τ` (`tau_companion`).
* With `slopeRef_within`, which gives existence within `n²` reflections, this is the canonical-companion theorem
  restricted to a reflection class.

**Not in Lean:** the passage from a reflection class to the whole mutation class. That step is Caldero–Keller,
which here exists only as a hypothesis. A CK-free criterion through `relSeed` would be vacuous: "some acyclic
quiver in both classes". So L3 stays in the paper.

## L2: slope references in one reflection class are rotations (plan, now done)

Existing pieces:
* `IsSection` (`Derived.lean:39`), `secQ`, `secE`, `SecFrame`, `secFrame_exists`, `IsMove`, `IsMove.secQ_mutate`,
  `SecFrame.sliceChamber`, `secKey`, `eq_zero_of_bil_frame_left` (`GenSection.lean`);
* `ratY_transport`, `source_step`, `slopeRef_within` (`SlopeRef.lean`, `RelCert.lean`);
* `isWild_of_coxPoly_eq`, `coxPoly_eq_of_gram`.

The steps:
* **L2a (section slopes).**
  * **Hypotheses:** `R` is skew, upper labelled, connected and wild, with `sd : SpectralData R`. `k` is a section,
    `σ = Tuple.sort (secKey k)`, `B₁ = relabel σ (secQ R k)`, and `sd₁ : SpectralData B₁`.
  * **Conclusion:** `sd₁.ρ = sd.ρ` and, for one `c > 0`, `ratY sd₁ a = c·ρ^{2k(σa)}·ratY sd (σa)`.
  * **Proof:**
    * Take the frame `P = colMat (w e_{σ a})` from `SecFrame`.
    * `hgram` comes from `sliceChamber`: for `a < b`, `secE ∘ σ = companion B₁` because `secQ(σa)(σb) ≥ 0`.
    * For `hcls`, compare χ-duality `bil U x_{σa} (P e_b) = δ` with `bil (companion B₁) (projClass a) e_b = δ`, then
      use nondegeneracy.
    * Finish with `ratY_transport`.
  * **Estimate:** 120–200 lines.
* **L2b (reflection path ⇒ section).**
  * **Hypotheses:** `R` is upper labelled and skew, and `p` is a sink/source reflection path (`reflPathOK`).
  * **Conclusion:** `mutateSeq p R = secQ R k` for a section `k`.
  * **Step:** if `i` is a source (sink) of `secQ R k`, then `k + e_i` (`k − e_i`) is a section, and `IsMove.secQ_mutate`
    applies. Arrow cases:
    * at a source, `i → j` in `R` forces `k i = k j`;
    * at a source, `j → i` in `R` forces `k j = k i + 1`;
    * the sink case is symmetric.
  * **Estimate:** 80–150 lines.
* **L2c (window ⇒ two adjacent levels on an initial segment).**
  * **Hypotheses:** both `R` and the section quiver are slope references.
  * **Conclusion:** by L2a, `|k a − k b| ≤ 1`, and `k = m + 1` exactly on the `j` smallest-slope vertices of `R`.
    Ties get equal `k`, since the inequality is strict.
  * **Proof:** real arithmetic.
  * **Estimate:** 80–150 lines.
* **L2d (initial segments are rotation iterates).**
  * **Conclusion:** `secQ R (m + 1_{S_j}) = mutateSeq [v₁,…,v_j] R`, and each `v_i` is a source at its step: arrows go
    from smaller to larger slope (arrow inequality), and they reverse across the level cut.
  * Matching the rotation as defined in `source_step` (mutation at `0`, then sorting) needs relabel bookkeeping.
  * **Estimate:** 150–250 lines.
* **L2 main.**
  * **Hypotheses:** `R`, `R′` are slope references with `ReflWithin L R R′`.
  * **Conclusion:** `R′` is a relabelling of `rot^j R` for some `j < n`.
  * **Needs:** invariance of `ratY` under relabelling, up to a scalar. This may need a small lemma from simplicity
    of `ρ`.
  * **Estimate:** 100–200 lines.

## L3: the canonical statement
* **Hypotheses:** `B` is skew, connected, wild and mutation-acyclic.
* **Conclusion:** the slope references reflection-equivalent to its certificate quiver (`relSeed`) form one orbit
  of rotations, of size `≤ n` up to relabelling. On companions, each rotation is `τ` (L1). For two such inputs,
  `MutEquiv B₁ B₂` iff their orbits share a member up to relabelling.
* **Proof:** combine L2 with `relSeed` and `decideME_iff`.
* **Estimate:** 100–200 lines.

**Total:** about 700–1200 lines.
