# Progress: removing the axiom `fuKeller_gvec_mutation` (Phase I)

Blueprint: `BLUEPRINT.md`. Each milestone appends a section (actual statements, deviations, notes
for the next agent). Milestone journals: `M<k>-journal.md`.

---

## M1: roots, hypotheses and NZ basics at any root (done 2026-11-20)

Written by two agents in sequence; the first was stopped by accident after its drafts built. The
second checked the drafts against the M1 list, re-ran the acceptance checks and the numerics, and
worked out the M7 bridge. No Lean changes were needed.

### Files

| File | Lines | Imports |
|---|---|---|
| `lean/QuiverMutation/FK/Defs.lean` | 62 | `QuiverMutation.Seeds` only |
| `lean/QuiverMutation/FK/RootNZ.lean` | 154 | `FK.Defs`, `NegPattern`, `LeftEnd` |

Total 216 lines. The blueprint estimated 300–400; the proofs copied over almost unchanged.
Not added to `QuiverMutation.lean` (that happens at M7).

### Actual statements (namespace `QuiverMutation.FK`, `variable {n : ℕ} {R : Mat n}`)

`FK/Defs.lean`:
```lean
def RootSC (R : Mat n) : Prop :=
  ∀ (q : List (Fin n)) (a : Fin n), (∀ i, 0 ≤ (seedOf R q).C i a) ∨ (∀ i, (seedOf R q).C i a ≤ 0)
def SCBoth (R : Mat n) : Prop := ∀ ks, RootSC (mutateSeq ks R) ∧ RootSC (mutateSeq ks (-R))
def SCMutAcyclic : Prop :=
  ∀ (m : ℕ) (B0 : Mat m), IsSkew B0 → IsAcyclic B0 → ∀ ks, RootSC (mutateSeq ks B0)
def gMut (b : Mat n) (l : Fin n) (g : Vec n) : Vec n := fun j =>
  if j = l then -g l else g j + pos (b j l) * g l - b j l * min (g l) 0
def backFrom (φ : Mat n → Fin n → Vec n → Vec n) : Mat n → List (Fin n) → Vec n → Vec n
  | _, [], v => v
  | B, k :: p, v => φ (mutate k B) k (backFrom φ (mutate k B) p v)
def oppC (R : Mat n) (q : List (Fin n)) : Mat n := (seedOf (-(mutateSeq q R)) q.reverse).C
@[simp] lemma oppC_nil (R : Mat n) : oppC R [] = 1
@[simp] lemma backFrom_nil (φ) (B : Mat n) (v : Vec n) : backFrom φ B [] v = v
lemma backFrom_cons (φ) (B : Mat n) (k : Fin n) (p) (v : Vec n) :
    backFrom φ B (k :: p) v = φ (mutate k B) k (backFrom φ (mutate k B) p v)
```

`FK/RootNZ.lean`:
```lean
lemma isSkew_neg {B : Mat n} (h : IsSkew B) : IsSkew (-B)
theorem SCBoth.rootSC (h : SCBoth R) : RootSC R
theorem SCBoth.mutate (h : SCBoth R) (k : Fin n) : SCBoth (QuiverMutation.mutate k R)
theorem SCBoth.mutSeq (h : SCBoth R) (q : List (Fin n)) : SCBoth (QuiverMutation.mutateSeq q R)
theorem SCBoth.neg (h : SCBoth R) : SCBoth (-R)
theorem SCBoth.negSeq (h : SCBoth R) (q : List (Fin n)) : SCBoth (-(QuiverMutation.mutateSeq q R))
lemma isAcyclic_neg_of_isAcyclic {B0 : Mat n} (hskew : IsSkew B0) (hacyc : IsAcyclic B0) : IsAcyclic (-B0)
theorem scBoth_of_scMutAcyclic (hSC : SCMutAcyclic) {B0 : Mat n} (hskew : IsSkew B0)
    (hacyc : IsAcyclic B0) : SCBoth B0
theorem rootSC_of_upperLabelled {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) : RootSC B0
theorem mutateSeq_append_reverse (R : Mat n) (q : List (Fin n)) : mutateSeq (q ++ q.reverse) R = R
lemma seedOf_oppC_B (R : Mat n) (q : List (Fin n)) : (seedOf (-(mutateSeq q R)) q.reverse).B = -R
theorem SCBoth.oppC_signCoherent (h : SCBoth R) (q : List (Fin n)) (a : Fin n) :
    (∀ i, 0 ≤ oppC R q i a) ∨ (∀ i, oppC R q i a ≤ 0)
theorem cmat_append_singleton' (hsc : RootSC R) (q : List (Fin n)) (k : Fin n) :
    (seedOf R (q ++ [k])).C = (seedOf R q).C * (1 + rowE (sgnCol (seedOf R q).C k) k (seedOf R q).B)
theorem gmat_transpose_mul_cmat' (_hR : IsSkew R) (hsc : RootSC R) (q : List (Fin n)) :
    (gmat R q)ᵀ * (seedOf R q).C = 1
theorem cmat_mul_gmat_transpose' (hR : IsSkew R) (hsc : RootSC R) (q) : (seedOf R q).C * (gmat R q)ᵀ = 1
theorem exchange_eq' (hR : IsSkew R) (hsc : RootSC R) (q) :
    (seedOf R q).B = (seedOf R q).Cᵀ * R * (seedOf R q).C
theorem gmat_mul_B' (hR : IsSkew R) (hsc : RootSC R) (q) : gmat R q * (seedOf R q).B = R * (seedOf R q).C
lemma cmat_col_ne_zero' (hR : IsSkew R) (hsc : RootSC R) (q) (k : Fin n) : ∃ i, (seedOf R q).C i k ≠ 0
theorem coherentPath' (hR : IsSkew R) (hsc : RootSC R) (q : List (Fin n)) : CoherentPath R q
theorem cmat_det_isUnit (hR : IsSkew R) (hsc : RootSC R) (q : List (Fin n)) : IsUnit (seedOf R q).C.det
```

### Deviations from the blueprint's M1 list

All 17 planned items are present with the planned statements. The differences:
1. `gmat_transpose_mul_cmat'`: the skew hypothesis is unused and is named `_hR`, to keep the planned
   positional signature `(hR) (hsc) (q)` without an unused-variable warning. Call it as
   `gmat_transpose_mul_cmat' hR hsc q`.
2. `SCBoth.mutate`, `.mutSeq` and `.negSeq` write `QuiverMutation.mutate` and
   `QuiverMutation.mutateSeq` in full. Inside `theorem SCBoth.mutate`, a bare `mutate` could resolve
   to the theorem itself. The statements are the planned ones.
3. Extra helpers, beyond the list:
   * `SCBoth.mutSeq`;
   * `SCBoth.oppC_signCoherent`, sign-coherence of the columns of `oppC R q` under `SCBoth R`, which
     M3 needs;
   * `seedOf_oppC_B`;
   * `cmat_append_singleton'`, the right-end step `C' = C F` of [NZ, Prop 1.3] at any root;
   * `cmat_col_ne_zero'`;
   * `isAcyclic_neg_of_isAcyclic`, which relabels by `σ` and then applies the existing
     `isAcyclic_neg` together with `isAcyclic_relabel_iff`;
   * `FK.isSkew_neg`, a copy of the one in `FKChain.lean`, which cannot be imported here;
   * `oppC_nil` and `backFrom_nil` (both simp lemmas), and `backFrom_cons`.
4. The optional sanity check for `n ≤ 2` (`SCBoth` via relabelling) was not done.

### Acceptance (re-run by the second agent)

* `lake build QuiverMutation.FK.Defs QuiverMutation.FK.RootNZ` succeeds. A fresh
  `lake env lean` on each FK file prints no messages at all. The 23 warnings in the build log are
  replayed from `NegPattern.lean` and other existing files.
* There is no `sorry`, `admit`, `native_decide` or `axiom` in `FK/`.
* `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for every theorem and lemma above,
  and for `RootSC`, `SCBoth`, `SCMutAcyclic` and `oppC`. `gMut` and `backFrom` depend on no axioms.
  Script: scratchpad `M1Check.lean`.
* Import closure of `FK.RootNZ`, via `Environment.getModuleIdx?`:
  * `Axioms.FuKeller`, `FKChain`, `ClusterIndex` and `ClusterCat` are absent;
  * the declarations `fuKeller_gvec_mutation`, `QuiverMutation.backFrom` and `clusterModel_exists`
    are absent;
  * it contains 38 `QuiverMutation.*` modules, including `Axioms.Literature`, which now holds no
    axioms (`speyerThomas` is a theorem).

The scratchpad is `/tmp/claude-1000/-home-bepis-math/cc78881e-a880-4534-b1ff-ca33f96b8042/scratchpad/`.

### Numerics with the Lean definitions

Template `M1Num_t.lean` (scratchpad). The placeholders `QD` and `KD` are the maximum lengths of `q`
and `ks`. The run evaluates the actual Lean `seedOf`, `gmat`, `oppC`, `leftE`, `FK.gMut` and
`FK.backFrom` by `#eval`. It covers:
* `n = 3`;
* the roots `mutateSeq ks (±R)` for `R0 = !![0,2,1;-2,0,2;-1,-2,0]` and `R1 = !![0,1,3;-1,0,1;-3,-1,0]`,
  with `|ks| ≤ 2`;
* every `q` with `|q| ≤ 3`, and every `k` and `l`.

The run with `M1Num_c.lean` (2080 cases, about 100 s) found **zero failures** of:
* sign-coherence at the root;
* (1.12) `C(R,q) * oppC R q = 1`;
* (1.16) `C(mutate k R, k :: q) = leftE (sgnCol (oppC R q) k) k R * C(R,q)`;
* `gvec_transition` with `FK.gMut`;
* (♠) with `FK.backFrom FK.gMut`.

This confirms the orientation of `oppC` and of the M3/M4 statements in the Lean conventions.
Function-valued matrices make `#eval` exponential in the path depth: `|q| ≤ 4` did not finish in
500 s.

### The M7 bridge between the FK copies and the originals

Checked in scratch `M1Bridge.lean`, which imports both `FKChain` and `FK.RootNZ`:
```lean
theorem gMut_bridge (n : ℕ) : @QuiverMutation.FK.gMut n = @QuiverMutation.gMut n := rfl  -- no axioms
theorem backFrom_bridge {n : ℕ} (φ : QuiverMutation.Mat n → Fin n → QuiverMutation.Vec n → QuiverMutation.Vec n)
    (B : QuiverMutation.Mat n) (p : List (Fin n)) (v : QuiverMutation.Vec n) :
    QuiverMutation.FK.backFrom φ B p v = QuiverMutation.backFrom φ B p v := by
  induction p generalizing B with
  | nil => rfl
  | cons k p ih => rw [QuiverMutation.FK.backFrom_cons, ih]; rfl                       -- no axioms
-- consumer form: `rw [backFrom_bridge, gMut_bridge]` turns
--   `QuiverMutation.backFrom QuiverMutation.gMut R p v = QuiverMutation.FK.backFrom QuiverMutation.FK.gMut R p v` into rfl
```
* For `backFrom`, plain `rfl` fails, both for the function equality and in the `cons` case: these are
  two structurally recursive definitions with separate compilations. `delta QuiverMutation.FK.backFrom
  QuiverMutation.backFrom; rfl` works. The `funext` version uses `Quot.sound`. The pointwise
  `backFrom_bridge` uses no axioms.
* **Pitfall.** Inside `namespace QuiverMutation`, a declaration named `theorem FK.foo …` is
  elaborated with `QuiverMutation.FK` open. A bare `backFrom` or `gMut` in its statement then
  resolves to the **FK copy**, and the "bridge" becomes the trivial `FK.backFrom = FK.backFrom`. The
  first attempt here fell into this trap: it compiled, but `rw` with it had no effect. In M7, write
  the bridge with fully qualified names, or place it outside any `FK.` declaration name.
* Recommended for M7: put these two lemmas in `FKChain.lean`, next to `backFrom`, with fully
  qualified names. Alternatively, as §6(A) suggests, delete `QuiverMutation.gMut` from
  `Axioms/FuKeller.lean` and make `QuiverMutation.gMut` an `abbrev` for `FK.gMut` (or `export` it).
  Before choosing that route, check that `simp [gMut]` and `unfold gMut` in the existing consumers
  still work.

### Notes for M2 (`FK/LeftEndGen.lean`)

* Import `QuiverMutation.FK.RootNZ`, which brings in `LeftEnd`, `NegPattern`, `GMat`, `NZ` and
  `ClusterDegree`.
* `leftE ε k B` is an **`abbrev`** for `1 + rowE (-ε) k B` (`LeftEnd.lean`), so `simp` and `rw` can
  see through it.
* `rowE s k B a j = if a = k then (if j = k then -2 else pos (s * B k j)) else 0` (`NZ.lean`).
  Hence the entries of `leftE ε k R` in row `k`, off the diagonal, are `pos (-ε * R k a)`, as in the
  planned `leftE_mul_apply'`.
* `sgnCol C k = if ∀ i, 0 ≤ C i k then 1 else -1`, so a zero column has sign `1`. Use
  `sgnCol_spec` (GMat) to get `sgnCol = ±1` and agreement in sign, and `sgnCol_of_col` (LeftEnd)
  for `c_ℓ = s e_k`.
* `LeftEnd.leftE_mul_apply` and `leftE_flip` take `hk : ∀ j, 0 ≤ B k j`. Their proofs show where it
  enters: the `ε = 1` branch uses `pos (-1 * B k a) = 0`. For `leftE_flip'`, the blueprint's
  `b+identity` route (`(J_k + [sR]^{k•}_+)(J_k + [-sR]^{k•}_+) = I + sR^{k•}`) is probably shorter
  than adapting the entrywise proof.
* Useful lemmas, with their directions:
  * `mutate_neg : mutate k (-B) = -mutate k B` and `mutateSeq_neg : mutateSeq ks (-B) = -mutateSeq ks B`;
  * `rowE_neg : rowE (-s) k (-B) = rowE s k B` (all in NegPattern);
  * `mutateSeq_reverse` (simp, Basic): `mutateSeq ks.reverse (mutateSeq ks B) = B`;
  * `mutateSeq_append` (Basic).
* M3 will use `SCBoth.oppC_signCoherent`, `seedOf_oppC_B`, `cmat_append_singleton'`,
  `gmat_mul_B'` (for `rowB_of_rowG`) and `gmat_transpose_mul_cmat'` (for `rowG_of_col`).
* In this toolchain `push_neg` is deprecated; use `push Not`.
* To check M2 or M3 statements numerically, copy `M1Num_t.lean`. Its `check` function already
  tests (1.12) and (1.16). Keep `|q| ≤ 3`.
