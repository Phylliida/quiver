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

---

## M2: the left-end step for arbitrary `k` (done 2026-11-20)

### Files

| File | Lines | Imports |
|---|---|---|
| `lean/QuiverMutation/FK/LeftEndGen.lean` | 343 | `QuiverMutation.FK.RootNZ` only |

Not added to `QuiverMutation.lean` (that happens at M7). Journal: `M2-journal.md`.

### Actual statements (namespace `QuiverMutation.FK`, `variable {n : ℕ}`; `{R : Mat n}` only in the last section)

The five blueprint lemmas:
```lean
lemma leftE_mul_apply' {ε : ℤ} {k : Fin n} {R : Mat n} (X : Mat n) (i j : Fin n) :
    (leftE ε k R * X) i j =
      if i = k then -X k j + ∑ a, (if a = k then 0 else pos (-ε * R k a)) * X a j
      else X i j
lemma offRow_iff {C D : Mat n} (h : C * D = 1) (k ℓ : Fin n) :
    (∃ i, i ≠ k ∧ C i ℓ ≠ 0) ↔ (∃ i, i ≠ ℓ ∧ D i k ≠ 0)
lemma sgnCol_leftE_mul {ε : ℤ} {k ℓ : Fin n} {R X : Mat n}
    (hcohX : (∀ i, 0 ≤ X i ℓ) ∨ ∀ i, X i ℓ ≤ 0)
    (hcohY : (∀ i, 0 ≤ (leftE ε k R * X) i ℓ) ∨ ∀ i, (leftE ε k R * X) i ℓ ≤ 0)
    (hoff : ∃ i, i ≠ k ∧ X i ℓ ≠ 0) : sgnCol (leftE ε k R * X) ℓ = sgnCol X ℓ
lemma leftE_flip' {R Bt C : Mat n} {k ℓ : Fin n} (hkk : R k k = 0) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hcol : ∀ i, C i ℓ = if i = k then s else 0)
    (hrowB : ∀ j, Bt ℓ j = s * ∑ a, R k a * C a j) (hℓℓ : Bt ℓ ℓ = 0) :
    leftE s k R * (C * (1 + rowE (-s) ℓ Bt)) = leftE (-s) k R * (C * (1 + rowE s ℓ Bt))
lemma rowB_of_rowG {G Bt R C : Mat n} {k ℓ : Fin n} {s : ℤ} (hGB : G * Bt = R * C)
    (hrow : ∀ j, G k j = if j = ℓ then s else 0) (hs : s = 1 ∨ s = -1) :
    ∀ j, Bt ℓ j = s * ∑ a, R k a * C a j
```

**The abstract induction step** (new, not in the blueprint; it contains both cases):
```lean
theorem leftE_step {R Bt C D G : Mat n} {k ℓ : Fin n} (hkk : R k k = 0) (hℓℓ : Bt ℓ ℓ = 0)
    (hCD : C * D = 1) (hGC : Gᵀ * C = 1) (hGB : G * Bt = R * C)
    (hcohC : (∀ i, 0 ≤ C i ℓ) ∨ ∀ i, C i ℓ ≤ 0)
    (hcohD : (∀ i, 0 ≤ D i k) ∨ ∀ i, D i k ≤ 0)
    (hcohC1 : (∀ i, 0 ≤ (leftE (sgnCol D k) k R * C) i ℓ) ∨
      ∀ i, (leftE (sgnCol D k) k R * C) i ℓ ≤ 0)
    (hcohD1 : (∀ i, 0 ≤ ((1 + rowE (sgnCol C ℓ) ℓ Bt) * D) i k) ∨
      ∀ i, ((1 + rowE (sgnCol C ℓ) ℓ Bt) * D) i k ≤ 0) :
    leftE (sgnCol D k) k R * C * (1 + rowE (sgnCol (leftE (sgnCol D k) k R * C) ℓ) ℓ Bt) =
      leftE (sgnCol ((1 + rowE (sgnCol C ℓ) ℓ Bt) * D) k) k R *
        (C * (1 + rowE (sgnCol C ℓ) ℓ Bt))
```

The `oppC` step for (I_{d+1}) and the base case (new):
```lean
theorem oppC_cons (q : List (Fin n)) (k : Fin n) (hsc : RootSC (-(mutateSeq q R))) :
    oppC (mutate k R) (k :: q) = oppC R q * leftE (sgnCol (oppC R q) k) k R
theorem cmat_mutate_singleton (k : Fin n) (R : Mat n) : (seedOf (mutate k R) [k]).C = leftE 1 k R
lemma rowE_mutate (s : ℤ) (k : Fin n) (R : Mat n) : rowE s k (mutate k R) = rowE (-s) k R
```

Helpers (all proved, standard axioms):
```lean
lemma one_add_rowE_mul_apply (σ : ℤ) (k : Fin n) (R X : Mat n) (i j : Fin n) :
    ((1 + rowE σ k R) * X) i j =
      if i = k then -X k j + ∑ a, (if a = k then 0 else pos (σ * R k a)) * X a j else X i j
lemma one_add_rowE_mul_apply_of_ne {σ : ℤ} {k : Fin n} {R : Mat n} (X : Mat n) {i : Fin n}
    (hi : i ≠ k) (j : Fin n) : ((1 + rowE σ k R) * X) i j = X i j
lemma one_add_rowE_neg (ε : ℤ) (k : Fin n) (R : Mat n) : 1 + rowE ε k (-R) = leftE ε k R
lemma col_one_add_rowE_mul_of_col {σ : ℤ} {k ℓ : Fin n} {R X : Mat n} {s : ℤ}
    (hcol : ∀ i, X i ℓ = if i = k then s else 0) (i : Fin n) :
    ((1 + rowE σ k R) * X) i ℓ = if i = k then -s else 0
lemma col_supp_of_mul_eq_one {C D : Mat n} (h : D * C = 1) {k ℓ : Fin n}
    (hC : ∀ i, i ≠ k → C i ℓ = 0) : ∀ i, i ≠ ℓ → D i k = 0
lemma cols_of_not_offRow {C D : Mat n} (h : C * D = 1) {k ℓ : Fin n}
    (hno : ¬ ∃ i, i ≠ k ∧ C i ℓ ≠ 0) :
    (sgnCol C ℓ = 1 ∨ sgnCol C ℓ = -1) ∧ (∀ i, C i ℓ = if i = k then sgnCol C ℓ else 0) ∧
      ∀ i, D i k = if i = ℓ then sgnCol C ℓ else 0
lemma sgnCol_congr_off {X Y : Mat n} {k ℓ : Fin n}
    (hcohX : (∀ i, 0 ≤ X i ℓ) ∨ ∀ i, X i ℓ ≤ 0) (hcohY : (∀ i, 0 ≤ Y i ℓ) ∨ ∀ i, Y i ℓ ≤ 0)
    (hagree : ∀ i, i ≠ k → Y i ℓ = X i ℓ) (hoff : ∃ i, i ≠ k ∧ X i ℓ ≠ 0) :
    sgnCol Y ℓ = sgnCol X ℓ
lemma sgnCol_one_add_rowE_mul {σ : ℤ} {k ℓ : Fin n} {R X : Mat n} (hcohX) (hcohY) (hoff) :
    sgnCol ((1 + rowE σ k R) * X) ℓ = sgnCol X ℓ      -- as sgnCol_leftE_mul, for 1 + rowE σ k R
def rowS (s : ℤ) (k : Fin n) (R : Mat n) : Mat n := fun i j => if i = k then s * R k j else 0
lemma mul_rowS_apply (M : Mat n) (s : ℤ) (k : Fin n) (R : Mat n) (i j : Fin n) :
    (M * rowS s k R) i j = M i k * (s * R k j)
lemma rowS_mul_apply (s : ℤ) (k : Fin n) (R M : Mat n) (i j : Fin n) :
    (rowS s k R * M) i j = if i = k then s * ∑ a, R k a * M a j else 0
lemma one_add_rowE_mul_one_add_rowE {R : Mat n} {k : Fin n} (hkk : R k k = 0) (s : ℤ) :
    (1 + rowE (-s) k R) * (1 + rowE s k R) = 1 + rowS (-s) k R          -- [NZ, (2.2)]
theorem rowB_of_col' (hR : IsSkew R) (hsc : RootSC R) (q : List (Fin n)) {k ℓ : Fin n} {s : ℤ}
    (hs : s = 1 ∨ s = -1) (hcol : ∀ i, (seedOf R q).C i ℓ = if i = k then s else 0) :
    ∀ j, (seedOf R q).B ℓ j = s * ∑ a, R k a * (seedOf R q).C a j
theorem leftE_flip_seed (hR : IsSkew R) (hsc : RootSC R) (q : List (Fin n)) {k ℓ : Fin n}
    {s : ℤ} (hs : s = 1 ∨ s = -1) (hcol : ∀ i, (seedOf R q).C i ℓ = if i = k then s else 0) :
    leftE s k R * ((seedOf R q).C * (1 + rowE (-s) ℓ (seedOf R q).B)) =
      leftE (-s) k R * (seedOf R (q ++ [ℓ])).C
```

### Deviations from the blueprint's M2 list

1. `leftE_mul_apply'` drops `hkk : R k k = 0` and `hε : ε = 1 ∨ ε = -1`. Neither is needed: the
   formula holds for every `ε` and every `R`, because the diagonal entry of `rowE` is `-2` by
   definition and the `a = k` term is excluded from the sum. Keeping them would trigger
   unused-variable warnings. Call it as `leftE_mul_apply' X i j` (`ε`, `k`, `R` are implicit).
2. The informal "sign-coherent col ℓ" hypotheses of `sgnCol_leftE_mul` are
   `(∀ i, 0 ≤ X i ℓ) ∨ ∀ i, X i ℓ ≤ 0`, the form used by `RootSC`, `sgnCol_spec` and
   `SCBoth.oppC_signCoherent`. No `hε` is needed there either.
3. `leftE_flip'` is proved by NZ's identity route, as asked. With `L± = leftE (±s) k R` and
   `F± = 1 + rowE (±s) ℓ Bt`: `C F₋ F₊ = C (1 + rowS (-s) ℓ Bt) = (1 + rowS (-s) k R) C = L₊ L₋ C`.
   The middle step is `hkey`, which uses `hcol`, `hrowB` and `s² = 1`. Then `L₊ C F₋ = L₋ C F₊`
   follows from `L₊² = F₊² = 1`. The product identity `one_add_rowE_mul_one_add_rowE` needs only
   `R k k = 0`, not `s = ±1`.
4. Additions, beyond the list: `leftE_step` (the whole step (II_{d+1}), so M3's case split is
   already done), `oppC_cons`, `cmat_mutate_singleton` (base case), `rowE_mutate`, and the helpers
   above. All five blueprint statements are otherwise
   unchanged.

### Acceptance

* `lake build QuiverMutation.FK.LeftEndGen` succeeds. No build-log line mentions `FK/`. A fresh
  `lake env lean QuiverMutation/FK/LeftEndGen.lean` prints nothing.
* There is no `sorry`, `admit`, `native_decide` or `axiom` in the file.
* `#print axioms` / `Lean.collectAxioms` gives `[propext, Classical.choice, Quot.sound]` for all 22
  theorems and lemmas in the module. `rowS` depends on no axioms. Script: scratchpad
  `M2Check.lean`, which iterates over the module's constants.
* Import closure of `FK.LeftEndGen` (via `Environment.getModuleIdx?`): `Axioms.FuKeller`,
  `FKChain`, `ClusterIndex` and `ClusterCat` are absent. The declarations `fuKeller_gvec_mutation`,
  `QuiverMutation.backFrom` and `clusterModel_exists` are absent. The closure has 39
  `QuiverMutation.*` modules: the 38 of `FK.RootNZ` plus `FK.LeftEndGen` itself.
* No numerics were needed. Every statement was derived by hand before formalizing, and none looked
  doubtful.

### Notes for M3 (`FK/Duality.lean`)

* Import `QuiverMutation.FK.LeftEndGen`.
* **(II_{d+1}) for `(R, k, q ++ [ℓ])` is `leftE_step`.** Instantiate it with:
  * `C := (seedOf R q).C`, `D := oppC R q`, `G := gmat R q`, `Bt := (seedOf R q).B`;
  * `hkk` from `hR k k`, and `hℓℓ` from `mutateSeq_isSkew q hR` (see `leftE_flip_seed` for the
    two-line proof);
  * `hCD` = (I_d) at `(R, q)`;
  * `hGC := gmat_transpose_mul_cmat' hR hsc.rootSC q` and `hGB := gmat_mul_B' hR hsc.rootSC q`;
  * `hcohC := hsc.rootSC q ℓ` and `hcohD := hsc.oppC_signCoherent q k`;
  * `hcohC1`: `(hsc.mutate k).rootSC (k :: q) ℓ`, rewritten by (II_d) at `(R, k, q)`,
    `C(μ_k R, k :: q) = leftE (sgnCol (oppC R q) k) k R * C(R, q)`;
  * `hcohD1`: `hsc.oppC_signCoherent (q ++ [ℓ]) k`, rewritten by the identity
    `oppC R (q ++ [ℓ]) = (1 + rowE (sgnCol C(R,q) ℓ) ℓ B_q) * oppC R q`.
  The left side of the conclusion is `C(μ_k R, k :: q ++ [ℓ])`: take `cmat_append_singleton'` at
  the root `mutate k R` with path `k :: q`, where `(seedOf (mutate k R) (k :: q)).B = B_q`
  (`mutateSeq_cons`, `mutate_mutate`), then rewrite with (II_d). The right side is
  `leftE ε' k R * C(R, q ++ [ℓ])` by `cmat_append_singleton'` at `R`, with
  `ε' = sgnCol (oppC R (q ++ [ℓ])) k` after rewriting by the `oppC` identity. Rewrite
  `C(R,q) * (1 + rowE …)` back to `C(R, q ++ [ℓ])` instead of unfolding the other way.
* **The `oppC` identity** is (II_d) at the root `-B_q` with neighbour `ℓ` and path `q.reverse`. In
  that instance:
  * `C(-B_q, q.reverse) = oppC R q`, by definition;
  * `oppC (-B_q) q.reverse = C(R, q)`: use `mutateSeq_neg`, `mutateSeq_reverse`, `neg_neg` and
    `List.reverse_reverse`;
  * `leftE σ ℓ (-B_q) = 1 + rowE σ ℓ B_q`, by `rowE_neg` (or `one_add_rowE_neg` read backwards
    with `R := -B_q` and `neg_neg`);
  * `C(μ_ℓ(-B_q), ℓ :: q.reverse) = oppC R (q ++ [ℓ])`: use `mutate_neg`, `mutateSeq_append` and
    `List.reverse_append`.

  So the induction hypothesis must be stated for **all** roots `R'` with `SCBoth R'` and all
  paths of length `d`, since this instance uses the root `-B_q`, which is not `R`. `SCBoth` for
  `-B_q` is `hsc.negSeq q`.
* **(I_{d+1}) for `(mutate k R, k :: q)`** is `oppC_cons q k (hsc.negSeq q).rootSC`, combined with
  (II_d) at `(R, k, q)`:
  `C(μ_k R, k :: q) * oppC (μ_k R) (k :: q) = E C D E = E E = 1`. Here `E = leftE ε k R`,
  `E² = 1` is `one_add_rowE_sq R (-ε) k`, and `C D = 1` is (I_d). To cover a general path `k :: q`
  from a root `R'`, put `R := mutate k R'` and rewrite `mutate k (mutate k R') = R'`. Here
  `mutate_mutate` is a simp lemma and needs no skew-symmetry.
* **Base case `q = []`**: (I_0) is `oppC_nil` with `Matrix.mul_one`. (II_0) is
  `cmat_mutate_singleton k R` together with `oppC_nil`, `sgnCol 1 k = 1` (`sgnCol_of_col` with
  `one_apply`, or `unfold sgnCol` and `simp [one_apply]`), and `(seedOf R []).C = 1`.
* Induct on `d = q.length` with `List.reverseRecOn`, or by strong induction on the length. The
  (II) step peels the **last** letter (`q ++ [ℓ]`); the (I) step peels the **first** (`k :: q`).
  So state the claim as `∀ d, ∀ R', SCBoth R' → IsSkew R' → ∀ q, q.length = d → (I) ∧ ∀ k, (II)`.
* `sgnCol` of a zero column is `1`. That never matters here: `leftE_step` only needs the four
  coherence facts, and Case 2 recomputes the signs from `cols_of_not_offRow`.
