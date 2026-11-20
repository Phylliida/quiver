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

---

## M3: NZ duality by simultaneous induction (done 2026-11-20)

### Files

| File | Lines | Imports |
|---|---|---|
| `lean/QuiverMutation/FK/Duality.lean` | 196 | `QuiverMutation.FK.LeftEndGen` only |

Not added to `QuiverMutation.lean` (that happens at M7). Journal: `M3-journal.md`. No other file
was edited. The blueprint estimated 400–600 lines; M2's `leftE_step`, `oppC_cons` and
`cmat_mutate_singleton` left only bookkeeping, so no split was needed.

### Actual statements (namespace `QuiverMutation.FK`, `variable {n : ℕ} {R : Mat n}`)

The three blueprint theorems, with the planned statements:
```lean
theorem nz_duality (hR : IsSkew R) (hsc : SCBoth R) (q : List (Fin n)) :
    (seedOf R q).C * oppC R q = 1 ∧
      ∀ k, (seedOf (mutate k R) (k :: q)).C =
        leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C
theorem gmat_transpose_eq_oppC (hR : IsSkew R) (hsc : SCBoth R) (q : List (Fin n)) :
    (gmat R q)ᵀ = oppC R q
theorem gmat_row_sign (hR : IsSkew R) (hsc : SCBoth R) (q : List (Fin n)) (k : Fin n) :
    ∀ j, 0 ≤ sgnCol (oppC R q) k * gmat R q k j
```

Unpacked forms, for M4:
```lean
theorem cmat_mul_oppC (hR : IsSkew R) (hsc : SCBoth R) (q : List (Fin n)) :
    (seedOf R q).C * oppC R q = 1                                              -- (1.12)
theorem oppC_mul_cmat (hR : IsSkew R) (hsc : SCBoth R) (q : List (Fin n)) :
    oppC R q * (seedOf R q).C = 1
theorem cmat_cons_mutate (hR : IsSkew R) (hsc : SCBoth R) (k : Fin n) (q : List (Fin n)) :
    (seedOf (mutate k R) (k :: q)).C = leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C  -- (1.16)
theorem oppC_append_singleton (hR : IsSkew R) (hsc : SCBoth R) (q : List (Fin n)) (ℓ : Fin n) :
    oppC R (q ++ [ℓ]) = (1 + rowE (sgnCol (seedOf R q).C ℓ) ℓ (seedOf R q).B) * oppC R q
theorem gmat_apply_eq_oppC (hR : IsSkew R) (hsc : SCBoth R) (q : List (Fin n)) (k j : Fin n) :
    gmat R q k j = oppC R q j k
```

The induction and its steps:
```lean
theorem nz_duality_len (d : ℕ) :
    ∀ (R : Mat n), IsSkew R → SCBoth R → ∀ q : List (Fin n), q.length = d →
      (seedOf R q).C * oppC R q = 1 ∧
        ∀ k, (seedOf (mutate k R) (k :: q)).C =
          leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C
lemma sgnCol_one (k : Fin n) : sgnCol (1 : Mat n) k = 1
lemma nzDual_nil (R : Mat n) :                                                 -- (I_0) ∧ (II_0)
    (seedOf R []).C * oppC R [] = 1 ∧
      ∀ k, (seedOf (mutate k R) [k]).C = leftE (sgnCol (oppC R []) k) k R * (seedOf R []).C
lemma dualI_cons (hsc : SCBoth R) (q : List (Fin n)) (k : Fin n)              -- (I_{d+1})
    (hI : (seedOf R q).C * oppC R q = 1)
    (hII : (seedOf (mutate k R) (k :: q)).C = leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C) :
    (seedOf (mutate k R) (k :: q)).C * oppC (mutate k R) (k :: q) = 1
lemma oppC_append_singleton_of (q : List (Fin n)) (ℓ : Fin n)                  -- (II_d) at -B_q, read as oppC
    (h : (seedOf (mutate ℓ (-(mutateSeq q R))) (ℓ :: q.reverse)).C =
      leftE (sgnCol (oppC (-(mutateSeq q R)) q.reverse) ℓ) ℓ (-(mutateSeq q R)) *
        (seedOf (-(mutateSeq q R)) q.reverse).C) :
    oppC R (q ++ [ℓ]) = (1 + rowE (sgnCol (seedOf R q).C ℓ) ℓ (seedOf R q).B) * oppC R q
lemma dualII_append (hR : IsSkew R) (hsc : SCBoth R) (q : List (Fin n)) (k ℓ : Fin n)  -- (II_{d+1})
    (hI : (seedOf R q).C * oppC R q = 1)
    (hII : (seedOf (mutate k R) (k :: q)).C = leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C)
    (hopp : oppC R (q ++ [ℓ]) = (1 + rowE (sgnCol (seedOf R q).C ℓ) ℓ (seedOf R q).B) * oppC R q) :
    (seedOf (mutate k R) (k :: (q ++ [ℓ]))).C =
      leftE (sgnCol (oppC R (q ++ [ℓ])) k) k R * (seedOf R (q ++ [ℓ])).C
```

### Proof structure

Plain induction on `d` (each step needs only length `d`, so strong induction is unnecessary),
with the claim quantified over all skew roots with `SCBoth`, as M2 advised.
* (I_{d+1}): `cases q`, then use the induction hypothesis at the root `mutate k R` (`SCBoth.mutate`,
  `mutate_isSkew`). `dualI_cons` there gives the claim for `mutate k (mutate k R)`, and
  `mutate_mutate` rewrites that to `R`.
* (II_{d+1}): `List.eq_nil_or_concat`, then use the induction hypothesis at `R` (path `q`) and at
  `-(mutateSeq q R)` (path `q.reverse`, `SCBoth.negSeq`, `isSkew_neg ∘ mutateSeq_isSkew`).
  `dualII_append` is M2's `leftE_step` with the instantiation M2 described, plus
  `cmat_append_singleton'` at both ends.

### Deviations from the blueprint's M3 list

None in the three planned statements. Additions: the unpacked forms and the step lemmas above.
`oppC_append_singleton` (the right-end step of `oppC`) is new and may help M4 or later
milestones.

### Acceptance

* `lake build QuiverMutation.FK.Duality` succeeds. No build-log line mentions `FK/`. A fresh
  `lake env lean QuiverMutation/FK/Duality.lean` prints nothing.
* There is no `sorry`, `admit`, `native_decide` or `axiom` in `FK/`.
* `Lean.collectAxioms` over all 14 non-internal constants of the module gives
  `[propext, Classical.choice, Quot.sound]` for each. Script: scratchpad `M3Check.lean`.
* Import closure of `FK.Duality` (via `Environment.getModuleIdx?`): `Axioms.FuKeller`, `FKChain`,
  `ClusterIndex` and `ClusterCat` are absent, and no module name in the closure contains these
  names. The declarations `fuKeller_gvec_mutation`, `QuiverMutation.backFrom` and
  `clusterModel_exists` are absent. The closure has 40 `QuiverMutation.*` modules: the 39 of
  `FK.LeftEndGen` plus `FK.Duality`.
* No numerics were run. The statements had already been checked numerically in M1 (`M1Num_c.lean`,
  2080 cases). Nothing looked doubtful while formalizing.

### Notes for M4 (`FK/Transition.lean`)

* Import `QuiverMutation.FK.Duality`.
* **`gmat_cons_mutate` is already checked** (scratchpad `M3M4Probe.lean`, compiles as an
  `example`):
  ```lean
  theorem gmat_cons_mutate (hR : IsSkew R) (hsc : SCBoth R) (k : Fin n) (q : List (Fin n)) :
      gmat (mutate k R) (k :: q) = (leftE (sgnCol (oppC R q) k) k R)ᵀ * gmat R q := by
    refine leftInv_unique
      (gmat_transpose_mul_cmat' (mutate_isSkew hR) (hsc.mutate k).rootSC (k :: q)) ?_
    rw [cmat_cons_mutate hR hsc, transpose_mul, transpose_transpose]
    have hE : leftE (sgnCol (oppC R q) k) k R * leftE (sgnCol (oppC R q) k) k R = 1 :=
      one_add_rowE_sq R _ k
    calc (gmat R q)ᵀ * leftE (sgnCol (oppC R q) k) k R *
          (leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C)
        = (gmat R q)ᵀ * (leftE (sgnCol (oppC R q) k) k R *
            leftE (sgnCol (oppC R q) k) k R) * (seedOf R q).C := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hE, Matrix.mul_one, gmat_transpose_mul_cmat' hR hsc.rootSC q]
  ```
* `rw [one_add_rowE_sq]` does not fire on `leftE ε k R * leftE ε k R` (the head symbol is `leftE`,
  although it is an `abbrev`). State it as a `have … := one_add_rowE_sq R _ k`, as above and in
  `dualI_cons`.
* `gvec_transition`: `(Eᵀ g)_i = ∑ a, E a i * g a`. Only row `k` of `E = leftE ε k R` is off the
  identity, so `(Eᵀ g)_i = g_i + E k i * g_k` for `i ≠ k` (`E k i = pos (-ε * R k i)`, `rowE`),
  and `(Eᵀ g)_k = -g_k`. Compare with `gMut R k g i = g_i + pos (R i k) g_k - R i k min (g_k) 0`.
  Use `R i k = -R k i` (skew) and `gmat_row_sign hR hsc q k l : 0 ≤ ε * g_k` with
  `g = fun i => gmat R q i l`. Split on `ε = 1` (then `g_k ≥ 0`, `min = 0`) and `ε = -1`
  (then `g_k ≤ 0`, `min = g_k`). `sgnCol_spec (hsc.oppC_signCoherent q k)` gives `ε = ±1`.
  `LeftEnd.mul_one_add_rowE_apply` and `rowE` entries handle the matrix side.
* For `backFrom_gMut_simple` (induction on `p`, cons case) use the induction hypothesis at the root
  `mutate k R` (`hsc.mutate k`, `mutate_isSkew hR`), then `gvec_transition` at that root, and
  rewrite `mutate k (mutate k R) = R` (`mutate_mutate`, simp). The orientation was checked
  numerically in M1: `backFrom gMut R (k :: p) v = gMut (mutate k R) k (backFrom gMut (mutate k R) p v)`.

---

## M4: Conj 7.12 for `G`-matrices, (♠), and the consumer (done 2026-11-20)

### Files

| File | Lines | Imports |
|---|---|---|
| `lean/QuiverMutation/FK/Transition.lean` | 132 | `QuiverMutation.FK.Duality` only |

Not added to `QuiverMutation.lean` (that happens at M7). Journal: `M4-journal.md`. No other Lean file
was edited. The blueprint estimated 200–300 lines. M3's unpacked forms (`cmat_cons_mutate`,
`gmat_row_sign`) left almost nothing to do.

### Actual statements (namespace `QuiverMutation.FK`, `variable {n : ℕ} {R : Mat n}`)

The four blueprint theorems, with the planned statements (`B0` is an implicit binder):
```lean
theorem gmat_cons_mutate (hR : IsSkew R) (hsc : SCBoth R) (k : Fin n) (q : List (Fin n)) :
    gmat (mutate k R) (k :: q) = (leftE (sgnCol (oppC R q) k) k R)ᵀ * gmat R q
/-- [FZ IV, Conj 7.12] for `G`-matrices = [NZ, Prop 4.2(v)]. -/
theorem gvec_transition (hR : IsSkew R) (hsc : SCBoth R) (k : Fin n) (q : List (Fin n))
    (l : Fin n) :
    (fun i => gmat (mutate k R) (k :: q) i l) = gMut R k (fun i => gmat R q i l)
/-- (♠). -/
theorem backFrom_gMut_simple (hR : IsSkew R) (hsc : SCBoth R) (p : List (Fin n)) (l : Fin n) :
    backFrom gMut R p (simple l) = fun i => gmat R p i l
theorem backFrom_neg_round_of_SC {B0 : Mat n} (hsc : SCBoth B0) (hskew : IsSkew B0)
    (hup : UpperLabelled B0) (ks : List (Fin n)) (l : Fin n) :
    backFrom gMut (-B0) (srcRound n ++ ks) (simple l) = fun i => -gmat B0 ks i l
```
Here `backFrom` and `gMut` are `FK.backFrom` and `FK.gMut`.

Additions (not in the blueprint):
```lean
lemma transpose_leftE_mul_apply (ε : ℤ) (k : Fin n) (R G : Mat n) (i j : Fin n) :
    ((leftE ε k R)ᵀ * G) i j = G i j + (if i = k then -2 else pos (-ε * R k i)) * G k j
private lemma pos_eq_pos_neg_add (x : ℤ) : pos x = pos (-x) + x
lemma isAcyclic_of_upperLabelled {B : Mat n} (h : UpperLabelled B) : IsAcyclic B
/-- The consumer from `SCMutAcyclic`; otherwise exactly the hypotheses of `FKChain.backFrom_neg_round`. -/
theorem backFrom_neg_round_of_scMutAcyclic (hSC : SCMutAcyclic) {B0 : Mat n} (hskew : IsSkew B0)
    (hup : UpperLabelled B0) (ks : List (Fin n)) (l : Fin n) :
    backFrom gMut (-B0) (srcRound n ++ ks) (simple l) = fun i => -gmat B0 ks i l
/-- `gvec_transition` at the root `B_ks`, in the shape S9 (M6) needs. -/
theorem gvec_transition_seq {B0 : Mat n} (hskew : IsSkew B0) (hsc : SCBoth B0)
    (ks ks' : List (Fin n)) (l ℓ : Fin n) :
    (fun i => gmat (mutateSeq (ks ++ [l]) B0) ((ks ++ [l]).reverse ++ ks') i ℓ) =
      gMut (mutateSeq ks B0) l (fun i => gmat (mutateSeq ks B0) (ks.reverse ++ ks') i ℓ)
```

### Proofs

* `gmat_cons_mutate`: the M3 agent's probe, verbatim. It applies `leftInv_unique` to
  `gmat_transpose_mul_cmat'` at the root `mutate k R`, and to `Gᵀ E E C = 1`, with `E² = 1` taken
  from a `have … := one_add_rowE_sq R _ k`.
* `gvec_transition`: `transpose_leftE_mul_apply` (built on `NZ.transpose_rowE_mul_apply`). Row `k`
  gives `g_k - 2 g_k = -g_k`. For `i ≠ k`, the proof rewrites `R i k = -R k i` (skew), then splits
  `sgnCol (oppC R q) k = ±1` by unfolding `sgnCol`. With `ε = 1`, `g_k ≥ 0` (`gmat_row_sign`), the
  `min` term is `0`, and `ring_nf` closes the goal. With `ε = -1`, the `min` term is `g_k`, and
  `pos x = pos (-x) + x` (omega) closes it.
* `backFrom_gMut_simple`: induction on `p`, generalizing `R`. The `nil` case is `simp` with
  `Pi.single_apply` and `one_apply`. The `cons` case is a single `rw`: `backFrom_cons`, then the IH at
  `mutate k R`, then `← gvec_transition` at `mutate k R`, then `mutate_mutate`.
* `backFrom_neg_round_of_SC`: `backFrom_gMut_simple (isSkew_neg hskew) hsc.neg`, then
  `gmat_neg_round`, then `rfl`.

### Deviations from the blueprint's M4 list

None in the four planned statements. Three helpers were added: `backFrom_neg_round_of_scMutAcyclic`
for swap (C), `gvec_transition_seq` for M6, and `isAcyclic_of_upperLabelled`, which the first one
needs. No statement looked doubtful. The orientation of `gvec_transition` and (♠) had already been
checked numerically in M1 (`M1Num_c.lean`), so no new numerics were run.

### Acceptance

* `lake build QuiverMutation.FK.Transition` succeeds, and no build-log line mentions `FK/`. The 23
  warnings in the build log are replayed from existing files. A fresh
  `lake env lean QuiverMutation/FK/Transition.lean` prints nothing.
* The file contains no `sorry`, `admit`, `native_decide` or `axiom`, not even the word "axiom" in a
  docstring.
* `Lean.collectAxioms` was run over **all 10** constants of the module, including the private
  `pos_eq_pos_neg_add` and its auxiliary proof. Each result is a subset of
  `[propext, Classical.choice, Quot.sound]`. The 6 main theorems use exactly those three,
  `isAcyclic_of_upperLabelled` uses only `[Quot.sound]`, and the private lemma uses
  `[propext, Quot.sound]`. Scripts: scratchpad `M4Check.lean` (closure and non-internal constants)
  and `M4CheckAll.lean` (all constants).
* Import closure of `FK.Transition` (via `Environment.getModuleIdx?`): `Axioms.FuKeller`,
  `FKChain`, `ClusterIndex` and `ClusterCat` are absent. The declarations `fuKeller_gvec_mutation`,
  `QuiverMutation.backFrom` and `clusterModel_exists` are absent. The closure has 41
  `QuiverMutation.*` modules: the 40 of `FK.Duality` plus `FK.Transition`.

### Swap (C) is now available (checked)

**Bridge.** Swap (C) bridges the two `backFrom` constants with M1's pointwise
`backFrom_bridge : FK.backFrom φ B p v = QuiverMutation.backFrom φ B p v`. It is proved by induction
on `p`, uses no axioms, and must be stated with fully qualified names. The proof of the unchanged
statement of `QuiverMutation.backFrom_neg_round` in `FKChain.lean` is then
`rw [← backFrom_bridge]; exact FK.backFrom_neg_round_of_scMutAcyclic hSC hskew hup ks l`. No `gMut`
rewrite is needed: `QuiverMutation.gMut` and `FK.gMut` unfold to the same term, so `exact` accepts
the goal.

This was compiled in scratchpad `M4SwapC.lean`, which imports both `FKChain` and `FK.Transition`:
* `backFrom_neg_round_swapC (hSC : FK.SCMutAcyclic) hskew hup ks l` proves the FKChain statement
  with axioms `[propext, Classical.choice, Quot.sound]` only;
* it is `rfl`-equal (proof irrelevance) to the existing `QuiverMutation.backFrom_neg_round`.

For M7 with (B)+(C):
1. Add `axiom cvec_signCoherent_mutationAcyclic : FK.SCMutAcyclic` (new file).
2. Put `backFrom_bridge` and `gMut_bridge` in `FKChain.lean` with fully qualified names (the M1
   pitfall).
3. Make `FKChain.lean` import `QuiverMutation.FK.Transition` (no cycle).
4. Replace the body of `backFrom_neg_round` as above.
5. Delete `hasGVecAt_backFrom` and `fuKeller_gvec_mutation`. Their only consumer is
   `backFrom_neg_round`; `ClusterIndex.lean` mentions the axiom only in a docstring (line 234),
   which then needs updating.

`FKChain.lean` still imports `Axioms.FuKeller` for `QuiverMutation.gMut` and the cluster-algebra
API used by its other lemmas.

### Notes for M5 (`FK/Transport.lean`)

* M5 is independent of M1–M4. The blueprint says it needs only `ClusterAlg`. Import
  `QuiverMutation.ClusterAlg`, which imports `GMat` and `Mathlib` and is outside the forbidden
  closure. **Do not** import `Axioms.FuKeller`, even though it is the natural home of the
  `HasGVecAt` consumers: it imports `ClusterAlg` and declares the axiom.
* If M5 needs `FK.isSkew_neg` or `SCBoth` lemmas, importing `FK.RootNZ` as well is harmless.

### Notes for M6 (`FK/Separation.lean`, `FK/Main.lean`)

* Import `FK.Transition` and M5's `FK.Transport`.
* **S9 from S4.** `gvec_transition_seq hskew hsc ks ks' l ℓ` is exactly the step from the S8 value
  at the seed `ks`, `fun i => gmat (mutateSeq ks B0) (ks.reverse ++ ks') i ℓ`, to the S8 value at
  `ks ++ [l]`, read through `gMut (mutateSeq ks B0) l`. To match the axiom's
  `gMut (clusOf B0 ks).s.B l g`, rewrite `(clusOf B0 ks).s.B = mutateSeq ks B0` (`clusOf_s`,
  `seedOf_B`, as in `FKChain.lean`).
* Sign-coherence for S8: `hsc.rootSC : RootSC B0` and `(hsc.mutSeq ks).rootSC : RootSC (mutateSeq ks B0)`.
  Skew-symmetry: `mutateSeq_isSkew ks hskew`.
* The hypothesis of the final theorem is `SCBoth B0`. For swap (A)/(B), get it from
  `scBoth_of_scMutAcyclic hSC hskew hacyc`. The axiom has `IsAcyclic B0`, not `UpperLabelled`, so
  `isAcyclic_of_upperLabelled` is not needed there.
* `gvec_transition` takes the root first and the neighbour `k` second. Its left side is the
  `G`-matrix of the root `mutate k R` along `k :: q`, not `mutateSeq`. `gvec_transition_seq` has
  already done the `mutateSeq_append` / `List.reverse_append` bookkeeping.
* Pitfalls seen in M4:
  * a bare `(... * G) i j` in a `show` needs the ascription `(… : Mat n)`;
  * `ring` cannot equate `pos (-1 * x)` with `pos (-x)` (different atoms), while `ring_nf`
    normalizes inside `pos` and can.

## M5: transport endomorphisms of `ℚ(x, y)` (done 2026-11-20)

File `lean/QuiverMutation/FK/Transport.lean` (440 lines; imports only `QuiverMutation.ClusterAlg`;
namespace `QuiverMutation.FK`). Written by the M5 agent; it was stopped (usage limit) after the file
was complete, and the acceptance checks below were run by the orchestrator.

**Construction** (blueprint route): `xkSubst k E` (`x_k ↦ E/x_k`, others fixed) for `E ≠ 0` free of
`x_k`: `sig0` (`AddMonoidAlgebra.lift`) into `Localization.Away E`, `sig = IsLocalization.Away.lift`,
`sig_sig` (involution) ⇒ `sig_bijective`; `iota : Away E → Amb` injective; `IsFractionRing.lift`.
`exchSubst B C k` is total (it is the identity when `B k k ≠ 0`); its `xinit` lemma needs `B k k = 0`.

**Interfaces** (exact):
```lean
noncomputable def exchPoly (B C : Mat n) (k : Fin n) : LPoly n
lemma exchPoly_ne_zero (B C : Mat n) (k : Fin n) : exchPoly B C k ≠ 0
noncomputable def exchSubst (B C : Mat n) (k : Fin n) : Amb n →+* Amb n
lemma exchSubst_xinit {B : Mat n} (C : Mat n) {k : Fin n} (hk : B k k = 0) (i : Fin n) :
    exchSubst B C k (xinit i) =
      if i = k then algebraMap (LPoly n) (Amb n) (exchPoly B C k) / xinit k else xinit i
lemma exchSubst_ymon (B C : Mat n) (k : Fin n) (h : Vec n) : exchSubst B C k (ymon h) = ymon h
noncomputable def clusSubst (B0 : Mat n) (ks : List (Fin n)) : Amb n →+* Amb n
lemma clusSubst_append_singleton (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) :
    clusSubst B0 (ks ++ [k]) = (clusSubst B0 ks).comp (exchSubst (seedOf B0 ks).B (seedOf B0 ks).C k)
theorem clusSubst_xinit {B0 : Mat n} (hskew : IsSkew B0) (ks) (i) : clusSubst B0 ks (xinit i) = (clusOf B0 ks).x i
theorem clusSubst_ymon (B0 : Mat n) (ks) (h : Vec n) : clusSubst B0 ks (ymon h) = ymon h
theorem clusOf_x_ne_zero {B0 : Mat n} (hskew : IsSkew B0) (ks) (i) : (clusOf B0 ks).x i ≠ 0
lemma clusOf_exch_eq {B0 : Mat n} (hskew : IsSkew B0) (ks) (k) :
    (clusOf B0 ks).exch k = clusSubst B0 ks (algebraMap (LPoly n) (Amb n) (exchPoly (seedOf B0 ks).B (seedOf B0 ks).C k))
theorem clusOf_exch_ne_zero {B0 : Mat n} (hskew : IsSkew B0) (ks) (k) : (clusOf B0 ks).exch k ≠ 0
theorem clusOf_append_pair {B0 : Mat n} (hskew : IsSkew B0) (ks) (k) : clusOf B0 (ks ++ [k, k]) = clusOf B0 ks
noncomputable def coefSubst (M : Mat n) (hM : IsUnit M.det) : Amb n →+* Amb n
theorem coefSubst_xinit (M) (hM) (i) : coefSubst M hM (xinit i) = xinit i
theorem coefSubst_ymon (M) (hM) (h : Vec n) : coefSubst M hM (ymon h) = ymon (M *ᵥ h)
noncomputable def transp (B0 : Mat n) (ks : List (Fin n)) (hC : IsUnit (seedOf B0 ks).C.det) : Amb n →+* Amb n :=
  (clusSubst B0 ks).comp (coefSubst _ hC)
theorem transp_xinit {B0} (hskew : IsSkew B0) (ks) (hC) (i) : transp B0 ks hC (xinit i) = (clusOf B0 ks).x i
theorem transp_ymon (B0) (ks) (hC) (h : Vec n) : transp B0 ks hC (ymon h) = ymon ((seedOf B0 ks).C *ᵥ h)
theorem transp_yhat_init {B0} (hskew : IsSkew B0) (ks) (hC) (j) :
    transp B0 ks hC ((clusOf (mutateSeq ks B0) []).yhat j) = (clusOf B0 ks).yhat j
```

**Deviations.** `clusOf_x_ne_zero`, `clusOf_exch_ne_zero`, `clusSubst_xinit`, `transp_xinit`,
`transp_yhat_init` assume `IsSkew B0` (the blueprint said "no hypotheses"). The involution needs
`b_kk = 0` along the path; for non-skew `B0` the statements are still true (transcendence argument)
but are not needed: M6 and the final theorem assume `IsSkew B0`. Extra: `clusOf_append_pair`
(`μ_k μ_k = id` on cluster seeds, skew `B0`), useful for `clusOf_append_reverse` in M6.

**Acceptance.** `lake build QuiverMutation.FK.Transport` succeeds with no warnings from the file; no
`sorry`/`admit`/`native_decide`/`axiom`; `Lean.collectAxioms` over all 182 `QuiverMutation.FK.*`
constants (M1–M5, incl. internal) gives a subset of `[propext, Classical.choice, Quot.sound]`; the
closure of `FK.Transport` + `FK.Transition` contains none of `Axioms.FuKeller`, `FKChain`,
`ClusterIndex`, `ClusterCat`.

**For M6.** Use `clusOf_append_pair` for `clusOf_append_reverse`; nonvanishing hypotheses in
`yhat_mutate`/`exch_eq_yhat` come from `clusOf_x_ne_zero`/`clusOf_exch_ne_zero`; `transp_xinit`,
`transp_ymon`, `transp_yhat_init` are the base case of `transp_clusOf`.
