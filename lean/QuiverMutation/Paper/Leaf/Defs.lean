import QuiverMutation.Seeds

/-!
# Paper §7 (leaf reduction): the quiver `B̂_v` and the leaf-row lemma

"Recognizing mutation-acyclic quivers in polynomial time", new Section 7
(`docs/dyadic-descent/leaf/LEAF-PROOF.md` §1–§2).

* `Paper.leafExt B r : Mat (n+1)`: `B` with a new vertex `w = 0` (old vertex `j` becomes `j.succ`),
  whose row is `r` (`b_{w, j} = r_j`) and whose column is `-r`.
* `Paper.leaf B v = leafExt B (3 e_v)`: the quiver `B̂_v` (three arrows `w → v`, `b̂_{wv} = 3`).
* `Leaf.mutateSeq_map_succ_leafExt` (**leaf-row lemma**, LEAF-PROOF §2 "Observation"): mutating at old
  vertices only, the row of `w` follows the frozen-row rule of `Seed.mutate`
  (`Leaf.rowMutSeq`); with `Leaf.seedOf_C_row` the row of `w` is `3 •` a row of the `C`-matrix.
-/

namespace QuiverMutation.Paper

open Matrix

variable {n : ℕ}

/-- `B` with a new vertex `w = 0` whose row is `r` and whose column is `-r` (old vertex `j` is
`j.succ`). -/
def leafExt (B : Mat n) (r : Vec n) : Mat (n + 1) := fun i j =>
  Fin.cases (motive := fun _ => ℤ)
    (Fin.cases (motive := fun _ => ℤ) 0 r j)
    (fun a => Fin.cases (motive := fun _ => ℤ) (-r a) (fun b => B a b) j) i

/-- **The quiver `B̂_v`** (Paper §7, Notation): `B` with one new vertex `w` (index `0`; old vertex `j`
is `j.succ`) and three arrows `w → v`: `b̂_{wv} = 3`, `b̂_{vw} = -3`, `b̂_{wk} = 0` for `k ≠ v`. -/
def leaf (B : Mat n) (v : Fin n) : Mat (n + 1) := leafExt B fun j => if j = v then 3 else 0

section Basic

variable (B : Mat n) (r : Vec n)

@[simp] lemma leafExt_zero_zero : leafExt B r 0 0 = 0 := rfl
@[simp] lemma leafExt_zero_succ (j : Fin n) : leafExt B r 0 j.succ = r j := rfl
@[simp] lemma leafExt_succ_zero (i : Fin n) : leafExt B r i.succ 0 = -r i := rfl
@[simp] lemma leafExt_succ_succ (i j : Fin n) : leafExt B r i.succ j.succ = B i j := rfl

lemma leaf_eq (v : Fin n) : leaf B v = leafExt B fun j => if j = v then 3 else 0 := rfl

end Basic

namespace Leaf

/-- The frozen-row rule (the rule of `Seed.mutate` for one row `r` of `C`). -/
def rowMut (k : Fin n) (B : Mat n) (r : Vec n) : Vec n := fun j =>
  if j = k then -r j else r j + pos (r k) * pos (B k j) - pos (-r k) * pos (-B k j)

/-- The frozen-row rule along a mutation sequence. -/
def rowMutSeq : List (Fin n) → Mat n → Vec n → Vec n
  | [], _, r => r
  | k :: ks, B, r => rowMutSeq ks (mutate k B) (rowMut k B r)

@[simp] lemma rowMutSeq_nil (B : Mat n) (r : Vec n) : rowMutSeq [] B r = r := rfl

@[simp] lemma rowMutSeq_cons (k : Fin n) (ks : List (Fin n)) (B : Mat n) (r : Vec n) :
    rowMutSeq (k :: ks) B r = rowMutSeq ks (mutate k B) (rowMut k B r) := rfl

lemma isSkew_leafExt {B : Mat n} (hB : IsSkew B) (r : Vec n) : IsSkew (leafExt B r) := by
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · rfl
  · simp only [leafExt_zero_succ, leafExt_succ_zero]
  · simp only [leafExt_zero_succ, leafExt_succ_zero, neg_neg]
  · simp only [leafExt_succ_succ]; exact hB a b

/-- **One step of the leaf-row lemma.** Mutation at an old vertex `k` changes the row of `w` by the
frozen-row rule. -/
theorem mutate_succ_leafExt {B : Mat n} (hB : IsSkew B) (k : Fin n) (r : Vec n) :
    mutate k.succ (leafExt B r) = leafExt (mutate k B) (rowMut k B r) := by
  funext i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · simp only [mutate, leafExt_zero_zero, (Fin.succ_ne_zero k).symm, or_self, if_false,
      leafExt_zero_succ, leafExt_succ_zero, neg_neg]
    ring
  · simp only [mutate, leafExt_zero_succ, leafExt_zero_succ, leafExt_succ_succ, rowMut,
      (Fin.succ_ne_zero k).symm, false_or, Fin.succ_inj]
  · simp only [mutate, leafExt_succ_zero, leafExt_succ_succ, rowMut,
      (Fin.succ_ne_zero k).symm, or_false, Fin.succ_inj]
    by_cases hak : a = k
    · simp [hak]
    · simp only [hak, if_false, hB a k, neg_neg]
      ring
  · simp only [mutate, leafExt_succ_succ, Fin.succ_inj]

/-- **The leaf-row lemma** (LEAF-PROOF §2, Observation): mutating `leafExt B r` at old vertices
along `ks` gives `leafExt (mutateSeq ks B) (rowMutSeq ks B r)`. -/
theorem mutateSeq_map_succ_leafExt (ks : List (Fin n)) {B : Mat n} (hB : IsSkew B) (r : Vec n) :
    mutateSeq (ks.map Fin.succ) (leafExt B r) = leafExt (mutateSeq ks B) (rowMutSeq ks B r) := by
  induction ks generalizing B r with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons, mutateSeq_cons, mutate_succ_leafExt hB, ih (mutate_isSkew hB)]
    rfl

/-- Rows of the `C`-matrix follow the frozen-row rule. -/
theorem foldl_seed_C_row (ks : List (Fin n)) (t : Seed n) (i : Fin n) :
    (ks.foldl (fun t k => t.mutate k) t).C i = rowMutSeq ks t.B (t.C i) := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih =>
    rw [List.foldl_cons, ih]
    rfl

/-- Row `i` of the `C`-matrix of `seedOf B0 ks` is `rowMutSeq ks B0 e_i`. -/
theorem seedOf_C_row (B0 : Mat n) (ks : List (Fin n)) (i : Fin n) :
    (seedOf B0 ks).C i = rowMutSeq ks B0 (fun j => (1 : Mat n) i j) :=
  foldl_seed_C_row ks _ i

lemma pos_mul_of_nonneg {c : ℤ} (hc : 0 ≤ c) (x : ℤ) : pos (c * x) = c * pos x := by
  simp only [pos]; rw [mul_max_of_nonneg _ _ hc, mul_zero]

/-- The frozen-row rule is positively homogeneous. -/
lemma rowMut_smul {c : ℤ} (hc : 0 ≤ c) (k : Fin n) (B : Mat n) (r : Vec n) :
    rowMut k B (c • r) = c • rowMut k B r := by
  funext j
  simp only [rowMut, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · ring
  · rw [pos_mul_of_nonneg hc, show -(c * r k) = c * -r k by ring, pos_mul_of_nonneg hc]; ring

lemma rowMutSeq_smul {c : ℤ} (hc : 0 ≤ c) (ks : List (Fin n)) (B : Mat n) (r : Vec n) :
    rowMutSeq ks B (c • r) = c • rowMutSeq ks B r := by
  induction ks generalizing B r with
  | nil => rfl
  | cons k ks ih => rw [rowMutSeq_cons, rowMut_smul hc, ih]; rfl

/-- The frozen-row rule fixes a row vanishing at `k`. -/
lemma rowMut_of_eq_zero {k : Fin n} (B : Mat n) {r : Vec n} (hk : r k = 0) : rowMut k B r = r := by
  funext j
  simp only [rowMut, hk, pos, neg_zero, max_self, zero_mul, add_zero, sub_zero]
  split_ifs with h
  · rw [h, hk, neg_zero]
  · rfl

/-- Mutation at `w` reverses the arrows at `w` when its row is sign-coherent. -/
theorem mutate_zero_leafExt (B : Mat n) {r : Vec n} (hr : ∀ i j, 0 ≤ r i * r j) :
    mutate 0 (leafExt B r) = leafExt B (-r) := by
  funext i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · simp [mutate]
  · simp [mutate]
  · simp [mutate]
  · simp only [mutate, leafExt_succ_succ, leafExt_succ_zero, leafExt_zero_succ, Fin.succ_ne_zero,
      or_self, if_false, neg_neg]
    have h := hr a b
    simp only [pos]
    rcases lt_trichotomy (r a) 0 with ha | ha | ha
    · have hb : r b ≤ 0 := by nlinarith
      rw [max_eq_right (le_of_lt ha), max_eq_right hb]; ring
    · rw [ha]; simp
    · have hb : 0 ≤ r b := by nlinarith
      rw [max_eq_right (by linarith : -r a ≤ 0), max_eq_right (by linarith : -r b ≤ 0)]; ring

/-- `leafExt` of an upper labelled matrix with a nonnegative row is upper labelled (`w = 0` is a
source). -/
theorem upperLabelled_leafExt {B : Mat n} (hB : UpperLabelled B) {r : Vec n} (hr : ∀ j, 0 ≤ r j) :
    UpperLabelled (leafExt B r) := by
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp
    | succ b => simpa using hr b
  | succ a =>
    induction j using Fin.cases with
    | zero => exact absurd hij (by simp [Fin.lt_def])
    | succ b => simpa using hB a b (Fin.succ_lt_succ_iff.1 hij)

/-- The permutation of `Fin (n+1)` fixing `w = 0` and acting by `π` on the old vertices. -/
def extPerm (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, π)

@[simp] lemma extPerm_zero (π : Equiv.Perm (Fin n)) : extPerm π 0 = 0 := by simp [extPerm]

@[simp] lemma extPerm_succ (π : Equiv.Perm (Fin n)) (j : Fin n) : extPerm π j.succ = (π j).succ := by
  simp [extPerm]

theorem relabel_leafExt (π : Equiv.Perm (Fin n)) (B : Mat n) (r : Vec n) :
    relabel (extPerm π) (leafExt B r) = leafExt (relabel π B) fun j => r (π j) := by
  funext i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;> simp

theorem relabel_leaf (π : Equiv.Perm (Fin n)) (B : Mat n) (v : Fin n) :
    relabel (extPerm π) (leaf B v) = leaf (relabel π B) (π.symm v) := by
  rw [leaf, relabel_leafExt, leaf]
  congr 1
  funext j
  simp only [Equiv.eq_symm_apply]

end Leaf

end QuiverMutation.Paper
