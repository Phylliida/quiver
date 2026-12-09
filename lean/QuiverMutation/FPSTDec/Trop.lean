import QuiverMutation.SignCoh.Facet
import QuiverMutation.Seeds

/-!
# Tropical mutation maps

Notes: `docs/formalization-survey/fpdec/THEOREM-S-PLAN.md` §A; astraprover's proof of Theorem S
(`docs/prover-prompts-2026-12-08/P1-PROOF.md` §1).

For a mutation at `k` of `B`, the tropical map `trop B k : ℤⁿ → ℤⁿ` is `(hx)_k = -x_k`,
`(hx)_j = x_j + [x_k]₊[b_kj]₊ - [-x_k]₊[-b_kj]₊` (`= x_j + [b_kj]₊ x_k - b_kj min(0, x_k)`); it is the rule by which
each row of the principal-coefficient `C`-matrix changes (`Seed.mutate`). `tropSeq B ks` composes these along a
mutation sequence.

* `trop_trop`: `trop (μ_k B) k ∘ trop B k = id`; `tropSeq_reverse`.
* `tropSeq_neg`: `tropSeq B ks (-x) = -tropSeq (-B) ks x`.
* `tropSeq_relabel`: compatibility with relabelling.
* **`tropSeq_linear`**: on the nonnegative orthant, `tropSeq B ks x = Cᵀ x` with `C = (seedOf B ks).C`
  (sign-coherence of `c`-vectors, `SignCoh.rootSC_of_isSkew`).
* `det_seedOf_C`: `det C = (-1)^{|ks|}`.
-/

namespace QuiverMutation.FPSTDec

open Matrix QuiverMutation

variable {n : ℕ}

/-- The tropical mutation map at `k`. -/
def trop (B : Mat n) (k : Fin n) (x : Fin n → ℤ) : Fin n → ℤ := fun j =>
  if j = k then -x k else x j + pos (x k) * pos (B k j) - pos (-x k) * pos (-B k j)

/-- The tropical map along a mutation sequence (left to right). -/
def tropSeq : Mat n → List (Fin n) → (Fin n → ℤ) → (Fin n → ℤ)
  | _, [], x => x
  | B, k :: ks, x => tropSeq (mutate k B) ks (trop B k x)

@[simp] lemma tropSeq_nil (B : Mat n) (x : Fin n → ℤ) : tropSeq B [] x = x := rfl

@[simp] lemma tropSeq_cons (B : Mat n) (k : Fin n) (ks : List (Fin n)) (x : Fin n → ℤ) :
    tropSeq B (k :: ks) x = tropSeq (mutate k B) ks (trop B k x) := rfl

lemma tropSeq_append (B : Mat n) (ks ks' : List (Fin n)) (x : Fin n → ℤ) :
    tropSeq B (ks ++ ks') x = tropSeq (mutateSeq ks B) ks' (tropSeq B ks x) := by
  induction ks generalizing B x with
  | nil => rfl
  | cons k ks ih => simp [ih]

lemma pos_sub_pos_neg' (x : ℤ) : pos x - pos (-x) = x := by unfold pos; omega

lemma trop_trop (B : Mat n) (k : Fin n) (x : Fin n → ℤ) : trop (mutate k B) k (trop B k x) = x := by
  funext j
  by_cases hj : j = k
  · subst hj; simp [trop]
  · simp only [trop, if_neg hj, if_true, mutate, true_or, neg_neg]; ring

lemma tropSeq_reverse (B : Mat n) (ks : List (Fin n)) (x : Fin n → ℤ) :
    tropSeq (mutateSeq ks B) ks.reverse (tropSeq B ks x) = x := by
  induction ks generalizing B x with
  | nil => rfl
  | cons k ks ih =>
    have e1 : tropSeq B (k :: ks) x = tropSeq (mutate k B) ks (trop B k x) := rfl
    have e2 : mutateSeq (k :: ks) B = mutateSeq ks (mutate k B) := rfl
    rw [List.reverse_cons, tropSeq_append, e1, e2, ih, mutateSeq_reverse]
    exact trop_trop B k x

lemma trop_fix (B : Mat n) (k : Fin n) {x : Fin n → ℤ} (hx : x k = 0) : trop B k x = x := by
  funext j
  by_cases hj : j = k
  · subst hj; simp [trop, hx]
  · simp [trop, hj, hx, pos]

lemma mutate_neg' (k : Fin n) (B : Mat n) : mutate k (-B) = -mutate k B := by
  ext i j; unfold mutate; simp only [neg_apply]; split_ifs <;> simp only [neg_neg, pos] <;> ring

lemma trop_neg (B : Mat n) (k : Fin n) (x : Fin n → ℤ) : trop B k (-x) = -trop (-B) k x := by
  funext j
  by_cases hj : j = k
  · subst hj; simp [trop]
  · simp only [trop, if_neg hj, Pi.neg_apply, neg_apply, neg_neg]; ring

lemma tropSeq_neg (B : Mat n) (ks : List (Fin n)) (x : Fin n → ℤ) :
    tropSeq B ks (-x) = -tropSeq (-B) ks x := by
  induction ks generalizing B x with
  | nil => rfl
  | cons k ks ih => simp only [tropSeq_cons, trop_neg, ih, mutate_neg']

lemma trop_relabel (π : Equiv.Perm (Fin n)) (B : Mat n) (k : Fin n) (x : Fin n → ℤ) :
    trop (relabel π B) k (x ∘ π) = (trop B (π k) x) ∘ π := by
  funext j
  simp only [trop, Function.comp_apply, relabel_apply, π.injective.eq_iff]

lemma tropSeq_relabel (π : Equiv.Perm (Fin n)) (B : Mat n) (ks : List (Fin n)) (x : Fin n → ℤ) :
    tropSeq (relabel π B) ks (x ∘ π) = (tropSeq B (ks.map π) x) ∘ π := by
  induction ks generalizing B x with
  | nil => rfl
  | cons k ks ih =>
    simp only [tropSeq_cons, List.map_cons, trop_relabel, ← relabel_mutate]
    exact ih _ _

/-! ### Linearity on the nonnegative orthant -/

lemma seedOf_snoc (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) :
    seedOf B0 (ks ++ [k]) = (seedOf B0 ks).mutate k := by
  simp [seedOf, List.foldl_append]

lemma sum_mul_pos_of_nonneg {x c : Fin n → ℤ} (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, 0 ≤ c i) :
    ∑ i, x i * pos (c i) = pos (∑ i, x i * c i) := by
  have h1 : ∀ i, pos (c i) = c i := fun i => by unfold pos; exact max_eq_left (hc i)
  simp only [h1]
  unfold pos; exact (max_eq_left (Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hc i))).symm

lemma sum_mul_pos_neg_of_nonneg {x c : Fin n → ℤ} (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, 0 ≤ c i) :
    ∑ i, x i * pos (-c i) = pos (-∑ i, x i * c i) := by
  have h1 : ∀ i, pos (-c i) = 0 := fun i => by unfold pos; have := hc i; omega
  simp only [h1, mul_zero, Finset.sum_const_zero]
  unfold pos; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_nonneg (hx i) (hc i); omega

/-- **Linearity on the nonnegative orthant** (sign-coherence): `tropSeq B ks x = Cᵀ x` for `x ≥ 0`. -/
theorem tropSeq_linear {B : Mat n} (hB : IsSkew B) (ks : List (Fin n)) {x : Fin n → ℤ}
    (hx : ∀ i, 0 ≤ x i) : tropSeq B ks x = fun j => ∑ i, x i * (seedOf B ks).C i j := by
  induction ks using List.reverseRecOn with
  | nil =>
    funext j
    simp [seedOf, Matrix.one_apply]
  | append_singleton ks k ih =>
    rw [tropSeq_append, ih, seedOf_snoc]
    simp only [tropSeq_cons, tropSeq_nil]
    have hBt : (seedOf B ks).B = mutateSeq ks B := seedOf_B B ks
    funext j
    have hsc := SignCoh.rootSC_of_isSkew hB ks k
    simp only [trop, Seed.mutate, hBt]
    by_cases hj : j = k
    · subst hj; simp only [if_true]; rw [← Finset.sum_neg_distrib]; congr 1; funext i; ring
    · have hs : ∀ (y : Fin n → ℤ) (p : ℤ), ∑ i, x i * (y i * p) = (∑ i, x i * y i) * p := by
        intro y p; rw [Finset.sum_mul]; congr 1; funext i; ring
      simp only [if_neg hj, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs]
      rcases hsc with hc | hc
      · rw [sum_mul_pos_of_nonneg hx hc, sum_mul_pos_neg_of_nonneg hx hc]
      · have hc' : ∀ i, 0 ≤ -(seedOf B ks).C i k := fun i => by have := hc i; omega
        have e1 := sum_mul_pos_of_nonneg hx hc'
        have e2 := sum_mul_pos_neg_of_nonneg hx hc'
        simp only [neg_neg, Finset.sum_neg_distrib, mul_neg] at e1 e2
        rw [e1, e2]

/-! ### The determinant of the `C`-matrix -/

/-- The elementary matrix of a `C`-matrix mutation with column sign `s`. -/
def emat (s : ℤ) (k : Fin n) (B : Mat n) : Mat n :=
  1 + replicateCol Unit (Pi.single k (1 : ℤ)) * replicateRow Unit (fun j => if j = k then -2 else pos (s * B k j))

lemma det_emat (s : ℤ) (k : Fin n) (B : Mat n) : (emat s k B).det = -1 := by
  rw [emat, det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, Pi.single_apply]

lemma emat_apply (s : ℤ) (k : Fin n) (B : Mat n) (i j : Fin n) :
    emat s k B i j = (if i = j then 1 else 0) + (if i = k then (if j = k then -2 else pos (s * B k j)) else 0) := by
  simp [emat, replicateCol, replicateRow, Matrix.mul_apply, Pi.single_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma mutate_C_eq_mul' (t : Seed n) (k : Fin n) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hsign : ∀ i, 0 ≤ s * t.C i k) : (t.mutate k).C = t.C * emat s k t.B := by
  ext i j
  simp only [Seed.mutate, Matrix.mul_apply, emat_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h := hsign i
  by_cases hj : j = k
  · subst hj; simp; ring
  · simp only [if_neg hj]
    unfold pos
    rcases hs with rfl | rfl
    · have : 0 ≤ t.C i k := by simpa using h
      rw [max_eq_left this, max_eq_right (by linarith : -t.C i k ≤ 0)]; simp
    · have : t.C i k ≤ 0 := by simpa using h
      rw [max_eq_right this, max_eq_left (by linarith : 0 ≤ -t.C i k)]; simp

/-- `det C = (-1)^{|ks|}` for the principal-coefficient `C`-matrix (sign-coherence). -/
theorem det_seedOf_C {B : Mat n} (hB : IsSkew B) (ks : List (Fin n)) :
    (seedOf B ks).C.det = (-1) ^ ks.length := by
  induction ks using List.reverseRecOn with
  | nil => simp [seedOf]
  | append_singleton ks k ih =>
    rw [seedOf_snoc, List.length_append, List.length_singleton, pow_succ]
    rcases SignCoh.rootSC_of_isSkew hB ks k with hc | hc
    · rw [mutate_C_eq_mul' _ k (Or.inl rfl) (fun i => by simpa using hc i), det_mul, det_emat, ih]
    · rw [mutate_C_eq_mul' _ k (Or.inr rfl) (fun i => by have := hc i; linarith), det_mul, det_emat, ih]

end QuiverMutation.FPSTDec
