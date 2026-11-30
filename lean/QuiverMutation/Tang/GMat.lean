import QuiverMutation.Basic
import QuiverMutation.ReflClass

/-!
# Mutation on arbitrary index types (Track Q, milestone Q0)

Tang, *Undecidability of quiver mutation equivalence* (arXiv 2611.00158v2), §4 (first half), plus the
general facts used in §§5–7. See `docs/tang-undecidability/BLUEPRINT-Q.md`, §2 intro and §2.1.

* `corr x y = [x]₊[y]₊ − [−x]₊[−y]₊` and its elementary facts (c1)–(c7).
* `gmutate`, `gmutateSeq`, `grelabel`, `GIsSkew`, `GMutEquiv`: the notions of `QuiverMutation.Basic`
  and `ReflClass` on an arbitrary index type; `mutate_eq_gmutate` is `rfl`, and
  `mutEquiv_reindex_iff` transfers `GMutEquiv` to `MutEquiv` on `Fin N`.
* (T1)–(T4) kernel transport and charge conservation: `budget`, `transport`, the identity
  `μ_k B = Fᵀ B F` (`gmutate_eq_FT_mul_mul`, after `NZ.mutate_eq_transpose_mul_mul`, re-proved here
  without importing `NZ`), `mulVec_gmutate_transport`, `budget_gmutate_transport`, `transport_transport`.
* (T5) zero-entry commutation, (T6) double mutation, (T7) locality, (T8) the shift lemma.

All definitions are computable.
-/

namespace Tang

open QuiverMutation Matrix

/-! ### The correction term -/

section Corr

/-- The mutation correction `[x]₊[y]₊ − [−x]₊[−y]₊`. -/
def corr (x y : ℤ) : ℤ := pos x * pos y - pos (-x) * pos (-y)

lemma pos_nonneg (x : ℤ) : 0 ≤ pos x := le_max_right _ _

lemma pos_of_nonneg {x : ℤ} (h : 0 ≤ x) : pos x = x := max_eq_left h

lemma pos_of_nonpos {x : ℤ} (h : x ≤ 0) : pos x = 0 := max_eq_right h

@[simp] lemma pos_zero : pos 0 = 0 := pos_of_nonneg le_rfl

lemma pos_sub_pos_neg (x : ℤ) : pos x - pos (-x) = x := by
  rcases le_total 0 x with h | h
  · rw [pos_of_nonneg h, pos_of_nonpos (neg_nonpos.mpr h)]; ring
  · rw [pos_of_nonpos h, pos_of_nonneg (neg_nonneg.mpr h)]; ring

lemma pos_add_pos_neg (x : ℤ) : pos x + pos (-x) = |x| := by
  rcases le_total 0 x with h | h
  · rw [pos_of_nonneg h, pos_of_nonpos (neg_nonpos.mpr h), abs_of_nonneg h]; ring
  · rw [pos_of_nonpos h, pos_of_nonneg (neg_nonneg.mpr h), abs_of_nonpos h]; ring

lemma pos_mul_of_nonneg {a : ℤ} (ha : 0 ≤ a) (x : ℤ) : pos (a * x) = a * pos x := by
  rcases le_total 0 x with h | h
  · rw [pos_of_nonneg h, pos_of_nonneg (mul_nonneg ha h)]
  · rw [pos_of_nonpos h, pos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h), mul_zero]

/-- (c1) -/
lemma corr_neg_neg (x y : ℤ) : corr (-x) (-y) = -corr x y := by
  simp only [corr, neg_neg]; ring

/-- (c7) Tang §4, line 457. -/
lemma corr_eq (x y : ℤ) : corr x y = pos x * y + x * pos (-y) := by
  have hx := pos_sub_pos_neg x
  have hy := pos_sub_pos_neg y
  simp only [corr]
  rcases le_total 0 x with h | h
  · rw [pos_of_nonpos (neg_nonpos.mpr h)] at hx ⊢
    have : pos x = x := by linarith
    rw [this]; nlinarith [hy]
  · rw [pos_of_nonpos h] at hx ⊢
    have : pos (-x) = -x := by linarith
    rw [this]; nlinarith [hy]

/-- (c7′) The form used in `NZ.lean` (sign `s = 1`). -/
lemma corr_eq' (x y : ℤ) : corr x y = x * pos y + pos (-x) * y := by
  have hx := pos_sub_pos_neg x
  have hy := pos_sub_pos_neg y
  rw [corr_eq]
  rcases le_total 0 x with h | h
  · rw [pos_of_nonpos (neg_nonpos.mpr h)] at hx ⊢
    have : pos x = x := by linarith
    rw [this]; nlinarith [hy]
  · rw [pos_of_nonpos h] at hx ⊢
    have : pos (-x) = -x := by linarith
    rw [this]; nlinarith [hy]

/-- (c2) -/
lemma corr_add_corr_neg (x y : ℤ) : corr x y + corr x (-y) = x * |y| := by
  rw [corr_eq, corr_eq, neg_neg, ← pos_add_pos_neg y]; ring

/-- (c3) -/
lemma dvd_corr (x y : ℤ) : x ∣ corr x y := by
  rcases le_total 0 x with h | h
  · refine ⟨pos y, ?_⟩
    rw [corr, pos_of_nonneg h, pos_of_nonpos (neg_nonpos.mpr h)]; ring
  · refine ⟨pos (-y), ?_⟩
    rw [corr, pos_of_nonpos h, pos_of_nonneg (neg_nonneg.mpr h)]; ring

/-- (c4) -/
@[simp] lemma corr_zero_left (y : ℤ) : corr 0 y = 0 := by simp [corr]

/-- (c4) -/
@[simp] lemma corr_zero_right (x : ℤ) : corr x 0 = 0 := by simp [corr]

/-- (c5) -/
lemma corr_neg_self (x : ℤ) : corr x (-x) = 0 := by
  simp only [corr, neg_neg]; ring

/-- (c6) -/
lemma corr_mul_mul {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℤ) :
    corr (a * x) (b * y) = a * b * corr x y := by
  simp only [corr, ← mul_neg, pos_mul_of_nonneg ha, pos_mul_of_nonneg hb]; ring

end Corr

/-! ### Mutation on an arbitrary index type -/

section Basic

variable {ι : Type*}

/-- Skew-symmetry on an arbitrary index type. -/
def GIsSkew (B : Matrix ι ι ℤ) : Prop := ∀ i j, B j i = -B i j

/-- Relabelling: position `a` of `grelabel π B` is vertex `π a` of `B`. -/
def grelabel (π : Equiv.Perm ι) (B : Matrix ι ι ℤ) : Matrix ι ι ℤ := B.submatrix π π

@[simp] lemma grelabel_apply (π : Equiv.Perm ι) (B : Matrix ι ι ℤ) (a b : ι) :
    grelabel π B a b = B (π a) (π b) := rfl

lemma grelabel_grelabel (σ τ : Equiv.Perm ι) (B : Matrix ι ι ℤ) :
    grelabel τ (grelabel σ B) = grelabel (τ.trans σ) B := rfl

@[simp] lemma grelabel_one (B : Matrix ι ι ℤ) : grelabel 1 B = B := rfl

lemma grelabel_symm (σ : Equiv.Perm ι) (B : Matrix ι ι ℤ) : grelabel σ.symm (grelabel σ B) = B := by
  ext a b; simp

lemma GIsSkew.diag {B : Matrix ι ι ℤ} (hB : GIsSkew B) (i : ι) : B i i = 0 := by
  have := hB i i; omega

variable [DecidableEq ι]

/-- Matrix mutation at `k` on an arbitrary index type (same body as `QuiverMutation.mutate`). -/
def gmutate (k : ι) (B : Matrix ι ι ℤ) : Matrix ι ι ℤ := fun i j =>
  if i = k ∨ j = k then -B i j
  else B i j + pos (B i k) * pos (B k j) - pos (-B i k) * pos (-B k j)

/-- Mutation along a word, letters applied from left to right. -/
def gmutateSeq (ks : List ι) (B : Matrix ι ι ℤ) : Matrix ι ι ℤ := ks.foldl (fun B k => gmutate k B) B

/-- Mutation equivalence up to relabelling on an arbitrary index type. -/
def GMutEquiv (B B' : Matrix ι ι ℤ) : Prop :=
  ∃ (ks : List ι) (π : Equiv.Perm ι), gmutateSeq ks B = grelabel π B'

theorem mutate_eq_gmutate {n : ℕ} (k : Fin n) (B : Mat n) : mutate k B = gmutate k B := rfl

theorem mutateSeq_eq_gmutateSeq {n : ℕ} (ks : List (Fin n)) (B : Mat n) :
    mutateSeq ks B = gmutateSeq ks B := rfl

lemma gmutate_apply (k : ι) (B : Matrix ι ι ℤ) (i j : ι) :
    gmutate k B i j = if i = k ∨ j = k then -B i j else B i j + corr (B i k) (B k j) := by
  unfold gmutate corr; split_ifs <;> ring

@[simp] lemma gmutate_apply_left (k : ι) (B : Matrix ι ι ℤ) (j : ι) : gmutate k B k j = -B k j := by
  simp [gmutate]

@[simp] lemma gmutate_apply_right (k : ι) (B : Matrix ι ι ℤ) (i : ι) : gmutate k B i k = -B i k := by
  simp [gmutate]

theorem gmutate_apply_of_ne {k i j : ι} (hi : i ≠ k) (hj : j ≠ k) (B : Matrix ι ι ℤ) :
    gmutate k B i j = B i j + corr (B i k) (B k j) := by
  rw [gmutate_apply, if_neg (by tauto)]

/-- Mutation is an involution. -/
@[simp] theorem gmutate_gmutate (k : ι) (B : Matrix ι ι ℤ) : gmutate k (gmutate k B) = B := by
  ext i j
  by_cases h : i = k ∨ j = k
  · simp [gmutate, h]
  · have hi : i ≠ k := fun e => h (Or.inl e)
    have hj : j ≠ k := fun e => h (Or.inr e)
    simp only [gmutate, if_false, hi, hj, false_or, or_false, if_true, neg_neg]
    ring

theorem GIsSkew.gmutate {B : Matrix ι ι ℤ} (hB : GIsSkew B) (k : ι) : GIsSkew (gmutate k B) := by
  intro i j
  have hii : ∀ x, B x x = 0 := hB.diag
  simp only [Tang.gmutate]
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst hi hj; simp [hii]
  · subst hi; simp [hj, hB i j]
  · subst hj; simp [hi, hB j i]
  · have h1 : ¬ (j = k ∨ i = k) := by tauto
    have h2 : ¬ (i = k ∨ j = k) := by tauto
    rw [if_neg h1, if_neg h2]
    conv_lhs => rw [hB i j, hB i k, hB k j]
    simp only [neg_neg]
    ring

@[simp] lemma gmutateSeq_nil (B : Matrix ι ι ℤ) : gmutateSeq [] B = B := rfl

@[simp] lemma gmutateSeq_cons (k : ι) (ks : List ι) (B : Matrix ι ι ℤ) :
    gmutateSeq (k :: ks) B = gmutateSeq ks (gmutate k B) := rfl

theorem gmutateSeq_append (ks ls : List ι) (B : Matrix ι ι ℤ) :
    gmutateSeq (ks ++ ls) B = gmutateSeq ls (gmutateSeq ks B) := by
  simp [gmutateSeq, List.foldl_append]

lemma gmutateSeq_concat (ks : List ι) (k : ι) (B : Matrix ι ι ℤ) :
    gmutateSeq (ks ++ [k]) B = gmutate k (gmutateSeq ks B) := by
  rw [gmutateSeq_append]; rfl

@[simp] theorem gmutateSeq_reverse (ks : List ι) (B : Matrix ι ι ℤ) :
    gmutateSeq ks.reverse (gmutateSeq ks B) = B := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.reverse_cons, gmutateSeq_append, gmutateSeq_cons, gmutateSeq_nil, ih,
      gmutate_gmutate]

theorem GIsSkew.gmutateSeq {B : Matrix ι ι ℤ} (hB : GIsSkew B) (ks : List ι) :
    GIsSkew (gmutateSeq ks B) := by
  induction ks generalizing B with
  | nil => exact hB
  | cons k ks ih => exact ih (hB.gmutate k)

/-- Mutation commutes with relabelling. -/
theorem grelabel_gmutate (π : Equiv.Perm ι) (k : ι) (B : Matrix ι ι ℤ) :
    grelabel π (gmutate (π k) B) = gmutate k (grelabel π B) := by
  ext a b
  simp only [grelabel_apply, gmutate, π.injective.eq_iff]

theorem grelabel_gmutateSeq (π : Equiv.Perm ι) (ks : List ι) (B : Matrix ι ι ℤ) :
    grelabel π (gmutateSeq (ks.map π) B) = gmutateSeq ks (grelabel π B) := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih => simp [ih, grelabel_gmutate]

theorem GMutEquiv.refl (B : Matrix ι ι ℤ) : GMutEquiv B B := ⟨[], 1, rfl⟩

theorem GMutEquiv.symm {B B' : Matrix ι ι ℤ} (h : GMutEquiv B B') : GMutEquiv B' B := by
  obtain ⟨ks, π, hks⟩ := h
  refine ⟨ks.reverse.map π, π.symm, ?_⟩
  rw [← grelabel_symm π (gmutateSeq _ B'), grelabel_gmutateSeq, ← hks, gmutateSeq_reverse]

theorem GMutEquiv.trans {B B' B'' : Matrix ι ι ℤ} (h1 : GMutEquiv B B') (h2 : GMutEquiv B' B'') :
    GMutEquiv B B'' := by
  obtain ⟨ks, π, hks⟩ := h1
  obtain ⟨ls, τ, hls⟩ := h2
  refine ⟨ks ++ ls.map π.symm, π.trans τ, ?_⟩
  rw [gmutateSeq_append, hks, ← grelabel_gmutateSeq, List.map_map]
  have : (π ∘ π.symm) = id := by funext x; simp
  rw [this, List.map_id, hls, grelabel_grelabel]

/-! ### Transfer to `Fin N` -/

theorem reindex_gmutate {N : ℕ} (e : ι ≃ Fin N) (k : ι) (B : Matrix ι ι ℤ) :
    reindex e e (gmutate k B) = mutate (e k) (reindex e e B) := by
  ext a b
  simp only [reindex_apply, submatrix_apply, mutate, gmutate, Equiv.symm_apply_apply,
    Equiv.symm_apply_eq]

theorem reindex_gmutateSeq {N : ℕ} (e : ι ≃ Fin N) (ks : List ι) (B : Matrix ι ι ℤ) :
    reindex e e (gmutateSeq ks B) = mutateSeq (ks.map e) (reindex e e B) := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih =>
    rw [gmutateSeq_cons, ih, List.map_cons, mutateSeq_cons, reindex_gmutate]

omit [DecidableEq ι] in
theorem reindex_grelabel {N : ℕ} (e : ι ≃ Fin N) (π : Equiv.Perm ι) (B : Matrix ι ι ℤ) :
    reindex e e (grelabel π B) = relabel (e.permCongr π) (reindex e e B) := by
  ext a b
  simp [Equiv.permCongr_apply]

/-- Mutation equivalence on `Fin N` of reindexed matrices is mutation equivalence on `ι`. -/
theorem mutEquiv_reindex_iff {N : ℕ} (e : ι ≃ Fin N) (B B' : Matrix ι ι ℤ) :
    MutEquiv (reindex e e B) (reindex e e B') ↔ GMutEquiv B B' := by
  constructor
  · rintro ⟨ks, σ, h⟩
    refine ⟨ks.map e.symm, (e.permCongr).symm σ, ?_⟩
    apply (reindex e e).injective
    rw [reindex_gmutateSeq, List.map_map, reindex_grelabel, Equiv.apply_symm_apply]
    have : (e ∘ e.symm) = id := by funext x; simp
    rw [this, List.map_id, h]
  · rintro ⟨ks, π, h⟩
    exact ⟨ks.map e, e.permCongr π, by rw [← reindex_gmutateSeq, h, reindex_grelabel]⟩

end Basic


/-! ### Kernel transport and charge conservation (Tang §4) -/

section Transport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Tang's budget `S_k = ∑_j [b_kj]₊ v_j`. -/
def budget (B : Matrix ι ι ℤ) (v : ι → ℤ) (k : ι) : ℤ := ∑ j, pos (B k j) * v j

/-- Transport of `v` across mutation at `k`: replace `v_k` by `S_k − v_k`. -/
def transport (B : Matrix ι ι ℤ) (v : ι → ℤ) (k : ι) : ι → ℤ := Function.update v k (budget B v k - v k)

@[simp] lemma transport_apply_self (B : Matrix ι ι ℤ) (v : ι → ℤ) (k : ι) :
    transport B v k k = budget B v k - v k := by simp [transport]

lemma transport_apply_of_ne (B : Matrix ι ι ℤ) (v : ι → ℤ) {k j : ι} (h : j ≠ k) :
    transport B v k j = v j := by simp [transport, h]

omit [DecidableEq ι] in
/-- (T1) Under the kernel condition at `k`, the positive and negative budgets agree. -/
theorem budget_eq_neg {B : Matrix ι ι ℤ} {v : ι → ℤ} {k : ι} (hk : (B *ᵥ v) k = 0) :
    budget B v k = ∑ j, pos (-B k j) * v j := by
  have h : ∑ j, pos (B k j) * v j - ∑ j, pos (-B k j) * v j = (B *ᵥ v) k := by
    rw [← Finset.sum_sub_distrib]
    simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [← sub_mul, pos_sub_pos_neg]
  unfold budget; linarith

/-- The row-`k` perturbation (`NZ.rowE` with sign `1`). -/
def rowE (k : ι) (B : Matrix ι ι ℤ) : Matrix ι ι ℤ := fun a j =>
  if a = k then (if j = k then -2 else pos (B k j)) else 0

/-- Tang's `E_kᵀ`: `F = 1 + rowE k B`. -/
def Fmat (k : ι) (B : Matrix ι ι ℤ) : Matrix ι ι ℤ := 1 + rowE k B

lemma transpose_rowE_mul_apply (k : ι) (B M : Matrix ι ι ℤ) (i j : ι) :
    ((rowE k B)ᵀ * M) i j = rowE k B k i * M k j := by
  rw [mul_apply, Finset.sum_eq_single k]
  · rfl
  · intro a _ ha; simp [rowE, ha]
  · simp

lemma mul_rowE_apply (k : ι) (B M : Matrix ι ι ℤ) (i j : ι) :
    (M * rowE k B) i j = M i k * rowE k B k j := by
  rw [mul_apply, Finset.sum_eq_single k]
  · intro a _ ha; simp [rowE, ha]
  · simp

/-- (T2 i) `μ_k(B) = Fᵀ B F` for skew `B`. -/
theorem gmutate_eq_FT_mul_mul {B : Matrix ι ι ℤ} (hB : GIsSkew B) (k : ι) :
    gmutate k B = (Fmat k B)ᵀ * B * Fmat k B := by
  have hkk : B k k = 0 := hB.diag k
  have expand : (1 + rowE k B)ᵀ * B * (1 + rowE k B) =
      B + (rowE k B)ᵀ * B + B * rowE k B + (rowE k B)ᵀ * B * rowE k B := by
    simp only [transpose_add, transpose_one, add_mul, mul_add, one_mul, mul_one]
    abel
  unfold Fmat
  rw [expand]
  ext i j
  simp only [add_apply, transpose_rowE_mul_apply, mul_rowE_apply, mul_assoc]
  rw [hkk]
  simp only [rowE, if_true, mul_zero, zero_mul, add_zero, gmutate]
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst hi hj; simp [hkk]
  · subst hi; simp [hj, hkk]; ring
  · subst hj; simp [hi, hkk]; ring
  · have h1 : ¬ (i = k ∨ j = k) := by tauto
    rw [if_neg h1, if_neg hi, if_neg hj, hB i k]
    linarith [corr_eq' (B i k) (B k j), show corr (B i k) (B k j) =
      pos (B i k) * pos (B k j) - pos (-B i k) * pos (-B k j) from rfl]

/-- (T2 ii) `F² = 1`. -/
theorem Fmat_mul_self (k : ι) (B : Matrix ι ι ℤ) : Fmat k B * Fmat k B = 1 := by
  have hEE : rowE k B * rowE k B = -(2 : ℤ) • rowE k B := by
    ext i j
    rw [mul_rowE_apply]
    by_cases hi : i = k
    · subst hi; simp [rowE]
    · simp [rowE, hi]
  unfold Fmat
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hEE]
  ext i j
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- (T2 iii) `F v` is the transported column. -/
theorem Fmat_mulVec {B : Matrix ι ι ℤ} {k : ι} (hkk : B k k = 0) (v : ι → ℤ) :
    Fmat k B *ᵥ v = transport B v k := by
  funext a
  simp only [Fmat, add_mulVec, one_mulVec, Pi.add_apply]
  by_cases ha : a = k
  · subst ha
    have : ∀ j, rowE a B a j * v j = pos (B a j) * v j - (if j = a then 2 * v a else 0) := by
      intro j
      by_cases hj : j = a
      · subst hj; simp [rowE, hkk]
      · simp [rowE, hj]
    simp only [mulVec, dotProduct, this, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, transport_apply_self, budget]
    ring
  · simp [mulVec, dotProduct, rowE, ha, transport_apply_of_ne _ _ ha]

lemma transpose_Fmat_mulVec_of_zero {B : Matrix ι ι ℤ} {k : ι} {u : ι → ℤ} (hu : u k = 0) :
    (Fmat k B)ᵀ *ᵥ u = u := by
  funext i
  simp only [Fmat, transpose_add, transpose_one, add_mulVec, one_mulVec, Pi.add_apply]
  have : ((rowE k B)ᵀ *ᵥ u) i = 0 := by
    simp only [mulVec, dotProduct, transpose_apply]
    rw [Finset.sum_eq_single k]
    · rw [hu, mul_zero]
    · intro a _ ha; simp [rowE, ha]
    · simp
  rw [this, add_zero]

/-- (T3) Transport keeps `B v` fixed on every row (Tang's kernel transport and charge
conservation (4.2)). -/
theorem mulVec_gmutate_transport {B : Matrix ι ι ℤ} {v : ι → ℤ} {k : ι} (hB : GIsSkew B)
    (hk : (B *ᵥ v) k = 0) : gmutate k B *ᵥ transport B v k = B *ᵥ v := by
  rw [← Fmat_mulVec (hB.diag k), gmutate_eq_FT_mul_mul hB, mulVec_mulVec, Matrix.mul_assoc,
    Fmat_mul_self, Matrix.mul_one, ← mulVec_mulVec, transpose_Fmat_mulVec_of_zero hk]

/-- (T4) The budget at `k` is unchanged by mutation and transport at `k`. -/
theorem budget_gmutate_transport {B : Matrix ι ι ℤ} {v : ι → ℤ} {k : ι} (hB : GIsSkew B)
    (hk : (B *ᵥ v) k = 0) : budget (gmutate k B) (transport B v k) k = budget B v k := by
  rw [budget_eq_neg hk, budget]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gmutate_apply_left]
  by_cases hj : j = k
  · subst hj; simp [hB.diag j]
  · rw [transport_apply_of_ne _ _ hj]

/-- (T4) Transport is involutive. -/
theorem transport_transport {B : Matrix ι ι ℤ} {v : ι → ℤ} {k : ι} (hB : GIsSkew B)
    (hk : (B *ᵥ v) k = 0) : transport (gmutate k B) (transport B v k) k = v := by
  rw [transport, budget_gmutate_transport hB hk, transport_apply_self]
  funext a
  by_cases ha : a = k
  · subst ha; simp
  · simp [ha, transport_apply_of_ne _ _ ha]

end Transport

/-! ### Zero-entry commutation, double mutation, locality, shift (Tang §§4–6) -/

section Commute

variable {ι : Type*} [DecidableEq ι]

/-- If `B j k = 0`, mutation at `k` leaves row `j` unchanged. -/
theorem gmutate_row_of_zero {B : Matrix ι ι ℤ} {k j : ι} (hkj : k ≠ j) (h : B j k = 0) (y : ι) :
    gmutate k B j y = B j y := by
  by_cases hy : y = k
  · subst hy; simp [h]
  · rw [gmutate_apply_of_ne (Ne.symm hkj) hy, h, corr_zero_left, add_zero]

/-- If `B k j = 0`, mutation at `k` leaves column `j` unchanged. -/
theorem gmutate_col_of_zero {B : Matrix ι ι ℤ} {k j : ι} (hkj : k ≠ j) (h : B k j = 0) (y : ι) :
    gmutate k B y j = B y j := by
  by_cases hy : y = k
  · subst hy; simp [h]
  · rw [gmutate_apply_of_ne hy (Ne.symm hkj), h, corr_zero_right, add_zero]

/-- (T5) Mutations at two indices with zero mutual entries commute. -/
theorem gmutate_comm {B : Matrix ι ι ℤ} {k j : ι} (hkj : k ≠ j) (h1 : B k j = 0) (h2 : B j k = 0) :
    gmutate j (gmutate k B) = gmutate k (gmutate j B) := by
  ext x y
  have r1 := gmutate_row_of_zero hkj h2
  have c1 := gmutate_col_of_zero hkj h1
  have r2 := gmutate_row_of_zero (Ne.symm hkj) h1
  have c2 := gmutate_col_of_zero (Ne.symm hkj) h2
  rw [gmutate_apply j (gmutate k B), gmutate_apply k (gmutate j B), r1, c1, r2, c2]
  rw [gmutate_apply k B, gmutate_apply j B]
  by_cases hxk : x = k <;> by_cases hxj : x = j <;> by_cases hyk : y = k <;> by_cases hyj : y = j <;>
    (simp_all; try ring)

/-- (T6) The double mutation at two indices with zero mutual entries. -/
theorem gmutate_pair_apply {B : Matrix ι ι ℤ} {k j x y : ι} (hkj : k ≠ j) (h1 : B k j = 0)
    (h2 : B j k = 0) (hx : x ≠ k ∧ x ≠ j) (hy : y ≠ k ∧ y ≠ j) :
    gmutate j (gmutate k B) x y = B x y + corr (B x k) (B k y) + corr (B x j) (B j y) := by
  rw [gmutate_apply_of_ne hx.2 hy.2, gmutate_row_of_zero hkj h2, gmutate_col_of_zero hkj h1,
    gmutate_apply_of_ne hx.1 hy.1]

/-- (T7) Mutation at an index of an embedded block commutes with taking the block. -/
theorem gmutate_submatrix {κ : Type*} [DecidableEq κ] (e : κ ↪ ι) (B : Matrix ι ι ℤ) (k : κ) :
    (gmutate (e k) B).submatrix e e = gmutate k (B.submatrix e e) := by
  ext a b
  simp only [submatrix_apply, gmutate, e.injective.eq_iff]

/-- (T7) Mutation at `k ∈ S`, where all neighbours of `k` lie in `S`, only changes entries in `S × S`. -/
theorem gmutate_apply_of_not_mem {B : Matrix ι ι ℤ} {k : ι} (S : Set ι) (hk : k ∈ S)
    (hsupp : ∀ z ∉ S, B z k = 0 ∧ B k z = 0) {x y : ι} (hxy : x ∉ S ∨ y ∉ S) :
    gmutate k B x y = B x y := by
  rcases hxy with hx | hy
  · have hxk : x ≠ k := fun h => hx (h ▸ hk)
    exact gmutate_row_of_zero (Ne.symm hxk) (hsupp x hx).1 y
  · have hyk : y ≠ k := fun h => hy (h ▸ hk)
    exact gmutate_col_of_zero (Ne.symm hyk) (hsupp y hy).2 x

/-- The antisymmetric unit matrix at `(f, g)`. -/
def sh (f g : ι) : Matrix ι ι ℤ := fun x y => if x = f ∧ y = g then 1 else if x = g ∧ y = f then -1 else 0

/-- (T8) The entry `b_fg` never enters a correction at `k ∉ {f, g}`. -/
theorem gmutate_add_sh {f g k : ι} (hkf : k ≠ f) (hkg : k ≠ g) (B : Matrix ι ι ℤ)
    (b : ℤ) : gmutate k (B + b • sh f g) = gmutate k B + b • sh f g := by
  have hxk : ∀ x, sh f g x k = 0 := by
    intro x; simp [sh, hkf, hkg]
  have hky : ∀ y, sh f g k y = 0 := by
    intro y; simp [sh, hkf, hkg]
  ext x y
  simp only [add_apply, smul_apply, smul_eq_mul, gmutate_apply, hxk, hky, mul_zero, add_zero]
  by_cases h : x = k ∨ y = k
  · rcases h with rfl | rfl
    · simp [hky]
    · simp [hxk]
  · rw [if_neg h, if_neg h]; ring

end Commute


/-! ### Zero-entry commutation of transports (Tang §4, (T5c)) -/

section TransportCommute

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- (T5c) If `B j k = 0`, mutation and transport at `k` leave the budget at `j` unchanged. -/
theorem budget_gmutate_transport_of_zero {B : Matrix ι ι ℤ} {v : ι → ℤ} {k j : ι} (hkj : k ≠ j)
    (h1 : B j k = 0) : budget (gmutate k B) (transport B v k) j = budget B v j := by
  unfold budget
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [gmutate_row_of_zero hkj h1 l]
  by_cases hl : l = k
  · subst hl; simp [h1]
  · rw [transport_apply_of_ne _ _ hl]

/-- (T5c) Transports at two indices with zero mutual entries commute. -/
theorem transport_comm {B : Matrix ι ι ℤ} {v : ι → ℤ} {k j : ι} (hkj : k ≠ j) (h1 : B k j = 0)
    (h2 : B j k = 0) :
    transport (gmutate k B) (transport B v k) j = transport (gmutate j B) (transport B v j) k := by
  have e1 := budget_gmutate_transport_of_zero (v := v) hkj h2
  have e2 := budget_gmutate_transport_of_zero (v := v) (Ne.symm hkj) h1
  change Function.update (transport B v k) j
      (budget (gmutate k B) (transport B v k) j - transport B v k j) =
    Function.update (transport B v j) k
      (budget (gmutate j B) (transport B v j) k - transport B v j k)
  rw [e1, e2, transport_apply_of_ne _ _ (Ne.symm hkj), transport_apply_of_ne _ _ hkj]
  simp only [transport]
  exact Function.update_comm hkj _ _ _

end TransportCommute

end Tang
