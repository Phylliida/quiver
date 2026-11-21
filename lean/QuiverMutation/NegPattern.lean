import QuiverMutation.ClusterDegree

/-!
# The pattern of `-B⁰`

For an upper labelled acyclic `B⁰`, the quiver of the cluster-tilting object `kQ` of the cluster
category is `-B⁰` (`lean/old/ClusterCat.lean`, archived). The pattern with principal coefficients at `-B⁰` along
`srcRound n ++ ks` is the negative of the pattern at `B⁰` along `ks`:
* along the round `0, 1, …, n-1` (sinks of `-B⁰`), the `c`-vector of the mutated vertex is `e_k`
  and the others do not move, so `(-B⁰, I) ↦ (-B⁰, -I)` and `G = -I` (`negPrefix_inv`);
* `(B, C) ↦ (-B, -C)` commutes with mutation (`Seed.mutate_neg`), and the factor of the
  `G`-recursion is unchanged, so `seedOf (-B⁰) (srcRound n ++ ks)` is `-seedOf B⁰ ks`
  (`seedOf_neg_round`) and `gmat (-B⁰) (srcRound n ++ ks) = -gmat B⁰ ks` (`gmat_neg_round`);
* the path is coherent (`coherent_neg_round`), using sign-coherence of the `c`-vectors at `B⁰`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

lemma mutate_neg (k : Fin n) (B : Mat n) : mutate k (-B) = -mutate k B := by
  ext i j
  simp only [mutate, Matrix.neg_apply, neg_neg]
  split_ifs <;> ring

lemma mutateSeq_neg (ks : List (Fin n)) (B : Mat n) : mutateSeq ks (-B) = -mutateSeq ks B := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih => simp only [mutateSeq, List.foldl_cons] at ih ⊢; rw [mutate_neg, ih]

lemma Seed.mutate_neg (t : Seed n) (k : Fin n) :
    Seed.mutate k ⟨-t.B, -t.C⟩ = ⟨-(t.mutate k).B, -(t.mutate k).C⟩ := by
  simp only [Seed.mutate, QuiverMutation.mutate_neg, Seed.mk.injEq, true_and]
  ext i j
  simp only [Matrix.neg_apply, neg_neg]
  split_ifs <;> ring

lemma foldl_seed_neg (ks : List (Fin n)) (t : Seed n) :
    ks.foldl (fun (t : Seed n) k => t.mutate k) ⟨-t.B, -t.C⟩ =
      ⟨-(ks.foldl (fun (t : Seed n) k => t.mutate k) t).B,
        -(ks.foldl (fun (t : Seed n) k => t.mutate k) t).C⟩ := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih => simp only [List.foldl_cons]; rw [Seed.mutate_neg, ih]

/-! ### The round -/

/-- The first `k` vertices `0, …, k-1`. -/
def srcPrefix (n k : ℕ) : List (Fin n) := (List.finRange n).take k

lemma srcPrefix_succ {k : ℕ} (hk : k < n) : srcPrefix n (k + 1) = srcPrefix n k ++ [⟨k, hk⟩] := by
  simp [srcPrefix, List.take_add_one, hk]

/-- The source round `0, 1, …, n-1`. -/
def srcRound (n : ℕ) : List (Fin n) := srcPrefix n n

/-- The sign pattern after mutating the first `k` vertices. -/
def flipSign (k : ℕ) (i : Fin n) : ℤ := if (i : ℕ) < k then -1 else 1

lemma flipSign_sq (k : ℕ) (i : Fin n) : flipSign k i * flipSign k i = 1 := by
  unfold flipSign; split_ifs <;> norm_num

lemma flip_row_nonneg {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {k : ℕ}
    (hk : k < n) (m : Fin n) : 0 ≤ flipSign k ⟨k, hk⟩ * flipSign k m * B0 ⟨k, hk⟩ m := by
  simp only [flipSign, lt_irrefl, if_false, one_mul]
  rcases lt_trichotomy (m : ℕ) k with h | h | h
  · rw [if_pos h, hskew, neg_one_mul, neg_neg]; exact hup m ⟨k, hk⟩ (Fin.lt_def.2 h)
  · have : m = ⟨k, hk⟩ := Fin.ext h
    subst this; have := hskew ⟨k, hk⟩ ⟨k, hk⟩; simp; omega
  · rw [if_neg (by omega), one_mul]; exact hup ⟨k, hk⟩ m (Fin.lt_def.2 h)

lemma flip_B_succ {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {k : ℕ}
    (hk : k < n) :
    mutate ⟨k, hk⟩ (fun i j => flipSign k i * flipSign k j * B0 i j) =
      fun i j => flipSign (k + 1) i * flipSign (k + 1) j * B0 i j := by
  ext i j
  simp only [mutate, flipSign, Fin.ext_iff]
  have hrow : ∀ m : Fin n, 0 ≤ flipSign k ⟨k, hk⟩ * flipSign k m * B0 ⟨k, hk⟩ m :=
    flip_row_nonneg hskew hup hk
  by_cases hik : (i : ℕ) = k
  · have hi : i = ⟨k, hk⟩ := Fin.ext hik
    subst hi; simp only [true_or, if_true]
    simp; split_ifs <;> first | omega |
      (have hj : j = ⟨k, hk⟩ := Fin.ext (by omega)
       subst hj; have := hskew ⟨k, hk⟩ ⟨k, hk⟩; linarith)
  by_cases hjk : (j : ℕ) = k
  · have hj : j = ⟨k, hk⟩ := Fin.ext hjk
    subst hj; simp only [or_true, if_true]
    simp; split_ifs <;> omega
  · rw [if_neg (by tauto)]
    have h1 := hrow j
    have h2 := hrow i
    have e1 : flipSign k i * flipSign k ⟨k, hk⟩ * B0 i ⟨k, hk⟩ =
        -(flipSign k ⟨k, hk⟩ * flipSign k i * B0 ⟨k, hk⟩ i) := by rw [hskew ⟨k, hk⟩ i]; ring
    simp only [flipSign] at h1 h2 e1 ⊢
    rw [e1]
    have hpos0 : ∀ x : ℤ, 0 ≤ x → pos (-x) = 0 := fun x hx => by unfold pos; omega
    simp only [hpos0 _ h2, hpos0 _ h1, zero_mul, mul_zero, add_zero, sub_zero]
    rw [show (if (i : ℕ) < k + 1 then (-1 : ℤ) else 1) = if (i : ℕ) < k then -1 else 1 by
      split_ifs <;> omega,
      show (if (j : ℕ) < k + 1 then (-1 : ℤ) else 1) = if (j : ℕ) < k then -1 else 1 by
      split_ifs <;> omega]

/-- The diagonal matrix of a sign pattern. -/
def flipDiag (k : ℕ) : Mat n := fun i j => if i = j then flipSign k i else 0

/-- **The round at `-B⁰`.** -/
theorem negPrefix_inv {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) :
    ∀ k, k ≤ n →
      seedOf (-B0) (srcPrefix n k) =
        ⟨fun i j => flipSign k i * flipSign k j * -B0 i j, flipDiag k⟩ ∧
      gmat (-B0) (srcPrefix n k) = flipDiag k := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨?_, ?_⟩
    · simp only [srcPrefix, List.take_zero, seedOf_nil, Seed.mk.injEq]
      refine ⟨by ext i j; simp [flipSign], by ext i j; simp [flipDiag, flipSign, one_apply]⟩
    · ext i j; simp [srcPrefix, flipDiag, flipSign, one_apply]
  | succ k ih =>
    intro hk1
    have hk : k < n := hk1
    obtain ⟨hS, hG⟩ := ih hk.le
    set kk : Fin n := ⟨k, hk⟩
    have hrow : ∀ m, flipSign k kk * flipSign k m * -B0 kk m ≤ 0 := fun m => by
      have := flip_row_nonneg hskew hup hk m; simp only [kk] at this ⊢; linarith
    have hpos0 : ∀ m, pos (flipSign k kk * flipSign k m * -B0 kk m) = 0 := fun m => by
      have := hrow m; unfold pos; omega
    have hCk : ∀ i, flipDiag k i kk = if i = kk then 1 else 0 := fun i => by
      by_cases hi : i = kk
      · subst hi; simp [flipDiag, flipSign, kk]
      · simp [flipDiag, hi]
    rw [srcPrefix_succ hk, seedOf_append_singleton, gmat_append_singleton, hS, hG]
    have hsgn : sgnCol (flipDiag k : Mat n) kk = 1 := by
      unfold sgnCol; rw [if_pos]; intro i; rw [hCk]; split_ifs <;> norm_num
    have hfs : flipSign k kk = 1 := by simp [flipSign, kk]
    have hfs1 : flipSign (k + 1) kk = -1 := by simp [flipSign, kk]
    have hfsne : ∀ j : Fin n, j ≠ kk → flipSign (k + 1) j = flipSign k j := fun j hj => by
      have : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
      simp only [flipSign]; split_ifs <;> omega
    refine ⟨?_, ?_⟩
    · simp only [Seed.mutate, Seed.mk.injEq]
      refine ⟨?_, ?_⟩
      · have h2 := mutate_neg ⟨k, hk⟩ (fun i j => flipSign k i * flipSign k j * B0 i j)
        rw [flip_B_succ hskew hup hk] at h2
        have e1 : (fun i j => flipSign k i * flipSign k j * -B0 i j) =
            -((fun i j => flipSign k i * flipSign k j * B0 i j : Mat n)) := by ext i j; simp
        have e2 : (fun i j => flipSign (k + 1) i * flipSign (k + 1) j * -B0 i j) =
            -((fun i j => flipSign (k + 1) i * flipSign (k + 1) j * B0 i j : Mat n)) := by
          ext i j; simp
        rw [e1, e2]; exact h2
      · ext i j
        dsimp only
        have hp1 : pos (-flipDiag k i kk) = 0 := by rw [hCk]; split_ifs <;> simp [pos]
        rw [hpos0 j, hp1]
        simp only [mul_zero, sub_zero, add_zero]
        by_cases hj : j = kk
        · rw [if_pos hj, hj, hCk]; simp only [flipDiag]
          by_cases hi : i = kk
          · rw [if_pos hi, if_pos hi, hi, hfs1]
          · rw [if_neg hi, if_neg hi]; simp
        · rw [if_neg hj]; simp only [flipDiag]
          by_cases hij : i = j
          · rw [if_pos hij, if_pos hij, hij, hfsne j hj]; simp
          · rw [if_neg hij, if_neg hij]; simp
    · have hM : (1 + rowE 1 kk (fun i j => flipSign k i * flipSign k j * -B0 i j))ᵀ =
          fun j l => if j = l then (if j = kk then -1 else 1) else 0 := by
        ext j l
        simp only [transpose_apply, add_apply, one_apply, rowE, one_mul]
        by_cases hl : l = kk
        · rw [hl]
          by_cases hj : j = kk
          · rw [hj]; simp
          · rw [if_neg (Ne.symm hj), if_pos rfl, if_neg hj, if_neg hj, hpos0 j]; simp
        · rw [if_neg hl, add_zero]
          by_cases hj : j = l
          · rw [hj]; simp [hl]
          · rw [if_neg (Ne.symm hj), if_neg hj]
      rw [hsgn, hM]
      ext i l
      rw [mul_apply, Finset.sum_eq_single i]
      · simp only [flipDiag, if_true]
        by_cases hil : i = l
        · subst hil
          by_cases hi : i = kk
          · subst hi; simp [hfs, hfs1]
          · simp [hi, hfsne i hi]
        · simp [hil]
      · intro b _ hb; simp [flipDiag, Ne.symm hb]
      · simp

theorem seedOf_neg_srcRound {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) :
    seedOf (-B0) (srcRound n) = ⟨-B0, -1⟩ := by
  rw [srcRound, (negPrefix_inv hskew hup n le_rfl).1]
  simp only [Seed.mk.injEq]
  refine ⟨by ext i j; simp [flipSign, i.isLt, j.isLt], by
    ext i j; simp [flipDiag, flipSign, i.isLt, one_apply]; split_ifs <;> rfl⟩

theorem gmat_neg_srcRound {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) :
    gmat (-B0) (srcRound n) = -1 := by
  rw [srcRound, (negPrefix_inv hskew hup n le_rfl).2]
  ext i j; simp [flipDiag, flipSign, i.isLt, one_apply]; split_ifs <;> rfl

/-- **The pattern of `-B⁰` after the round is the negative of the pattern of `B⁰`.** -/
theorem seedOf_neg_round {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) :
    seedOf (-B0) (srcRound n ++ ks) = ⟨-(seedOf B0 ks).B, -(seedOf B0 ks).C⟩ := by
  rw [seedOf, List.foldl_append]
  change ks.foldl _ (seedOf (-B0) (srcRound n)) = _
  rw [seedOf_neg_srcRound hskew hup]
  exact foldl_seed_neg ks ⟨B0, 1⟩

/-- The `c`-vectors of `B⁰` are nonzero. -/
lemma cmat_col_ne_zero {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) (k : Fin n) : ∃ i, (seedOf B0 ks).C i k ≠ 0 := by
  by_contra h
  push_neg at h
  have := congrFun (congrFun (gmat_transpose_mul_cmat hskew hup ks) k) k
  rw [mul_apply] at this
  simp [h] at this

lemma sgnCol_neg {C : Mat n} {k : Fin n} (hcoh : (∀ i, 0 ≤ C i k) ∨ (∀ i, C i k ≤ 0))
    (hne : ∃ i, C i k ≠ 0) : sgnCol (-C) k = -sgnCol C k := by
  obtain ⟨i0, hi0⟩ := hne
  have hn : ∀ i, (-C) i k = -C i k := fun i => Matrix.neg_apply _ _ _
  unfold sgnCol
  by_cases h1 : ∀ i, 0 ≤ (-C) i k
  · by_cases h2 : ∀ i, 0 ≤ C i k
    · exfalso; have a := h1 i0; have b := h2 i0; rw [hn] at a; omega
    · rw [if_pos h1, if_neg h2]; norm_num
  · by_cases h2 : ∀ i, 0 ≤ C i k
    · rw [if_neg h1, if_pos h2]
    · exfalso
      rcases hcoh with h | h
      · exact h2 h
      · exact h1 fun i => by rw [hn]; have := h i; omega

lemma rowE_neg (s : ℤ) (k : Fin n) (B : Mat n) : rowE (-s) k (-B) = rowE s k B := by
  ext i j; simp [rowE]

theorem gmat_neg_round {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) : gmat (-B0) (srcRound n ++ ks) = -gmat B0 ks := by
  induction ks using List.reverseRecOn with
  | nil => rw [List.append_nil, gmat_neg_srcRound hskew hup, gmat_nil]
  | append_singleton ks k ih =>
    rw [← List.append_assoc, gmat_append_singleton, gmat_append_singleton, ih,
      seedOf_neg_round hskew hup]
    have hcoh : (∀ i, 0 ≤ (seedOf B0 ks).C i k) ∨ (∀ i, (seedOf B0 ks).C i k ≤ 0) := by
      rcases cvec_signCoherent hskew hup ks k with h | h
      · exact Or.inl h
      · exact Or.inr h
    simp only
    rw [sgnCol_neg hcoh (cmat_col_ne_zero hskew hup ks k), rowE_neg, Matrix.neg_mul]

/-- `G_t B_t = B⁰ C_t` at `B⁰` (from `B_t = C_tᵀ B⁰ C_t` and `C_t G_tᵀ = I`). -/
lemma gmat_mul_B {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (ks : List (Fin n)) :
    gmat B0 ks * (seedOf B0 ks).B = B0 * (seedOf B0 ks).C := by
  have hCG : (seedOf B0 ks).C * (gmat B0 ks)ᵀ = 1 := cmat_mul_gmat_transpose hskew hup ks
  have hGC : gmat B0 ks * (seedOf B0 ks).Cᵀ = 1 := by
    have := congrArg transpose hCG; rwa [transpose_mul, transpose_transpose, transpose_one] at this
  rw [exchange_eq_cT_mul_mul_c B0 hskew hup ks, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hGC,
    Matrix.one_mul]

/-- A prefix of `l₁ ++ l₂` ending in `k` lies in `l₁` or extends `l₁`. -/
lemma prefix_append_cases {q l₁ l₂ : List (Fin n)} {k : Fin n} (h : q ++ [k] <+: l₁ ++ l₂) :
    q ++ [k] <+: l₁ ∨ ∃ q', q = l₁ ++ q' ∧ q' ++ [k] <+: l₂ := by
  by_cases hlen : (q ++ [k]).length ≤ l₁.length
  · exact Or.inl (List.prefix_of_prefix_length_le h (List.prefix_append _ _) hlen)
  · right
    have hq : q <+: l₁ ++ l₂ := (List.prefix_append _ _).trans h
    have hl : l₁ <+: q := List.prefix_of_prefix_length_le (List.prefix_append _ _) hq
      (by simp at hlen; omega)
    obtain ⟨q', rfl⟩ := hl
    refine ⟨q', rfl, ?_⟩
    rw [List.append_assoc] at h
    exact (List.prefix_append_right_inj l₁).1 h

/-- A prefix of the round ending in `k` is `srcPrefix n m ++ [⟨m, _⟩]`. -/
lemma prefix_srcRound {q : List (Fin n)} {k : Fin n} (h : q ++ [k] <+: srcRound n) :
    ∃ m, ∃ hm : m < n, q = srcPrefix n m ∧ k = ⟨m, hm⟩ := by
  have hlen := h.length_le
  simp only [srcRound, srcPrefix, List.length_append, List.length_singleton, List.length_take,
    List.length_finRange, min_self] at hlen
  refine ⟨q.length, by omega, ?_⟩
  have h' := List.prefix_iff_eq_take.1 h
  simp only [srcRound, srcPrefix, List.length_append, List.length_singleton,
    List.take_take, min_self] at h'
  rw [min_eq_left hlen, List.take_add_one, List.getElem?_eq_getElem (by simp; omega),
    List.getElem_finRange] at h'
  simp only [Option.toList_some] at h'
  obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
  refine ⟨?_, ?_⟩
  · exact h1
  · simpa using h2

/-- **The path `srcRound n ++ ks` at `-B⁰` is coherent.** -/
theorem coherent_neg_round {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) : CoherentPath (-B0) (srcRound n ++ ks) := by
  intro q k hq
  rcases prefix_append_cases hq with hq | ⟨q', rfl, hq'⟩
  · obtain ⟨m, hm, rfl, rfl⟩ := prefix_srcRound hq
    obtain ⟨hS, hG⟩ := negPrefix_inv hskew hup m hm.le
    rw [hS, hG]
    dsimp only
    have hCk : ∀ i, flipDiag m i (⟨m, hm⟩ : Fin n) = if i = ⟨m, hm⟩ then 1 else 0 := fun i => by
      by_cases hi : i = ⟨m, hm⟩
      · subst hi; simp [flipDiag, flipSign]
      · simp [flipDiag, hi]
    refine ⟨⟨Or.inl fun i => by simp only [hCk]; split_ifs <;> norm_num,
      ⟨⟨m, hm⟩, by simp [hCk]⟩⟩, fun r => ?_⟩
    simp only [flipDiag, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Matrix.neg_apply, mul_ite, mul_zero, Finset.sum_ite_eq']
    have := flipSign_sq m r
    linear_combination (flipSign m (⟨m, hm⟩ : Fin n) * -B0 r ⟨m, hm⟩) * this
  · rw [seedOf_neg_round hskew hup]
    dsimp only
    rw [gmat_neg_round hskew hup]
    have hcoh : (∀ i, 0 ≤ (seedOf B0 q').C i k) ∨ (∀ i, (seedOf B0 q').C i k ≤ 0) := by
      rcases cvec_signCoherent hskew hup q' k with h | h
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨i0, hi0⟩ := cmat_col_ne_zero hskew hup q' k
    refine ⟨⟨?_, ⟨i0, by simpa using hi0⟩⟩, fun r => ?_⟩
    · rcases hcoh with h | h
      · exact Or.inr fun i => by have := h i; simp only [Matrix.neg_apply]; omega
      · exact Or.inl fun i => by have := h i; simp only [Matrix.neg_apply]; omega
    · have := congrFun (congrFun (gmat_mul_B hskew hup q') r) k
      simp only [mul_apply] at this
      simp only [Matrix.neg_apply, neg_mul_neg]
      exact this

/-- `-B⁰` is acyclic. -/
lemma isAcyclic_neg {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) :
    IsAcyclic (-B0) := by
  refine ⟨Fin.revPerm, fun i j hij => ?_⟩
  simp only [relabel, submatrix_apply, Matrix.neg_apply, Fin.revPerm_apply]
  rw [hskew (Fin.rev j) (Fin.rev i), neg_neg]
  exact hup _ _ (Fin.rev_lt_rev.2 hij)

end QuiverMutation
