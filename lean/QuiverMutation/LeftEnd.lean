import QuiverMutation.GMat

/-!
# Changing the root at a source (the left-end formula)

Let `k` be a source of the exchange matrix `B` at the root `t₀`, `t₁ = μ_k(t₀)` and `B₁ = μ_k(B)`.
For a seed `t`, reached from `t₁` by `ks` (so from `t₀` by `k :: ks`), the `C`-matrices relative to
the two roots are related by Nakanishi–Zelevinsky's left-end formula [NZ, Prop 1.4]:
`C^{B₁;t₁}_t = (J_k + [-ε B]_+^{k•}) C^{B;t₀}_t`, where `ε` is the sign of row `k` of
`G_t = C_t^{-T}`.

[NZ] prove it assuming sign-coherence for all roots. At a source we only need: sign-coherence of
`c`-vectors relative to `t₀` and `t₁`, sign-coherence of row `k` of `G_t`, `Gᵀ C = 1`, and
`B_t = Cᵀ B C`. These are the hypotheses of `leftEnd`; the induction on `ks` distinguishes whether
the mutated `c`-vector is `±e_k` (then `ε` changes sign) or not (then nothing changes).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- `E(ε) = J_k + [-ε B]_+^{k•}`. -/
abbrev leftE (ε : ℤ) (k : Fin n) (B : Mat n) : Mat n := 1 + rowE (-ε) k B

/-- Rows of `E(ε) X` for a source `k`: only row `k` changes. -/
lemma leftE_mul_apply {B : Mat n} {k : Fin n} (hk : ∀ j, 0 ≤ B k j) (hkk : B k k = 0) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (X : Mat n) (i j : Fin n) :
    (leftE ε k B * X) i j =
      if i = k then -X k j + (if ε = -1 then ∑ a, B k a * X a j else 0) else X i j := by
  rw [add_mul, one_mul, add_apply]
  by_cases hi : i = k
  · subst hi
    rw [if_pos rfl, mul_apply]
    have hsplit : ∑ a, rowE (-ε) i B i a * X a j =
        -2 * X i j + ∑ a, (if a = i then 0 else pos (-ε * B i a)) * X a j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun a => (if a = i then 0 else pos (-ε * B i a)) * X a j)
          (Finset.mem_univ i)]
      simp only [rowE, if_true, if_pos rfl, zero_mul, zero_add]
      congr 1
      exact Finset.sum_congr rfl fun a ha => by
        rw [if_neg (Finset.ne_of_mem_erase ha), if_neg (Finset.ne_of_mem_erase ha)]
    rw [hsplit]
    rcases hε with rfl | rfl
    · simp only [show ∀ a, pos (-1 * B i a) = 0 from fun a => by
        unfold pos; have := hk a; omega]
      simp; ring
    · simp only [if_true]
      have : ∀ a, (if a = i then (0 : ℤ) else pos (-(-1) * B i a)) = B i a := by
        intro a; by_cases ha : a = i
        · subst ha; simp [hkk]
        · rw [if_neg ha]; unfold pos; have := hk a; simp; omega
      simp only [this]; ring
  · rw [if_neg hi, mul_apply]
    simp [rowE, hi]

/-- Entries of `C (1 + rowE σ ℓ B)`. -/
lemma mul_one_add_rowE_apply (C B : Mat n) (σ : ℤ) (ℓ i j : Fin n) :
    (C * (1 + rowE σ ℓ B)) i j = C i j + C i ℓ * (if j = ℓ then -2 else pos (σ * B ℓ j)) := by
  rw [mul_add, mul_one, add_apply, mul_rowE_apply]
  simp only [rowE, if_true]

/-- A left inverse of `C F` with `F² = 1`. -/
lemma leftInv_mul {G C F : Mat n} (hG : Gᵀ * C = 1) (hF : F * F = 1) :
    (G * Fᵀ)ᵀ * (C * F) = 1 := by
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Gᵀ, hG,
    Matrix.one_mul, hF]

/-- Left inverses are unique. -/
lemma leftInv_unique {G G' C : Mat n} (hG : Gᵀ * C = 1) (hG' : G'ᵀ * C = 1) : G = G' := by
  have hC : C * G'ᵀ = 1 := mul_eq_one_comm.1 hG'
  have : Gᵀ = G'ᵀ := by
    calc Gᵀ = Gᵀ * (C * G'ᵀ) := by rw [hC, Matrix.mul_one]
      _ = G'ᵀ := by rw [← Matrix.mul_assoc, hG, Matrix.one_mul]
  simpa using congrArg transpose this

/-- If column `ℓ` of `C` is `s e_k`, row `k` of `G` is `s e_ℓᵀ`. -/
lemma rowG_of_col {G C : Mat n} (hG : Gᵀ * C = 1) {k ℓ : Fin n} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hcol : ∀ i, C i ℓ = if i = k then s else 0) (j : Fin n) :
    G k j = if j = ℓ then s else 0 := by
  have h := congrFun (congrFun hG j) ℓ
  rw [mul_apply, Finset.sum_eq_single k (fun a _ ha => by rw [hcol a, if_neg ha, mul_zero])
    (by simp), hcol k, if_pos rfl, transpose_apply, one_apply] at h
  rcases hs with rfl | rfl <;> by_cases hj : j = ℓ <;>
    simp only [hj, if_true, if_false] at h ⊢ <;> linarith

/-- If row `k` of `G` is supported at `ℓ`, column `ℓ` of `C` is `±e_k` with the sign of `G_{kℓ}`. -/
lemma col_of_rowG {G C : Mat n} (hG : Gᵀ * C = 1) {k ℓ : Fin n}
    (hrow : ∀ j, j ≠ ℓ → G k j = 0) :
    (G k ℓ = 1 ∨ G k ℓ = -1) ∧ ∀ a, C a ℓ = if a = k then G k ℓ else 0 := by
  have hC : C * Gᵀ = 1 := mul_eq_one_comm.1 hG
  have h : ∀ a, C a ℓ * G k ℓ = if a = k then 1 else 0 := by
    intro a
    have := congrFun (congrFun hC a) k
    rw [mul_apply, Finset.sum_eq_single ℓ (fun j _ hj => by
      rw [transpose_apply, hrow j hj, mul_zero]) (by simp), transpose_apply, one_apply] at this
    exact this
  have hunit : G k ℓ = 1 ∨ G k ℓ = -1 := by
    have := h k; rw [if_pos rfl] at this
    exact Int.eq_one_or_neg_one_of_mul_eq_one' this |>.elim (fun h => Or.inl h.2)
      (fun h => Or.inr h.2)
  refine ⟨hunit, fun a => ?_⟩
  have := h a
  by_cases ha : a = k
  · subst ha; rw [if_pos rfl] at this ⊢
    rcases hunit with h1 | h1 <;> rw [h1] at this ⊢ <;> omega
  · rw [if_neg ha] at this ⊢
    rcases hunit with h1 | h1 <;> rw [h1] at this <;> omega

lemma sgnCol_of_col {C : Mat n} {k ℓ : Fin n} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hcol : ∀ i, C i ℓ = if i = k then s else 0) : sgnCol C ℓ = s := by
  unfold sgnCol
  rcases hs with rfl | rfl
  · rw [if_pos fun i => by rw [hcol i]; split_ifs <;> norm_num]
  · rw [if_neg fun h => by have := h k; rw [hcol k, if_pos rfl] at this; omega]

/-- The case `c_ℓ = s e_k` of the induction. -/
lemma leftE_flip {B Bt C : Mat n} {k ℓ : Fin n} (hk : ∀ j, 0 ≤ B k j) (hkk : B k k = 0)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (hcol : ∀ i, C i ℓ = if i = k then s else 0)
    (hrowB : ∀ j, Bt ℓ j = s * ∑ a, B k a * C a j) (hℓℓ : Bt ℓ ℓ = 0) :
    leftE s k B * (C * (1 + rowE (-s) ℓ Bt)) = leftE (-s) k B * (C * (1 + rowE s ℓ Bt)) := by
  have hs' : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
  have hy : ∑ a, B k a * C a ℓ = 0 := by
    have := hrowB ℓ; rw [hℓℓ] at this
    rcases hs with rfl | rfl <;> linarith
  ext i j
  rw [leftE_mul_apply hk hkk hs, leftE_mul_apply hk hkk hs']
  by_cases hi : i = k
  · subst hi
    simp only [mul_one_add_rowE_apply, hcol, if_true]
    have hsum : ∀ σ : ℤ, ∑ a, B i a * (C a j + (if a = i then s else 0) *
        (if j = ℓ then -2 else pos (σ * Bt ℓ j))) =
        ∑ a, B i a * C a j := by
      intro σ
      have : ∀ a, B i a * (C a j + (if a = i then s else 0) *
          (if j = ℓ then -2 else pos (σ * Bt ℓ j))) =
          B i a * C a j + (if a = i then B i i * s * (if j = ℓ then -2 else pos (σ * Bt ℓ j))
            else 0) := by
        intro a; by_cases ha : a = i
        · subst ha; simp only [if_true]; ring
        · simp only [ha, if_false]; ring
      rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, hkk, zero_mul, add_zero]
    rw [hsum, hsum]
    by_cases hj : j = ℓ
    · subst hj
      simp only [if_true]
      rw [hy]
      rcases hs with rfl | rfl <;> simp
    · simp only [if_neg hj]
      have hpos : pos (-s * Bt ℓ j) - pos (s * Bt ℓ j) = -s * Bt ℓ j := by
        unfold pos; rcases hs with rfl | rfl <;> simp <;> omega
      rw [hrowB j]
      rcases hs with rfl | rfl
      · simp only [if_neg (by norm_num : (1 : ℤ) ≠ -1)]
        unfold pos; simp
        rcases le_total 0 (∑ a, B i a * C a j) with h | h <;>
          simp [max_eq_left, max_eq_right, h] <;> linarith
      · simp only [if_pos rfl, if_neg (by norm_num : -(-1 : ℤ) ≠ -1)]
        unfold pos; simp
        rcases le_total 0 (∑ a, B i a * C a j) with h | h <;>
          simp [max_eq_left, max_eq_right, h] <;> linarith
  · simp only [if_neg hi, mul_one_add_rowE_apply, hcol, if_neg hi, zero_mul, add_zero]

/-- **The left-end formula at a source.** Let `k` be a source of `B` (`b_kj ≥ 0`). Assume
sign-coherence of the `c`-vectors relative to `B` and to `μ_k(B)`, a family `G` with
`G_tᵀ C_t = 1` whose row `k` is sign-coherent, and the exchange formula `B_t = C_tᵀ B C_t`. Then
for every `ks`, `C^{μ_k B}_{ks} = E(ε) C^{B}_{k :: ks}` with `ε` the sign of row `k` of `G`. -/
theorem leftEnd {B : Mat n} (hB : IsSkew B) {k : Fin n} (hk : ∀ j, 0 ≤ B k j)
    (G : List (Fin n) → Mat n)
    (hG : ∀ ks, (G ks)ᵀ * (seedOf B (k :: ks)).C = 1)
    (hrow : ∀ ks, (∀ j, 0 ≤ G ks k j) ∨ ∀ j, G ks k j ≤ 0)
    (hsc : ∀ ks a, (∀ i, 0 ≤ (seedOf B (k :: ks)).C i a) ∨ ∀ i, (seedOf B (k :: ks)).C i a ≤ 0)
    (hsc1 : ∀ ks a,
      (∀ i, 0 ≤ (seedOf (mutate k B) ks).C i a) ∨ ∀ i, (seedOf (mutate k B) ks).C i a ≤ 0)
    (hexch : ∀ ks, (seedOf B (k :: ks)).B =
      ((seedOf B (k :: ks)).C)ᵀ * B * (seedOf B (k :: ks)).C) :
    ∀ ks, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (∀ j, 0 ≤ ε * G ks k j) ∧
      (seedOf (mutate k B) ks).C = leftE ε k B * (seedOf B (k :: ks)).C := by
  have hkk : B k k = 0 := by have := hB k k; omega
  have hsign : ∀ {ε ε' : ℤ} {x : ℤ}, (ε = 1 ∨ ε = -1) → (ε' = 1 ∨ ε' = -1) → x ≠ 0 →
      0 ≤ ε * x → 0 ≤ ε' * x → ε = ε' := by
    intro ε ε' x hε hε' hx h1 h2
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> first | rfl | omega
  intro ks
  induction ks using List.reverseRecOn with
  | nil =>
    have hC1 : (seedOf B [k]).C = 1 + rowE 1 k B := by
      have := mutate_C_eq_mul (⟨B, 1⟩ : Seed n) k (Or.inl rfl) (fun i => by
        simp only [one_mul]; rw [one_apply]; split_ifs <;> norm_num)
      simpa [seedOf] using this
    have hG0 : G [] = (1 + rowE 1 k B)ᵀ := by
      refine leftInv_unique (hG []) ?_
      rw [hC1, transpose_transpose, one_add_rowE_sq]
    refine ⟨-1, Or.inr rfl, fun j => ?_, ?_⟩
    · rw [hG0, transpose_apply, add_apply, one_apply]
      simp only [rowE]
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj]
    · rw [hC1, show (seedOf (mutate k B) []).C = 1 from rfl, leftE, neg_neg, one_add_rowE_sq]
  | append_singleton ks ℓ ih =>
    obtain ⟨ε, hε, hεG, hC⟩ := ih
    set t := seedOf B (k :: ks) with htdef
    set t1 := seedOf (mutate k B) ks with ht1def
    have hBt : t1.B = t.B := by simp [t, t1]
    have ht' : seedOf B (k :: (ks ++ [ℓ])) = t.mutate ℓ := by
      rw [← List.cons_append, seedOf_append_singleton]
    have ht1' : seedOf (mutate k B) (ks ++ [ℓ]) = t1.mutate ℓ := seedOf_append_singleton _ _ _
    obtain ⟨hs, hsC⟩ := sgnCol_spec (hsc ks ℓ)
    obtain ⟨hs1, hs1C⟩ := sgnCol_spec (hsc1 ks ℓ)
    set s := sgnCol t.C ℓ with hsdef
    set s1 := sgnCol t1.C ℓ with hs1def
    have hCt' : (seedOf B (k :: (ks ++ [ℓ]))).C = t.C * (1 + rowE s ℓ t.B) := by
      rw [ht']; exact mutate_C_eq_mul t ℓ hs hsC
    have hCt1' : (seedOf (mutate k B) (ks ++ [ℓ])).C = t1.C * (1 + rowE s1 ℓ t.B) := by
      rw [ht1', ← hBt]; exact mutate_C_eq_mul t1 ℓ hs1 hs1C
    have hGt' : G (ks ++ [ℓ]) = G ks * (1 + rowE s ℓ t.B)ᵀ := by
      refine leftInv_unique (hG _) ?_
      rw [hCt']; exact leftInv_mul (hG ks) (one_add_rowE_sq _ _ _)
    have hGC : (G ks)ᵀ * t.C = 1 := hG ks
    -- entries of the new row `k` of `G`
    have hGrow : ∀ j, G (ks ++ [ℓ]) k j = if j = ℓ then
        -G ks k ℓ + ∑ a, (if a = ℓ then 0 else pos (s * t.B ℓ a)) * G ks k a else G ks k j := by
      intro j
      rw [hGt', mul_apply]
      simp only [transpose_apply, add_apply, one_apply, rowE]
      by_cases hj : j = ℓ
      · subst hj
        rw [if_pos rfl]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ (fun a => (if a = j then 0 else pos (s * t.B j a)) * G ks k a)
            (Finset.mem_univ j)]
        simp only [if_true, zero_mul, zero_add]
        have : ∑ x ∈ Finset.univ.erase j, G ks k x * ((if j = x then 1 else 0) +
            (if x = j then -2 else pos (s * t.B j x))) =
            ∑ x ∈ Finset.univ.erase j, (if x = j then 0 else pos (s * t.B j x)) * G ks k x :=
          Finset.sum_congr rfl fun x hx => by
            have hxj := Finset.ne_of_mem_erase hx
            rw [if_neg (Ne.symm hxj), if_neg hxj, if_neg hxj]; ring
        rw [this]; ring
      · rw [if_neg hj, Finset.sum_eq_single j (fun a _ ha => by
          rw [if_neg (Ne.symm ha), if_neg hj, zero_add, mul_zero]) (by simp)]
        simp [hj]
    by_cases hcase : ∀ i, t.C i ℓ = if i = k then s else 0
    · -- `c_ℓ = s e_k`: `ε = s`, and the sign flips
      have hrowG := rowG_of_col hGC hs hcase
      have hεs : ε = s := hsign hε hs (by rw [hrowG ℓ, if_pos rfl]; rcases hs with h | h <;>
        rw [h] <;> norm_num) (hεG ℓ) (by rw [hrowG ℓ, if_pos rfl]; rcases hs with h | h <;>
        rw [h] <;> norm_num)
      rw [hεs] at hC hεG
      have hcol1 : ∀ i, t1.C i ℓ = if i = k then -s else 0 := by
        intro i
        rw [hC, leftE_mul_apply hk hkk hs]
        by_cases hi : i = k
        · subst hi
          simp only [if_true, hcase]
          have : ∑ x, B i x * (if x = i then s else 0) = 0 := by
            rw [Finset.sum_eq_single i (fun a _ ha => by rw [if_neg ha, mul_zero])
              (by simp), if_pos rfl, hkk, zero_mul]
          rw [this]; split_ifs <;> ring
        · rw [if_neg hi, if_neg hi, hcase i, if_neg hi]
      have hneg : -s = 1 ∨ -s = -1 := by rcases hs with h | h <;> rw [h] <;> simp
      have hs1v : s1 = -s := sgnCol_of_col hneg hcol1
      refine ⟨-s, hneg, fun j => ?_, ?_⟩
      · rw [hGrow j]
        by_cases hj : j = ℓ
        · subst hj
          simp only [if_true]
          have : ∑ a, (if a = j then 0 else pos (s * t.B j a)) * G ks k a = 0 :=
            Finset.sum_eq_zero fun a _ => by
              by_cases ha : a = j
              · rw [if_pos ha, zero_mul]
              · rw [hrowG a]; simp [ha]
          rw [this, hrowG j, if_pos rfl]
          rcases hs with h | h <;> rw [h] <;> norm_num
        · rw [if_neg hj, hrowG j, if_neg hj, mul_zero]
      · rw [hCt1', hCt', hs1v, hC, Matrix.mul_assoc]
        refine leftE_flip hk hkk hs hcase (fun j => ?_) ?_
        · rw [hexch ks]
          simp only [mul_apply, transpose_apply]
          rw [Finset.sum_congr rfl fun b _ => by
            rw [Finset.sum_eq_single k (fun a _ ha => by rw [hcase a, if_neg ha, zero_mul])
              (by simp), hcase k, if_pos rfl]]
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        · have h2 : t.B ℓ ℓ = -t.B ℓ ℓ := by
            rw [htdef, seedOf_B]; exact mutateSeq_isSkew (k :: ks) hB ℓ ℓ
          omega
    · -- otherwise nothing changes
      have hex : ∃ i, i ≠ k ∧ t.C i ℓ ≠ 0 := by
        by_contra hno
        push Not at hno
        have hrow0 : ∀ j, j ≠ ℓ → G ks k j = 0 := by
          intro j hj
          have := congrFun (congrFun hGC j) ℓ
          rw [mul_apply, Finset.sum_eq_single k (fun a _ ha => by rw [hno a ha, mul_zero])
            (by simp), transpose_apply, one_apply, if_neg hj] at this
          have hu : t.C k ℓ = 1 ∨ t.C k ℓ = -1 := by
            have h2 := congrFun (congrFun hGC ℓ) ℓ
            rw [mul_apply, Finset.sum_eq_single k (fun a _ ha => by rw [hno a ha, mul_zero])
              (by simp), transpose_apply, one_apply, if_pos rfl] at h2
            exact (Int.eq_one_or_neg_one_of_mul_eq_one' h2).elim (fun h => Or.inl h.2)
              (fun h => Or.inr h.2)
          rcases hu with h | h <;> rw [h] at this <;> linarith
        obtain ⟨hu, hcolG⟩ := col_of_rowG hGC hrow0
        apply hcase
        intro i
        rw [hcolG i]
        by_cases hi : i = k
        · subst hi
          rw [if_pos rfl, if_pos rfl]
          have key := hsC i; rw [hcolG i, if_pos rfl] at key
          rcases hu with h | h <;> rcases hs with h' | h' <;> simp only [h, h'] at key ⊢ <;>
            omega
        · rw [if_neg hi, if_neg hi]
      obtain ⟨i0, hi0k, hi0⟩ := hex
      have hs1s : s1 = s := by
        have h1 : t1.C i0 ℓ = t.C i0 ℓ := by
          rw [hC, leftE_mul_apply hk hkk hε, if_neg hi0k]
        exact hsign hs1 hs hi0 (h1 ▸ hs1C i0) (hsC i0)
      refine ⟨ε, hε, fun j => ?_, ?_⟩
      · obtain ⟨ε'', hε'', hε''G⟩ : ∃ ε'' : ℤ, (ε'' = 1 ∨ ε'' = -1) ∧
            ∀ j, 0 ≤ ε'' * G (ks ++ [ℓ]) k j := by
          rcases hrow (ks ++ [ℓ]) with h | h
          · exact ⟨1, Or.inl rfl, fun j => by simpa using h j⟩
          · exact ⟨-1, Or.inr rfl, fun j => by have := h j; linarith⟩
        have : ε'' = ε := by
          by_cases hj0 : ∃ j0, j0 ≠ ℓ ∧ G ks k j0 ≠ 0
          · obtain ⟨j0, hj0ℓ, hj0⟩ := hj0
            have hsame : G (ks ++ [ℓ]) k j0 = G ks k j0 := by rw [hGrow j0, if_neg hj0ℓ]
            exact hsign hε'' hε hj0 (hsame ▸ hε''G j0) (hεG j0)
          · push Not at hj0
            exfalso
            obtain ⟨hu, hcolG⟩ := col_of_rowG hGC hj0
            apply hcase
            intro i
            rw [hcolG i]
            by_cases hi : i = k
            · subst hi
              rw [if_pos rfl, if_pos rfl]
              have key := hsC i; rw [hcolG i, if_pos rfl] at key
              rcases hu with h | h <;> rcases hs with h' | h' <;> simp only [h, h'] at key ⊢ <;>
                omega
            · rw [if_neg hi, if_neg hi]
        rw [← this]; exact hε''G j
      · rw [hCt1', hCt', hs1s, hC, Matrix.mul_assoc]

end QuiverMutation
