import QuiverMutation.GadgetMin.Acyclic

/-!
# The minimum size of a mutation gadget is 4 (milestone GM7)

`docs/size-reduction/GADGET-MIN.md`, §6 and §7.

* **`no_gadget3`**: three active vertices: every gadget equation has shift `0` (strong induction on
  the word: missing index → `two_index3`; repeated cyclically consecutive letters → `shorten`;
  otherwise disconnected → `removeIsolated`, cyclic non-Markov → `cyc_nonMarkov_zero`, Markov →
  `markov_zero`, acyclic → `acyclic_zero`).
* **`no_small_gadget`**: the same for `n ≤ 3` active vertices (embed into three vertices with zero
  rows: `ext`, `ext_gmutateSeq`).
* **`tang_gadget`**: Tang's 4-vertex gadget satisfies (G1)–(G5) (by `decide`).
* **`min_gadget_size`**: a gadget satisfying (G1)–(G5) exists with 4 active vertices and with no fewer.
-/

namespace GadgetMin

open QuiverMutation Tang Matrix

/-! ### Three active vertices -/

lemma isolated_of_not_conn {B : Matrix (Idx 3) (Idx 3) ℤ} (hB : GIsSkew B) (hc : ¬ Conn (ev B)) :
    ∃ k : Fin 3, ∀ j, B (.inl k) (.inl j) = 0 := by
  have hk : ∃ k : Fin 3, ev B (k + 1) = 0 ∧ ev B (k + 2) = 0 := by
    unfold Conn at hc
    by_cases h0 : ev B 0 = 0
    · by_cases h1 : ev B 1 = 0
      · exact ⟨2, by simpa using h0, by simpa using h1⟩
      · have h2 : ev B 2 = 0 := by tauto
        exact ⟨1, by simpa using h2, by simpa using h0⟩
    · have h1 : ev B 1 = 0 := by tauto
      have h2 : ev B 2 = 0 := by tauto
      exact ⟨0, by simpa using h1, by simpa using h2⟩
  obtain ⟨k, h1, h2⟩ := hk
  refine ⟨k, fun j => ?_⟩
  by_cases hj : j = k
  · subst hj; exact hB.diag _
  · rcases fin3_other hj with rfl | rfl
    · rw [act_succ (B := B) k, h2]
    · rw [act_succ2 hB, h1, neg_zero]

/-- **No gadget with three active vertices.** -/
theorem no_gadget3 : ∀ (L : ℕ) (G : Matrix (Idx 3) (Idx 3) ℤ) (w : List (Fin 3)) (δ : ℤ),
    w.length = L → IsGadget 3 G w δ → δ = 0 := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L IH =>
  intro G w δ hL h
  have IH' : ∀ (G' : Matrix (Idx 3) (Idx 3) ℤ) (w' : List (Fin 3)), w'.length < w.length →
      IsGadget 3 G' w' δ → δ = 0 := fun G' w' hlt h' => IH _ (hL ▸ hlt) G' w' δ rfl h'
  -- a missing index
  by_cases hmiss : ∃ k, k ∉ w
  · obtain ⟨k, hk⟩ := hmiss
    exact h.two_index3 k hk
  push Not at hmiss
  have h3 : 3 ≤ w.length := by
    have : (Finset.univ : Finset (Fin 3)) ⊆ w.toFinset := fun k _ => List.mem_toFinset.2 (hmiss k)
    have := Finset.card_le_card this
    simp at this
    exact this.trans (List.toFinset_card_le w)
  have hw : 0 < w.length := by omega
  -- repeated cyclically consecutive letters
  by_cases hrep : ∃ t, kseq w hw t = kseq w hw (t + 1)
  · obtain ⟨t, ht⟩ := hrep
    obtain ⟨G', w', hlen, h'⟩ := h.shorten hw (by omega) t ht
    exact IH' G' w' (by omega) h'
  push Not at hrep
  -- the active block
  by_cases hm : Markov (ev G)
  · exact h.markov_zero hw hrep hm
  by_cases hc : Conn (ev G)
  · by_cases hcy : Cyc (ev G)
    · exact h.cyc_nonMarkov_zero hw hrep hcy hm
    · exact h.acyclic_zero hw h3 hrep hc hcy IH'
  · obtain ⟨k, hk⟩ := isolated_of_not_conn h.1 hc
    exact (h.removeIsolated k hk).two_index3 k (by simp)

/-! ### Fewer active vertices: embedding into three -/

section Embed

variable {n : ℕ}

/-- The partial inverse of the embedding `Idx n ↪ Idx 3`. -/
def pre : Idx 3 → Option (Idx n)
  | .inl a => if h : a.val < n then some (.inl ⟨a.val, h⟩) else none
  | .inr b => some (.inr b)

/-- The embedding `Idx n ↪ Idx 3`. -/
def emb (hn : n ≤ 3) : Idx n → Idx 3 := Sum.map (Fin.castLE hn) id

lemma emb_injective (hn : n ≤ 3) : Function.Injective (emb hn) :=
  Sum.map_injective.2 ⟨Fin.castLE_injective hn, Function.injective_id⟩

lemma pre_emb (hn : n ≤ 3) (x : Idx n) : pre (emb hn x) = some x := by
  rcases x with a | b
  · simp [pre, emb, a.2]
  · rfl

lemma emb_of_pre (hn : n ≤ 3) {x : Idx 3} {a : Idx n} (h : pre x = some a) : emb hn a = x := by
  rcases x with x | x
  · simp only [pre] at h
    split_ifs at h with hx
    cases h
    rfl
  · cases h; rfl

lemma pre_none {x : Idx 3} (h : pre (n := n) x = none) : x ≠ .inr 0 ∧ x ≠ .inr 1 := by
  rcases x with x | x
  · exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩
  · simp [pre] at h

/-- Extend a matrix on `Idx n` by zero rows and columns. -/
def ext (B : Matrix (Idx n) (Idx n) ℤ) : Matrix (Idx 3) (Idx 3) ℤ := fun x y =>
  match pre x, pre y with
  | some a, some b => B a b
  | _, _ => 0

lemma ext_emb (hn : n ≤ 3) (B : Matrix (Idx n) (Idx n) ℤ) (a b : Idx n) :
    ext B (emb hn a) (emb hn b) = B a b := by
  simp [ext, pre_emb]

lemma ext_none_left (B : Matrix (Idx n) (Idx n) ℤ) {x : Idx 3} (hx : pre (n := n) x = none)
    (y : Idx 3) : ext B x y = 0 := by
  simp [ext, hx]

lemma ext_none_right (B : Matrix (Idx n) (Idx n) ℤ) {y : Idx 3} (hy : pre (n := n) y = none)
    (x : Idx 3) : ext B x y = 0 := by
  unfold ext; rw [hy]; cases pre (n := n) x <;> rfl

/-- Mutation commutes with the extension. -/
lemma ext_gmutate (hn : n ≤ 3) (B : Matrix (Idx n) (Idx n) ℤ) (k : Fin n) :
    ext (gmutate (.inl k) B) = gmutate (emb hn (.inl k)) (ext B) := by
  ext x y
  rcases hx : pre (n := n) x with _ | a
  · rw [ext_none_left _ hx, gmutate_apply]
    split_ifs
    · rw [ext_none_left _ hx, neg_zero]
    · rw [ext_none_left _ hx, ext_none_left _ hx, corr_zero_left, add_zero]
  rcases hy : pre (n := n) y with _ | b
  · rw [ext_none_right _ hy, gmutate_apply]
    split_ifs
    · rw [ext_none_right _ hy, neg_zero]
    · rw [ext_none_right _ hy, ext_none_right _ hy, corr_zero_right, add_zero]
  rw [← emb_of_pre hn hx, ← emb_of_pre hn hy, ext_emb, gmutate_apply, gmutate_apply]
  simp only [(emb_injective hn).eq_iff, ext_emb]

lemma ext_gmutateSeq (hn : n ≤ 3) (B : Matrix (Idx n) (Idx n) ℤ) (w : List (Fin n)) :
    ext (gmutateSeq (w.map .inl) B) = gmutateSeq ((w.map (Fin.castLE hn)).map .inl) (ext B) := by
  induction w generalizing B with
  | nil => rfl
  | cons k w ih =>
    simp only [List.map_cons, gmutateSeq_cons]
    rw [ih, ext_gmutate hn]
    rfl

lemma ext_add_sh (hn : n ≤ 3) (B : Matrix (Idx n) (Idx n) ℤ) (c : ℤ) :
    ext (B + c • sh01 n) = ext B + c • sh01 3 := by
  ext x y
  rcases hx : pre (n := n) x with _ | a
  · rw [add_apply, ext_none_left _ hx, ext_none_left _ hx, smul_apply,
      sh01, sh_apply_of_ne (pre_none hx).1 (pre_none hx).2, smul_zero, add_zero]
  rcases hy : pre (n := n) y with _ | b
  · have hy' := pre_none hy
    rw [add_apply, ext_none_right _ hy, ext_none_right _ hy, smul_apply, sh01]
    simp [sh, hy'.1, hy'.2]
  rw [← emb_of_pre hn hx, ← emb_of_pre hn hy, add_apply, ext_emb, ext_emb, add_apply, smul_apply,
    smul_apply]
  congr 2
  rcases a with a | a <;> rcases b with b | b <;> simp [sh01, sh, emb]

lemma skew_ext (hn : n ≤ 3) {B : Matrix (Idx n) (Idx n) ℤ} (hB : GIsSkew B) : GIsSkew (ext B) := by
  intro x y
  rcases hx : pre (n := n) x with _ | a
  · rw [ext_none_left _ hx, ext_none_right _ hx, neg_zero]
  rcases hy : pre (n := n) y with _ | b
  · rw [ext_none_left _ hy, ext_none_right _ hy, neg_zero]
  rw [← emb_of_pre hn hx, ← emb_of_pre hn hy, ext_emb, ext_emb, hB]

lemma even_ext (hn : n ≤ 3) {B : Matrix (Idx n) (Idx n) ℤ}
    (hE : ∀ a b, Even (B (.inl a) (.inl b))) : ∀ a b, Even (ext B (.inl a) (.inl b)) := by
  intro a b
  rcases hx : pre (n := n) (.inl a) with _ | a'
  · rw [ext_none_left _ hx]; exact ⟨0, rfl⟩
  rcases hy : pre (n := n) (.inl b) with _ | b'
  · rw [ext_none_right _ hy]; exact ⟨0, rfl⟩
  have ea := emb_of_pre hn hx; have eb := emb_of_pre hn hy
  rcases a' with a' | a' <;> rcases b' with b' | b'
  · rw [← ea, ← eb, ext_emb]; exact hE a' b'
  all_goals simp [emb] at ea eb

end Embed

/-- **No gadget with at most three active vertices.** -/
theorem no_small_gadget {n : ℕ} (hn : n ≤ 3) {G : Matrix (Idx n) (Idx n) ℤ} {w : List (Fin n)}
    {δ : ℤ} (h : IsGadget n G w δ) : δ = 0 := by
  refine no_gadget3 _ (ext G) (w.map (Fin.castLE hn)) δ rfl
    ⟨skew_ext hn h.1, even_ext hn h.2.1, ?_⟩
  rw [← ext_gmutateSeq hn, h.2.2, ext_add_sh hn]

/-! ### Tang's gadget -/

/-- Tang's 4-vertex gadget, rows and columns `a0 a1 a2 a3 f g`. -/
def tangM : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 2, 0, -2, -2, 0;
     -2, 0, 2, 0, 2, -2;
     0, -2, 0, 2, -2, 2;
     2, 0, -2, 0, 2, 0;
     2, -2, 2, -2, 0, 0;
     0, 2, -2, 0, 0, 0]

/-- Tang's gadget on `Idx 4`. -/
def tangG : Matrix (Idx 4) (Idx 4) ℤ := fun x y => tangM (finSumFinEquiv x) (finSumFinEquiv y)

/-- **Tang's gadget satisfies (G1)–(G5)** with the word `a0 a2 a1 a3` and the shift `8`. -/
theorem tang_gadget : FullGadget 4 tangG [0, 2, 1, 3] 8 := by
  refine ⟨⟨by unfold GIsSkew; decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- **The minimum number of active vertices of a gadget is 4.** -/
theorem min_gadget_size :
    (∃ (G : Matrix (Idx 4) (Idx 4) ℤ) (w : List (Fin 4)) (δ : ℤ), FullGadget 4 G w δ) ∧
      ∀ n < 4, ∀ (G : Matrix (Idx n) (Idx n) ℤ) (w : List (Fin n)) (δ : ℤ),
        ¬ FullGadget n G w δ := by
  refine ⟨⟨tangG, [0, 2, 1, 3], 8, tang_gadget⟩, fun n hn G w δ hF => ?_⟩
  have hδ := no_small_gadget (by omega) hF.1
  have := hF.2.2.2.1
  rw [hδ] at this
  simp at this

end GadgetMin
