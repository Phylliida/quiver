import QuiverMutation.GadgetMin.Defs

/-!
# Words with at most two indices, and isolated vertices (milestone GM2)

`docs/size-reduction/GADGET-MIN.md`, §2 (Lemma 3 of the external proof, with the Schur complement of
Lemma 2 written as the integer invariant `J`).

* `Jinv i j f g B = B_ij B_fg + B_fj B_gi − B_fi B_gj` changes sign under `μ_i` and `μ_j`
  (`Jinv_gmutate_left`, `Jinv_gmutate_right`, from the identity `corr_identity`).
* **`two_index`**: a word in two letters `i, j` that restores everything except `B_fg` does not shift
  `B_fg` (case `B_ij ≠ 0`: `J`; case `B_ij = 0`: the normal form `μ_i^a μ_j^b` and zero rows).
* **`IsGadget.removeIsolated`**: an active vertex isolated in the active block can be deleted from the
  word.
* `IsGadget.two_index3`: for three active vertices, a word missing one index has shift `0`.
-/

namespace GadgetMin

open QuiverMutation Tang Matrix

section General

variable {ι : Type*} [DecidableEq ι]

/-- The integer form of the Schur complement invariant for the pair `{i, j}` and the entry `(f, g)`. -/
def Jinv (i j f g : ι) (B : Matrix ι ι ℤ) : ℤ := B i j * B f g + B f j * B g i - B f i * B g j

lemma corr_identity (a b p : ℤ) : p * corr a (-b) + b * corr a p - a * corr b p = 0 := by
  rw [corr_eq, corr_eq, corr_eq, neg_neg]; ring

variable {i j f g : ι}

lemma Jinv_gmutate_left {B : Matrix ι ι ℤ} (hB : GIsSkew B) (hij : i ≠ j) (hif : i ≠ f)
    (hig : i ≠ g) (_hjf : j ≠ f) (_hjg : j ≠ g) :
    Jinv i j f g (gmutate i B) = -Jinv i j f g B := by
  unfold Jinv
  rw [gmutate_apply_left, gmutate_apply_of_ne hif.symm hig.symm, gmutate_apply_of_ne hif.symm hij.symm,
    gmutate_apply_right, gmutate_apply_right, gmutate_apply_of_ne hig.symm hij.symm, hB g i]
  linear_combination (-1 : ℤ) * corr_identity (B f i) (B g i) (B i j)

omit [DecidableEq ι] in
lemma Jinv_swap (B : Matrix ι ι ℤ) (hB : GIsSkew B) : Jinv i j f g B = -Jinv j i f g B := by
  unfold Jinv; rw [hB i j]; ring

lemma Jinv_gmutate_right {B : Matrix ι ι ℤ} (hB : GIsSkew B) (hij : i ≠ j) (hif : i ≠ f)
    (hig : i ≠ g) (hjf : j ≠ f) (hjg : j ≠ g) :
    Jinv i j f g (gmutate j B) = -Jinv i j f g B := by
  rw [Jinv_swap _ (hB.gmutate j), Jinv_gmutate_left hB hij.symm hjf hjg hif hig, Jinv_swap B hB,
    neg_neg]

/-- `B` restored except for a shift `δ` of `(f, g)` with `B + δ sh = B` gives `δ = 0`. -/
lemma delta_zero_of_eq_add {B : Matrix ι ι ℤ} {δ : ℤ} (h : B = B + δ • sh f g) : δ = 0 := by
  have e := congrFun (congrFun h f) g
  rw [add_apply, smul_apply, sh_apply_self, smul_eq_mul, mul_one] at e
  linarith

lemma sh_off {x y : ι} (hx : x ≠ f) (hx' : x ≠ g) (δ : ℤ) : (δ • sh f g) x y = 0 := by
  rw [smul_apply, sh_apply_of_ne hx hx', smul_zero]

/-- Case `B_ij ≠ 0`: sign of `J` and of `B_ij` after a word in `i, j`. -/
lemma Jinv_gmutateSeq {B : Matrix ι ι ℤ} (hB : GIsSkew B) (hij : i ≠ j) (hif : i ≠ f)
    (hig : i ≠ g) (hjf : j ≠ f) (hjg : j ≠ g) (ks : List ι) (hks : ∀ k ∈ ks, k = i ∨ k = j) :
    Jinv i j f g (gmutateSeq ks B) = (-1) ^ ks.length * Jinv i j f g B ∧
      gmutateSeq ks B i j = (-1) ^ ks.length * B i j := by
  induction ks generalizing B with
  | nil => simp
  | cons k ks ih =>
    have hk := hks k (by simp)
    obtain ⟨h1, h2⟩ := ih (hB.gmutate k) (fun l hl => hks l (by simp [hl]))
    rw [gmutateSeq_cons, h1, h2, List.length_cons, pow_succ]
    rcases hk with rfl | rfl
    · rw [Jinv_gmutate_left hB hij hif hig hjf hjg, gmutate_apply_left]; constructor <;> ring
    · rw [Jinv_gmutate_right hB hij hif hig hjf hjg, gmutate_apply_right]; constructor <;> ring

/-- Apply a mutation or not. -/
def pw (b : Bool) (k : ι) (B : Matrix ι ι ℤ) : Matrix ι ι ℤ := if b then gmutate k B else B

lemma pw_gmutate (b : Bool) (k : ι) (B : Matrix ι ι ℤ) : pw b k (gmutate k B) = pw (!b) k B := by
  cases b <;> simp [pw]

/-- Case `B_ij = 0`: the normal form `μ_i^a μ_j^b`. -/
lemma nf_two {B : Matrix ι ι ℤ} (hB : GIsSkew B) (hij : i ≠ j) (h0 : B i j = 0) (ks : List ι)
    (hks : ∀ k ∈ ks, k = i ∨ k = j) : ∃ a b : Bool, gmutateSeq ks B = pw a i (pw b j B) := by
  induction ks generalizing B with
  | nil => exact ⟨false, false, rfl⟩
  | cons k ks ih =>
    have hk := hks k (by simp)
    have h0' : gmutate k B i j = 0 := by
      rcases hk with rfl | rfl <;> simp [h0]
    obtain ⟨a, b, e⟩ := ih (hB.gmutate k) h0' (fun l hl => hks l (by simp [hl]))
    rw [gmutateSeq_cons, e]
    have h0j : B j i = 0 := by rw [hB i j, h0, neg_zero]
    rcases hk with rfl | rfl
    · refine ⟨!a, b, ?_⟩
      have hc : pw b j (gmutate k B) = gmutate k (pw b j B) := by
        cases b
        · rfl
        · exact gmutate_comm hij h0 h0j
      rw [hc, pw_gmutate]
    · exact ⟨a, !b, by rw [pw_gmutate]⟩

/-- **Two indices** (Lemma 2.2). -/
theorem two_index {B : Matrix ι ι ℤ} (hB : GIsSkew B) (hij : i ≠ j) (hif : i ≠ f) (hig : i ≠ g)
    (hjf : j ≠ f) (hjg : j ≠ g) (hfg : f ≠ g) {ks : List ι} (hks : ∀ k ∈ ks, k = i ∨ k = j) {δ : ℤ}
    (h : gmutateSeq ks B = B + δ • sh f g) : δ = 0 := by
  by_cases h0 : B i j = 0
  · obtain ⟨a, b, e⟩ := nf_two hB hij h0 ks hks
    rw [e] at h
    have hj0 : ∀ {X : Matrix ι ι ℤ}, GIsSkew X → gmutate j X = B + δ • sh f g →
        (∀ y, X j y = B j y) → gmutate j X = X := by
      intro X hX hm hrow
      have hz : ∀ y, B j y = 0 := by
        intro y
        have e1 := congrFun (congrFun hm j) y
        rw [gmutate_apply_left, add_apply, sh_off hjf hjg, add_zero, hrow y] at e1
        linarith
      exact gmutate_eq_self_of_row_zero hX fun y => (hrow y).trans (hz y)
    have hb : pw b j B = B + δ • sh f g → δ = 0 := by
      intro hb
      cases b
      · exact delta_zero_of_eq_add hb
      · have hb' : gmutate j B = B + δ • sh f g := hb
        have := hj0 hB hb' (fun _ => rfl)
        exact delta_zero_of_eq_add (this.symm.trans hb')
    apply hb
    cases a
    · exact h
    · set X := pw b j B with hX
      have hXs : GIsSkew X := by cases b <;> simp [hX, pw, hB, hB.gmutate j]
      have hrow : ∀ y, X i y = B i y := by
        intro y
        cases b
        · rfl
        · exact gmutate_row_of_zero hij.symm h0 y
      have hz : ∀ y, B i y = 0 := by
        intro y
        have e1 := congrFun (congrFun h i) y
        simp only [pw, if_true] at e1
        rw [gmutate_apply_left, add_apply, sh_off hif hig, add_zero, hrow y] at e1
        linarith
      have hfix : gmutate i X = X := gmutate_eq_self_of_row_zero hXs fun y => (hrow y).trans (hz y)
      have h' : gmutate i X = B + δ • sh f g := h
      exact hfix.symm.trans h'
  · obtain ⟨h1, h2⟩ := Jinv_gmutateSeq hB hij hif hig hjf hjg ks hks
    rw [h] at h1 h2
    have hij' : (B + δ • sh f g) i j = B i j := by rw [add_apply, sh_off hif hig, add_zero]
    rw [hij'] at h2
    have hpow : ((-1 : ℤ) ^ ks.length) = 1 := by
      have : ((-1 : ℤ) ^ ks.length - 1) * B i j = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · linarith
      · exact absurd h' h0
    have hJ : Jinv i j f g (B + δ • sh f g) = Jinv i j f g B + B i j * δ := by
      simp only [Jinv, add_apply, smul_apply, smul_eq_mul, sh, hif, hig, hjf, hjg, hfg,
        hfg.symm, and_false, and_self, if_true, if_false, mul_zero, add_zero, mul_one]
      ring
    rw [hJ, hpow, one_mul] at h1
    have : B i j * δ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h0

end General

/-! ### Isolated active vertices -/

section Isolated

variable {n : ℕ}

/-- Mutations at active vertices other than `k` keep row `k`, if `k` is isolated in the active
block. -/
lemma row_gmutateSeq_of_isolated {B : Matrix (Idx n) (Idx n) ℤ} {k : Fin n}
    (hk : ∀ j, B (.inl k) (.inl j) = 0) (ws : List (Fin n)) (hws : ∀ l ∈ ws, l ≠ k) (y : Idx n) :
    gmutateSeq (ws.map .inl) B (.inl k) y = B (.inl k) y := by
  induction ws generalizing B with
  | nil => rfl
  | cons l ws ih =>
    have hl := hws l (by simp)
    have hrow : ∀ y, gmutate (.inl l) B (.inl k) y = B (.inl k) y := fun y =>
      gmutate_row_of_zero (fun h => hl (Sum.inl_injective h)) (hk l) y
    simp only [List.map_cons, gmutateSeq_cons]
    rw [ih (fun j => by rw [hrow, hk]) (fun l' hl' => hws l' (by simp [hl'])), hrow]

lemma comm_gmutateSeq_of_isolated {B : Matrix (Idx n) (Idx n) ℤ} (hB : GIsSkew B) {k : Fin n}
    (hk : ∀ j, B (.inl k) (.inl j) = 0) (ws : List (Fin n)) (hws : ∀ l ∈ ws, l ≠ k) :
    gmutateSeq (ws.map .inl) (gmutate (.inl k) B) = gmutate (.inl k) (gmutateSeq (ws.map .inl) B) := by
  induction ws generalizing B with
  | nil => rfl
  | cons l ws ih =>
    have hl := hws l (by simp)
    have hne : (Sum.inl k : Idx n) ≠ .inl l := fun h => hl (Sum.inl_injective h).symm
    have hlk : B (.inl l) (.inl k) = 0 := by rw [hB (.inl k) (.inl l), hk l, neg_zero]
    simp only [List.map_cons, gmutateSeq_cons]
    rw [gmutate_comm hne (hk l) hlk]
    exact ih (hB.gmutate _) (fun j => by
      rw [gmutate_row_of_zero (Ne.symm hne) (hk l), hk]) (fun l' hl' => hws l' (by simp [hl']))

lemma nf_isolated {B : Matrix (Idx n) (Idx n) ℤ} (hB : GIsSkew B) {k : Fin n}
    (hk : ∀ j, B (.inl k) (.inl j) = 0) (w : List (Fin n)) :
    ∃ c : Bool, gmutateSeq (w.map .inl) B =
      pw c (.inl k) (gmutateSeq ((w.filter (· ≠ k)).map .inl) B) := by
  induction w generalizing B with
  | nil => exact ⟨false, rfl⟩
  | cons l w ih =>
    by_cases hl : l = k
    · subst hl
      obtain ⟨c, e⟩ := ih (hB.gmutate _) (fun j => by rw [gmutate_apply_left, hk j, neg_zero])
      refine ⟨!c, ?_⟩
      have hf : (l :: w).filter (· ≠ l) = w.filter (· ≠ l) := by simp
      rw [List.map_cons, gmutateSeq_cons, e, hf,
        comm_gmutateSeq_of_isolated hB hk _ (fun l' hl' => by simpa using (List.mem_filter.1 hl').2),
        pw_gmutate]
    · have hk' : ∀ j, gmutate (.inl l) B (.inl k) (.inl j) = 0 := fun j => by
        rw [gmutate_row_of_zero (fun h => hl (Sum.inl_injective h)) (hk l), hk]
      obtain ⟨c, e⟩ := ih (hB.gmutate _) hk'
      refine ⟨c, ?_⟩
      have hf : (l :: w).filter (· ≠ k) = l :: w.filter (· ≠ k) := by simp [hl]
      rw [List.map_cons, gmutateSeq_cons, e, hf, List.map_cons, gmutateSeq_cons]

/-- **An isolated active vertex can be deleted from the word** (Lemma 2.3). -/
theorem IsGadget.removeIsolated {G : Matrix (Idx n) (Idx n) ℤ} {w : List (Fin n)} {δ : ℤ}
    (h : IsGadget n G w δ) (k : Fin n) (hk : ∀ j, G (.inl k) (.inl j) = 0) :
    IsGadget n G (w.filter (· ≠ k)) δ := by
  refine ⟨h.1, h.2.1, ?_⟩
  obtain ⟨c, e⟩ := nf_isolated h.1 hk w
  have h3 := h.2.2
  rw [e] at h3
  cases c
  · exact h3
  · set X := gmutateSeq ((w.filter (· ≠ k)).map .inl) G with hX
    have hfil : ∀ l ∈ w.filter (· ≠ k), l ≠ k := fun l hl => by simpa using (List.mem_filter.1 hl).2
    have hrow : ∀ y, X (.inl k) y = G (.inl k) y := row_gmutateSeq_of_isolated hk _ hfil
    have hz : ∀ y, G (.inl k) y = 0 := by
      intro y
      have e1 := congrFun (congrFun h3 (.inl k)) y
      simp only [pw, if_true] at e1
      rw [gmutate_apply_left, add_apply, sh01, sh_off Sum.inl_ne_inr Sum.inl_ne_inr, add_zero,
        hrow y] at e1
      linarith
    have hfix : gmutate (.inl k) X = X :=
      gmutate_eq_self_of_row_zero (h.1.gmutateSeq _) fun y => (hrow y).trans (hz y)
    have h3' : gmutate (.inl k) X = G + δ • sh01 n := h3
    exact hfix.symm.trans h3'

end Isolated

/-! ### Three active vertices -/

lemma fin3_other {k l : Fin 3} (h : l ≠ k) : l = k + 1 ∨ l = k + 2 := by
  fin_cases k <;> fin_cases l <;> simp_all

/-- **A word missing an index has shift `0`** (three active vertices). -/
theorem IsGadget.two_index3 {G : Matrix (Idx 3) (Idx 3) ℤ} {w : List (Fin 3)} {δ : ℤ}
    (h : IsGadget 3 G w δ) (k : Fin 3) (hk : k ∉ w) : δ = 0 := by
  have hne : (k + 1 : Fin 3) ≠ k + 2 := by fin_cases k <;> decide
  refine two_index (i := .inl (k + 1)) (j := .inl (k + 2)) (f := .inr 0) (g := .inr 1) h.1
    (fun e => hne (Sum.inl_injective e)) Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
    Sum.inl_ne_inr (by simp) (ks := w.map .inl) ?_
    (show gmutateSeq (w.map .inl) G = G + δ • sh (.inr 0) (.inr 1) from h.2.2)
  intro l hl
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
  rcases fin3_other (show a ≠ k from fun e => hk (e ▸ ha)) with e | e <;> simp [e]

end GadgetMin
