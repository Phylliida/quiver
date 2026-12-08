import QuiverMutation.CKFin.Cyc

/-!
# Reflection classes of acyclic cycle quivers (CKFin)

* `mutate_cycQ`: at a vertex `k` whose two edges point the same way relative to `k` (a sink or a
  source), mutation exchanges the orientations of the two edges at `k`.
* `cycQ_reach`: two acyclic orientations with the same number `p` of arrows in the direction of
  `finRotate` are related by reflections (bubble sort of the orientation word).
* `cycQ_reverse`: relabelling by `a ↦ −a` turns `p` into `n − p`.
-/

namespace QuiverMutation

namespace CKFin

open Matrix

variable {n : ℕ}

/-- The previous vertex. -/
abbrev prv (k : Fin n) : Fin n := (finRotate n).symm k

lemma rot_prv (k : Fin n) : finRotate n (prv k) = k := Equiv.apply_symm_apply _ _

/-- Exchange the orientations of the two edges at `k`. -/
def swapAt (s : Fin n → Bool) (k : Fin n) : Fin n → Bool := s ∘ Equiv.swap (prv k) k

lemma eq_prv_iff {k j : Fin n} : j = prv k ↔ k = finRotate n j := by
  constructor
  · rintro rfl; exact (rot_prv k).symm
  · rintro rfl; exact (Equiv.symm_apply_apply _ _).symm

lemma cycQ_row (s : Fin n → Bool) (k j : Fin n) :
    cycQ n s k j = if j = finRotate n k then (if s k then 1 else -1)
      else if j = prv k then (if s (prv k) then -1 else 1) else 0 := by
  unfold cycQ
  by_cases h1 : j = finRotate n k
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : k = finRotate n j
    · have h3 : j = prv k := eq_prv_iff.2 h2
      rw [if_pos h2, if_pos h3, ← h3]
    · rw [if_neg h2, if_neg (fun h => h2 (eq_prv_iff.1 h))]

lemma cycQ_col (s : Fin n → Bool) (i k : Fin n) :
    cycQ n s i k = if i = prv k then (if s (prv k) then 1 else -1)
      else if i = finRotate n k then (if s k then -1 else 1) else 0 := by
  unfold cycQ
  by_cases h1 : k = finRotate n i
  · have h3 : i = prv k := eq_prv_iff.2 h1
    rw [if_pos h1, if_pos h3, ← h3]
  · rw [if_neg h1, if_neg (fun h => h1 (eq_prv_iff.1 h))]

lemma cycQ_diag (hn : 2 ≤ n) (s : Fin n → Bool) (k : Fin n) : cycQ n s k k = 0 := by
  have h1 : ¬ k = finRotate n k := fun h => finRotate_ne_self hn k h.symm
  unfold cycQ; rw [if_neg h1, if_neg h1]

lemma cycQ_isSinkOrSource (hn : 3 ≤ n) {s : Fin n → Bool} {k : Fin n} (hk : s (prv k) ≠ s k) :
    IsSinkOrSource (cycQ n s) k := by
  have hpk : prv k ≠ k := fun h => finRotate_ne_self (by omega) (prv k) (by rw [rot_prv, h])
  unfold IsSinkOrSource
  rcases Bool.eq_false_or_eq_true (s k) with h1 | h1
  · -- `s k = true`, `s (prv k) = false`: a source
    have h2 : s (prv k) = false := by rw [h1] at hk; simpa using hk
    left; intro j
    simp only [cycQ]
    by_cases hj1 : j = finRotate n k
    · rw [if_pos hj1, h1]; simp
    · by_cases hj2 : k = finRotate n j
      · have : j = prv k := eq_prv_iff.2 hj2
        rw [if_neg hj1, if_pos hj2, this, h2]; simp
      · rw [if_neg hj1, if_neg hj2]
  · have h2 : s (prv k) = true := by rw [h1] at hk; simpa using hk
    right; intro j
    simp only [cycQ]
    by_cases hj1 : j = finRotate n k
    · rw [if_pos hj1, h1]; simp
    · by_cases hj2 : k = finRotate n j
      · have : j = prv k := eq_prv_iff.2 hj2
        rw [if_neg hj1, if_pos hj2, this, h2]; simp
      · rw [if_neg hj1, if_neg hj2]

/-- **Reflection at a sink or source of a cycle exchanges the orientations of its two edges.** -/
lemma mutate_cycQ (hn : 3 ≤ n) {s : Fin n → Bool} {k : Fin n} (hk : s (prv k) ≠ s k) :
    mutate k (cycQ n s) = cycQ n (swapAt s k) := by
  rw [mutate_eq_flipAcross (cycQ_isSkew hn s) (cycQ_isSinkOrSource hn hk)]
  have hpk : prv k ≠ k := fun h => finRotate_ne_self (by omega) (prv k) (by rw [rot_prv, h])
  have hkr : finRotate n k ≠ prv k := by
    intro h
    apply finRotate_finRotate_ne hn (prv k)
    rw [rot_prv, h]
  have hsw1 : swapAt s k k = s (prv k) := by simp [swapAt]
  have hsw2 : swapAt s k (prv k) = s k := by simp [swapAt]
  have hsw3 : ∀ j, j ≠ k → j ≠ prv k → swapAt s k j = s j := by
    intro j h1 h2
    show s (Equiv.swap (prv k) k j) = s j
    rw [Equiv.swap_apply_of_ne_of_ne h2 h1]
  have hnot : s (prv k) = !s k := by
    cases h : s k <;> cases h' : s (prv k) <;> simp_all
  ext i j
  simp only [flipAcross_apply, Finset.mem_singleton]
  by_cases hi : i = k <;> by_cases hj : j = k
  · rw [hi, hj, if_pos Iff.rfl, cycQ_diag (by omega), cycQ_diag (by omega)]
  · rw [if_neg (by rw [hi]; tauto), hi, cycQ_row, cycQ_row, hsw1, hsw2, hnot]
    by_cases h1 : j = finRotate n k
    · rw [if_pos h1, if_pos h1]; cases s k <;> simp
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : j = prv k
      · rw [if_pos h2, if_pos h2]; cases s k <;> simp
      · rw [if_neg h2, if_neg h2]; simp
  · rw [if_neg (by rw [hj]; tauto), hj, cycQ_col, cycQ_col, hsw1, hsw2, hnot]
    by_cases h1 : i = prv k
    · rw [if_pos h1, if_pos h1]; cases s k <;> simp
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : i = finRotate n k
      · rw [if_pos h2, if_pos h2]; cases s k <;> simp
      · rw [if_neg h2, if_neg h2]; simp
  · rw [if_pos (by tauto)]
    unfold cycQ
    by_cases hj1 : j = finRotate n i
    · rw [if_pos hj1, if_pos hj1]
      have : i ≠ prv k := by
        intro h; apply hj; rw [hj1, h, rot_prv]
      rw [hsw3 i hi this]
    · by_cases hj2 : i = finRotate n j
      · rw [if_neg hj1, if_pos hj2, if_neg hj1, if_pos hj2]
        have : j ≠ prv k := by
          intro h; apply hi; rw [hj2, h, rot_prv]
        rw [hsw3 j hj this]
      · rw [if_neg hj1, if_neg hj2, if_neg hj1, if_neg hj2]

/-! ### Bubble sort of the orientation word -/

/-- The canonical word: the first `p` edges oriented like `finRotate`. -/
def cw (n p : ℕ) : Fin n → Bool := fun k => decide (k.val < p)

/-- The sum of the positions of the `true` letters. -/
def wpos (s : Fin n → Bool) : ℕ := ∑ k, if s k then k.val else 0

lemma prv_succ {i : ℕ} (h : i + 1 < n) : prv (⟨i + 1, h⟩ : Fin n) = ⟨i, by omega⟩ := by
  rw [eq_comm, eq_prv_iff]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hne : (⟨i, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
    intro e; have := congrArg Fin.val e; simp at this; omega
  ext; rw [coe_finRotate_of_ne_last hne]

/-- If no `false` is followed by a `true`, the word is canonical. -/
lemma eq_cw_of_no_descent (s : Fin n → Bool)
    (h : ∀ i : ℕ, ∀ hi : i + 1 < n, s ⟨i, by omega⟩ = false → s ⟨i + 1, hi⟩ = false) :
    s = cw n (pcount s) := by
  classical
  have hmono : ∀ i j : Fin n, i ≤ j → s i = false → s j = false := by
    intro i j hij hi
    obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
    induction d generalizing j with
    | zero => have : j = i := Fin.ext (by omega); rw [this]; exact hi
    | succ d ih =>
      have hlt : i.val + d + 1 < n := by have := j.isLt; omega
      have h1 := ih ⟨i.val + d, by omega⟩ (by simp [Fin.le_def]) rfl
      have := h (i.val + d) hlt h1
      have hj : j = ⟨i.val + d + 1, hlt⟩ := Fin.ext (by simp; omega)
      rw [hj]; exact this
  funext k
  simp only [cw]
  rcases Bool.eq_false_or_eq_true (s k) with hk | hk
  · -- `s k = true`: all positions `≤ k` are `true`
    rw [hk]
    have hsub : (Finset.univ.filter fun i : Fin n => i ≤ k) ⊆ Finset.univ.filter fun i => s i = true := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hf
      have := hmono i k hi (by simpa using hf)
      rw [hk] at this; exact Bool.noConfusion this
    have hcard : (Finset.univ.filter fun i : Fin n => i ≤ k).card = k.val + 1 := by
      rw [show (Finset.univ.filter fun i : Fin n => i ≤ k) = Finset.Iic k by ext; simp]
      simp
    have := Finset.card_le_card hsub
    rw [hcard] at this
    simp only [pcount]
    exact (decide_eq_true (by omega)).symm
  · rw [hk]
    have hsub : (Finset.univ.filter fun i => s i = true) ⊆ Finset.univ.filter fun i : Fin n => i < k := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hle; push Not at hle
      have := hmono k i hle hk
      rw [hi] at this; exact Bool.noConfusion this
    have hcard : (Finset.univ.filter fun i : Fin n => i < k).card = k.val := by
      rw [show (Finset.univ.filter fun i : Fin n => i < k) = Finset.Iio k by ext; simp]
      simp
    have := Finset.card_le_card hsub
    rw [hcard] at this
    simp only [pcount]
    exact (decide_eq_false (by omega)).symm

lemma swapAt_apply_eq {s : Fin n → Bool} {k j : Fin n} (h1 : j ≠ k) (h2 : j ≠ prv k) :
    swapAt s k j = s j := by
  show s (Equiv.swap (prv k) k j) = s j
  rw [Equiv.swap_apply_of_ne_of_ne h2 h1]

lemma pcount_comp_perm (s : Fin n → Bool) (e : Equiv.Perm (Fin n)) : pcount (s ∘ e) = pcount s := by
  unfold pcount
  apply Finset.card_bij (fun j _ => e j)
  · intro j hj; simpa using hj
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩

lemma pcount_swapAt (s : Fin n → Bool) (k : Fin n) : pcount (swapAt s k) = pcount s :=
  pcount_comp_perm s _

/-- **Same `p` ⇒ reflection equivalent** (any number of `true` letters). -/
theorem cycQ_reach_cw (hn : 3 ≤ n) :
    ∀ (N : ℕ) (s : Fin n → Bool), wpos s = N →
      Relation.ReflTransGen ReflStep (cycQ n s) (cycQ n (cw n (pcount s))) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro s hN
  by_cases hcan : ∀ i : ℕ, ∀ hi : i + 1 < n, s ⟨i, by omega⟩ = false → s ⟨i + 1, hi⟩ = false
  · rw [← eq_cw_of_no_descent s hcan]
  push Not at hcan
  obtain ⟨i, hi, hfi, hti⟩ := hcan
  have hti' : s ⟨i + 1, hi⟩ = true := by simpa using hti
  set k : Fin n := ⟨i + 1, hi⟩
  have hpk : prv k = ⟨i, by omega⟩ := prv_succ hi
  have hk : s (prv k) ≠ s k := by rw [hpk, hfi, hti']; simp
  have hstep : ReflStep (cycQ n s) (cycQ n (swapAt s k)) :=
    ⟨k, cycQ_isSinkOrSource hn hk, (mutate_cycQ hn hk).symm⟩
  have hsw1 : swapAt s k k = false := by simp [swapAt, hpk, hfi]
  have hsw2 : swapAt s k ⟨i, by omega⟩ = true := by
    rw [← hpk]; simp [swapAt, hti']
  have hik : (⟨i, by omega⟩ : Fin n) ≠ k := by intro e; have := congrArg Fin.val e; simp [k] at this
  have hwpos : (wpos (swapAt s k) : ℤ) + 1 = wpos s := by
    unfold wpos
    push_cast
    have hpt : ∀ x : Fin n, (if swapAt s k x = true then ((x.val : ℕ) : ℤ) else 0) =
        (if s x = true then ((x.val : ℕ) : ℤ) else 0) + (if x = ⟨i, by omega⟩ then (i : ℤ) else 0) -
          (if x = k then ((i : ℤ) + 1) else 0) := by
      intro x
      by_cases hx1 : x = ⟨i, by omega⟩
      · subst hx1; rw [hsw2, hfi, if_neg hik]; simp
      · by_cases hx2 : x = k
        · subst hx2; rw [hsw1, hti', if_neg (Ne.symm hik)]; simp [k]
        · rw [swapAt_apply_eq hx2 (by rw [hpk]; exact hx1), if_neg hx1, if_neg hx2]; ring
    rw [Finset.sum_congr rfl (fun x _ => hpt x)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  have := ih (wpos (swapAt s k)) (by omega) (swapAt s k) rfl
  rw [pcount_swapAt] at this
  exact Relation.ReflTransGen.head hstep this

/-- **Two orientations of the `n`-cycle with the same `p` are reflection equivalent.** -/
theorem cycQ_reach (hn : 3 ≤ n) {s s' : Fin n → Bool} (h : pcount s = pcount s') :
    Relation.ReflTransGen ReflStep (cycQ n s) (cycQ n s') := by
  have h1 := cycQ_reach_cw hn _ s rfl
  have h2 := cycQ_reach_cw hn _ s' rfl
  rw [h] at h1
  exact h1.trans (reflTransGen_symm h2)

/-! ### Reversing the cycle -/

lemma rot_rev_rot (hn : 1 ≤ n) (a : Fin n) : finRotate n (Fin.rev (finRotate n a)) = Fin.rev a := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_cases ha : a = Fin.last m
  · subst ha
    rw [finRotate_last]
    have : Fin.rev (0 : Fin (m + 1)) = Fin.last m := by ext; simp
    rw [this, finRotate_last]; ext; simp
  · have h1 : (finRotate (m + 1) a).val = a.val + 1 := coe_finRotate_of_ne_last ha
    have hal : a.val < m := by
      have := a.isLt; have : a.val ≠ m := fun e => ha (Fin.ext (by simp [e])); omega
    have hr : Fin.rev (finRotate (m + 1) a) ≠ Fin.last m := by
      intro e; have := congrArg Fin.val e; rw [Fin.val_rev, h1, Fin.val_last] at this; omega
    ext
    rw [coe_finRotate_of_ne_last hr, Fin.val_rev, Fin.val_rev, h1]; omega

/-- The reversed orientation word. -/
def revWord (s : Fin n → Bool) : Fin n → Bool := fun a => !s (Fin.rev (finRotate n a))

lemma pcount_revWord (s : Fin n → Bool) : pcount (revWord s) = n - pcount s := by
  classical
  have h1 : revWord s = (fun b => !s b) ∘ ((finRotate n).trans Fin.revPerm) := by
    funext a; simp [revWord]
  rw [h1, pcount_comp_perm]
  unfold pcount
  have h2 := Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ) (fun b : Fin n => s b = true)
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  have h3 : (Finset.univ.filter fun b => (!s b) = true) = Finset.univ.filter fun b => ¬ s b = true := by
    ext b; simp
  rw [h3]; omega

/-- Relabelling by the reversal `a ↦ n - 1 - a` reverses the orientation word. -/
theorem relabel_rev_cycQ (hn : 3 ≤ n) (s : Fin n → Bool) :
    relabel Fin.revPerm (cycQ n s) = cycQ n (revWord s) := by
  have key1 : ∀ a b : Fin n, (Fin.rev b = finRotate n (Fin.rev a) ↔ a = finRotate n b) := by
    intro a b
    constructor
    · intro h
      have h4 : Fin.rev (finRotate n b) = Fin.rev a := by
        apply (finRotate n).injective
        rw [rot_rev_rot (by omega) b, h]
      exact (Fin.rev_injective h4).symm
    · rintro rfl
      exact (rot_rev_rot (by omega) b).symm
  have key2 : ∀ a b : Fin n, (Fin.rev a = finRotate n (Fin.rev b) ↔ b = finRotate n a) :=
    fun a b => key1 b a
  ext a b
  simp only [relabel_apply, Fin.revPerm_apply]
  unfold cycQ
  by_cases h1 : b = finRotate n a
  · rw [if_neg (fun h => not_both_adj hn h1 ((key1 a b).1 h)), if_pos ((key2 a b).2 h1), if_pos h1]
    subst h1
    cases h : s (Fin.rev (finRotate n a)) <;>
      simp only [revWord, h, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false]
  · by_cases h2 : a = finRotate n b
    · rw [if_pos ((key1 a b).2 h2), if_neg h1, if_pos h2]
      subst h2
      cases h : s (Fin.rev (finRotate n b)) <;>
        simp only [revWord, h, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false]
    · rw [if_neg (fun h => h2 ((key1 a b).1 h)), if_neg (fun h => h1 ((key2 a b).1 h)), if_neg h1, if_neg h2]

end CKFin

end QuiverMutation
