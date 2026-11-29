import QuiverMutation.Affine.Words

/-!
# The shear data exists on affine components

* `length_playList_full`: at positive level the play from `(1, …, 1)` never stops;
* `invRoot_mem`, `invRoot_injective`: the inversion roots of a positive play are distinct elements of `N(q)`;
* `exists_cong_pair`: among `classBound m + 1` of them, two are congruent modulo `δ` (`card_classes_le`);
* `discF_some`, `pathWords_total`, **`shearF_some`**.
-/

namespace QuiverMutation

namespace Affine

open UGFinite

set_option linter.unusedSectionVars false

variable {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} {δ : Fin m → ℤ}

lemma evG_pos_of_level {q : Fin m → ℤ} (hA : AffData M δ) (h : 0 < evG q δ) : ∃ a, 0 < q a := by
  by_contra hc; push Not at hc
  have := evG_nonpos hc (fun j => (hA.pos j).le)
  linarith

lemma firstPos_isSome_of_level {q : Fin m → ℤ} (hA : AffData M δ) (h : 0 < evG q δ) :
    (firstPos q).isSome := by
  obtain ⟨a, ha⟩ := evG_pos_of_level hA h
  rcases hf : firstPos q with _ | b
  · exact absurd ha (not_lt.2 (firstPos_none hf a))
  · rfl

/-- At positive level the play never stops. -/
lemma playList_spec (hA : AffData M δ) :
    ∀ (s : ℕ) (q : Fin m → ℤ), 0 < evG q δ → (playList M q s).length = s ∧ PosPlay M q (playList M q s) := by
  intro s
  induction s with
  | zero => intro q _; exact ⟨rfl, trivial⟩
  | succ s ih =>
    intro q hq
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (firstPos_isSome_of_level hA hq)
    simp only [playList, ha]
    have hq' : 0 < evG (fireG M q a) δ := by rw [evG_fire_delta hA]; exact hq
    obtain ⟨h1, h2⟩ := ih _ hq'
    exact ⟨by simp [h1], firstPos_some ha, h2⟩

lemma invRoot_cons (w : List (Fin m)) (a a0 : Fin m) (j : ℕ) :
    invRoot M (a :: w) a0 (j + 1) = UGFinite.refl M a (invRoot M w a0 j) := by
  simp [invRoot, rootW]

lemma invRoot_zero (w : List (Fin m)) (a a0 : Fin m) : invRoot M (a :: w) a0 0 = e a := by
  simp [invRoot, rootW]

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- The inversion roots of a positive play lie in `N(q)`. -/
lemma invRoot_mem (hA : AffData M δ) (a0 : Fin m) :
    ∀ (w : List (Fin m)) (q : Fin m → G), PosPlay M q w → ∀ j < w.length, invRoot M w a0 j ∈ Nset M q := by
  intro w
  induction w with
  | nil => intro q _ j hj; simp at hj
  | cons a w ih =>
    intro q hw j hj
    obtain ⟨ha, hw'⟩ := hw
    rcases j with _ | j
    · rw [invRoot_zero]; exact e_mem_Nset hA.gcm ha
    · rw [invRoot_cons]
      obtain ⟨hz, hpos⟩ := ih _ hw' j (by simp at hj; omega)
      rw [evG_fire hA.gcm] at hpos
      have hza : invRoot M w a0 j ≠ e a := by
        intro he; rw [he, refl_e hA.gcm, evG_neg, evG_e] at hpos
        exact absurd hpos (not_lt.2 (neg_nonpos.2 ha.le))
      exact ⟨(refl_mem_aff hA hz hza).1, hpos⟩

lemma neg_e_not_mem (a : Fin m) : -e a ∉ UGFinite.S M := by
  intro h
  have := h.1 a
  simp [e] at this

/-- The inversion roots of a positive play are distinct. -/
lemma invRoot_injective (hA : AffData M δ) (a0 : Fin m) :
    ∀ (w : List (Fin m)) (q : Fin m → G), PosPlay M q w → ∀ j j', j < j' → j' < w.length →
      invRoot M w a0 j ≠ invRoot M w a0 j' := by
  intro w
  induction w with
  | nil => intro q _ j j' _ hj; simp at hj
  | cons a w ih =>
    intro q hw j j' hjj hj'
    obtain ⟨ha, hw'⟩ := hw
    obtain ⟨j'', rfl⟩ : ∃ j'', j' = j'' + 1 := ⟨j' - 1, by omega⟩
    rw [invRoot_cons]
    rcases j with _ | j
    · rw [invRoot_zero]
      intro h
      have hm := (invRoot_mem hA a0 w _ hw' j'' (by simp at hj'; omega)).1
      have : invRoot M w a0 j'' = -e a := by
        rw [← refl_refl hA.gcm a (invRoot M w a0 j''), ← h, refl_e hA.gcm]
      exact neg_e_not_mem a (this ▸ hm)
    · rw [invRoot_cons]
      intro h
      exact ih _ hw' j j'' (by omega) (by simp at hj'; omega) (refl_injective hA.gcm a h)

lemma Q_zero_of_cong (hA : AffData M δ) {u w : Fin m → ℤ} (h : Cong δ u w) : Q M (u - w) (u - w) = 0 := by
  obtain ⟨a, k, ha, h⟩ := h
  have h1 : Q M (a • (u - w)) (a • (u - w)) = a * a * Q M (u - w) (u - w) := by
    rw [Q_smul_left, Q_smul_right]; ring
  rw [h, Q_smul_left, Q_smul_right, Q_delta_left hA] at h1
  have : a * a * Q M (u - w) (u - w) = 0 := by linarith
  rcases mul_eq_zero.1 this with h2 | h2
  · exact absurd (mul_self_eq_zero.1 h2) ha
  · exact h2

/-- **Pigeonhole.** Among more than `classBound m` inversion roots, two are congruent modulo `δ`. -/
lemma exists_cong_pair (hA : AffData M δ) (a0 : Fin m) {w : List (Fin m)} {q : Fin m → ℤ}
    (hw : PosPlay M q w) (hlen : classBound m < w.length) :
    ∃ j j', j < j' ∧ j' < w.length ∧
      Q M (invRoot M w a0 j - invRoot M w a0 j') (invRoot M w a0 j - invRoot M w a0 j') = 0 := by
  by_contra hc
  push Not at hc
  set T := (Finset.range (classBound m + 1)).image (invRoot M w a0) with hT
  have hinj : Set.InjOn (invRoot M w a0) ↑(Finset.range (classBound m + 1)) := by
    intro j hj j' hj' he
    simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact invRoot_injective hA a0 w q hw j j' h (by omega) he
    · exact invRoot_injective hA a0 w q hw j' j h (by omega) he.symm
  have hcard : T.card = classBound m + 1 := by
    rw [hT, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hnorm : ∀ v ∈ T, Q M v v = 2 := by
    intro v hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    unfold invRoot; rw [Q_rootW hA.gcm, Q_e_e hA.gcm]
  have hinc : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ Cong δ u v := by
    intro u hu v hv huv hcong
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hv
    simp only [Finset.mem_range] at hj hj'
    have hq := Q_zero_of_cong hA hcong
    rcases lt_trichotomy j j' with h | h | h
    · exact hc j j' h (by omega) hq
    · exact huv (by rw [h])
    · have hq' : Q M (invRoot M w a0 j' - invRoot M w a0 j) (invRoot M w a0 j' - invRoot M w a0 j) = 0 := by
        rw [show invRoot M w a0 j' - invRoot M w a0 j = -(invRoot M w a0 j - invRoot M w a0 j') by abel,
          Q_neg_left, Q_neg_right, neg_neg, hq]
      exact hc j' j h (by omega) hq'
  have := card_classes_le hA T hnorm hinc
  rw [hcard, Fintype.card_fin] at this
  unfold classBound at this
  omega

lemma findPair_mem {w : List (Fin m)} {a0 : Fin m} {j j' : ℕ} (h : findPair M w a0 = some (j, j')) :
    j < j' ∧ j' < w.length ∧
      Q M (invRoot M w a0 j - invRoot M w a0 j') (invRoot M w a0 j - invRoot M w a0 j') = 0 := by
  unfold findPair at h
  have hm := List.mem_of_mem_head? h
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hm
  obtain ⟨j1, hj1, j2, hj2, he⟩ := hm
  split_ifs at he with hc
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨hc.1, hj2, hc.2⟩

lemma findPair_isSome {w : List (Fin m)} {a0 : Fin m} {j j' : ℕ} (hjj : j < j') (hj' : j' < w.length)
    (hq : Q M (invRoot M w a0 j - invRoot M w a0 j') (invRoot M w a0 j - invRoot M w a0 j') = 0) :
    (findPair M w a0).isSome := by
  unfold findPair
  rw [List.isSome_head?, ← List.length_pos_iff, List.length_pos_iff_exists_mem]
  refine ⟨(j, j'), ?_⟩
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
  exact ⟨j, by omega, j', hj', by rw [if_pos ⟨hjj, hq⟩]⟩

/-- **The discrepancy exists** on an affine component. -/
lemma discF_isSome (hA : AffData M δ) (a0 : Fin m) : (discF M a0).isSome := by
  set w := playList M (fun _ => 1) (classBound m + 1) with hw
  have hlev : 0 < evG (fun _ : Fin m => (1 : ℤ)) δ := by
    unfold evG; simp only [smul_eq_mul, mul_one]
    exact Finset.sum_pos (fun i _ => hA.pos i) ⟨a0, Finset.mem_univ _⟩
  obtain ⟨hlen, hpp⟩ := playList_spec hA (classBound m + 1) _ hlev
  obtain ⟨j, j', hjj, hj', hq⟩ := exists_cong_pair hA a0 hpp (by rw [hlen]; omega)
  obtain ⟨⟨k, k'⟩, hk⟩ := Option.isSome_iff_exists.1 (findPair_isSome (a0 := a0) hjj hj' hq)
  obtain ⟨hkk, hk', hq'⟩ := findPair_mem hk
  have hne := invRoot_injective hA a0 w _ hpp k k' hkk hk'
  obtain ⟨a, c, ha, hac⟩ := ker_rat hA hq'
  have hc : c ≠ 0 := by
    rintro rfl
    apply hne
    have : a • (invRoot M w a0 k - invRoot M w a0 k') = 0 := by rw [hac]; simp
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left ha)
  have hcomp : ∀ i, a * (invRoot M w a0 k i - invRoot M w a0 k' i) = c * δ i := fun i => by
    have := congr_fun hac i; simpa using this
  unfold discF
  have hk2 : findPair M w a0 = some (k, k') := hk
  simp only [← hw]
  rw [hk2]
  simp only
  -- the sign of `c / a`
  rcases lt_or_gt_of_ne hc with hcn | hcp <;> rcases lt_or_gt_of_ne ha with han | hap
  · -- c < 0, a < 0: z_k − z_k' > 0
    have : ∀ i, 0 < invRoot M w a0 k i - invRoot M w a0 k' i := fun i => by
      have h1 := hcomp i; have h2 := hA.pos i; nlinarith
    rw [if_neg (by simp only [decide_eq_true_eq, not_forall]; exact ⟨a0, by have := this a0; omega⟩),
      if_pos (by simpa using this)]; rfl
  · -- c < 0, a > 0: z_k' − z_k > 0
    have : ∀ i, 0 < invRoot M w a0 k' i - invRoot M w a0 k i := fun i => by
      have h1 := hcomp i; have h2 := hA.pos i; nlinarith
    rw [if_pos (by simpa using this)]; rfl
  · have : ∀ i, 0 < invRoot M w a0 k' i - invRoot M w a0 k i := fun i => by
      have h1 := hcomp i; have h2 := hA.pos i; nlinarith
    rw [if_pos (by simpa using this)]; rfl
  · have : ∀ i, 0 < invRoot M w a0 k i - invRoot M w a0 k' i := fun i => by
      have h1 := hcomp i; have h2 := hA.pos i; nlinarith
    rw [if_neg (by simp only [decide_eq_true_eq, not_forall]; exact ⟨a0, by have := this a0; omega⟩),
      if_pos (by simpa using this)]; rfl

/-! ### Path words exist on connected components -/

lemma pathsStep_mono (paths : Fin m → Option (List (Fin m))) (c : Fin m) (h : (paths c).isSome) :
    (pathsStep M paths c).isSome := by
  obtain ⟨π, hπ⟩ := Option.isSome_iff_exists.1 h
  unfold pathsStep; rw [hπ]; rfl

lemma pathsStep_grow (paths : Fin m → Option (List (Fin m))) {p c : Fin m} (hp : (paths p).isSome)
    (hpc : M p c ≠ 0) : (pathsStep M paths c).isSome := by
  unfold pathsStep
  split
  · rfl
  · split
    · rename_i hnone
      have := List.find?_eq_none.1 hnone p (List.mem_finRange p)
      simp [hp, hpc] at this
    · rename_i p' hp'
      have := List.find?_some hp'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      obtain ⟨π, hπ⟩ := Option.isSome_iff_exists.1 this.1
      rw [hπ]; rfl

/-- **Path words exist** on a connected component. -/
lemma pathWords_total (hconn : Conn M) (a : Fin m) : ∀ c, (pathWords M a c).isSome := by
  set P : ℕ → Fin m → Option (List (Fin m)) := fun k => (pathsStep M)^[k] fun c => if c = a then some [] else none
    with hP
  have hsucc : ∀ k, P (k + 1) = pathsStep M (P k) := fun k => by
    simp only [hP]; rw [Function.iterate_succ_apply']
  set R : ℕ → Finset (Fin m) := fun k => Finset.univ.filter fun c => (P k c).isSome with hR
  have hmono : ∀ k, R k ⊆ R (k + 1) := fun k c hc => by
    simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rw [hsucc]; exact pathsStep_mono _ c hc
  have hgrow : ∀ k p c, p ∈ R k → M p c ≠ 0 → c ∈ R (k + 1) := fun k p c hp hpc => by
    simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [hsucc]; exact pathsStep_grow _ hp hpc
  have ha : a ∈ R 0 := by simp [hR, hP]
  have hclosed : ∀ k, R (k + 1) = R k → R k = Finset.univ := by
    intro k hk
    apply Finset.eq_univ_of_forall
    intro c
    have hp := hconn a c
    induction hp with
    | refl =>
      have : ∀ j, a ∈ R j := fun j => by
        induction j with
        | zero => exact ha
        | succ j ih => exact hmono j ih
      exact this k
    | tail _ hbc ih => rw [← hk]; exact hgrow k _ _ ih hbc
  have hclaim : ∀ k, R k = Finset.univ ∨ k + 1 ≤ (R k).card := by
    intro k
    induction k with
    | zero => right; exact Finset.card_pos.2 ⟨a, ha⟩
    | succ k ih =>
      rcases ih with h | h
      · left; exact Finset.eq_univ_of_forall fun c => hmono k (h ▸ Finset.mem_univ c)
      · by_cases he : R (k + 1) = R k
        · left; rw [he]; exact hclosed k he
        · right
          have hss : R k ⊂ R (k + 1) := Finset.ssubset_iff_subset_ne.2 ⟨hmono k, Ne.symm he⟩
          have := Finset.card_lt_card hss
          omega
  intro c
  rcases hclaim m with h | h
  · have : c ∈ R m := h ▸ Finset.mem_univ c
    simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  · have := Finset.card_le_univ (R m)
    simp at this; omega

/-- **The shear data exists** on a connected affine component. -/
theorem shearF_isSome (hA : AffData M δ) (hconn : Conn M) (a0 : Fin m) : (shearF M a0).isSome := by
  obtain ⟨⟨δ', wu, au, wu', au'⟩, hd⟩ := Option.isSome_iff_exists.1 (discF_isSome hA a0)
  unfold shearF
  rw [hd]
  simp only
  rw [if_pos (decide_eq_true (pathWords_total hconn au))]
  rfl

end Affine

end QuiverMutation
