import QuiverMutation.Affine.Solve
import QuiverMutation.Affine.CorrectF

/-!
# Words as vector maps: reflections and shears

For a word `g`, `rootW g = s_{g₁} ∘ ⋯ ∘ s_{g_k}` is linear, an isometry of `Q`, fixes `δ`, and has inverse
`rootW g.reverse`. Hence:
* `rootW_reflWord`: the word `w a w⁻¹` acts as the reflection in `rootW w (e a)`;
* `rootW_shear`: the shear word built by `shearF` from a discrepancy `u' = u + δ` acts as
  `x ↦ x − (e_c, x) δ` (`shearF_words_spec`), using the path words (`rootW π (e a) ≡ e c`).
-/

namespace QuiverMutation

namespace Affine

open UGFinite

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {δ : ι → ℤ}

lemma refl_sub_smul (i : ι) (x z : ι → ℤ) (c : ℤ) :
    UGFinite.refl M i (x - c • z) = UGFinite.refl M i x - c • UGFinite.refl M i z := by
  unfold UGFinite.refl
  rw [Q_sub_right, Q_smul_right]
  funext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma refl_add (i : ι) (x z : ι → ℤ) :
    UGFinite.refl M i (x + z) = UGFinite.refl M i x + UGFinite.refl M i z := by
  unfold UGFinite.refl
  rw [Q_add_right]
  funext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma Q_refl_refl (hG : GCM M) (i : ι) (x z : ι → ℤ) :
    Q M (UGFinite.refl M i x) (UGFinite.refl M i z) = Q M x z := by
  unfold UGFinite.refl
  rw [Q_sub_left, Q_sub_right, Q_sub_right, Q_smul_left, Q_smul_right, Q_smul_left, Q_smul_right,
    Q_e_e hG, Q_symm hG x (e i)]
  ring

lemma rootW_append (g g' : List ι) (x : ι → ℤ) : rootW M (g ++ g') x = rootW M g (rootW M g' x) := by
  induction g with
  | nil => rfl
  | cons a g ih => simp only [List.cons_append, rootW, ih]

lemma rootW_sub_smul (g : List ι) (x z : ι → ℤ) (c : ℤ) :
    rootW M g (x - c • z) = rootW M g x - c • rootW M g z := by
  induction g with
  | nil => rfl
  | cons a g ih => simp only [rootW, ih, refl_sub_smul]

lemma rootW_isom (hG : GCM M) (g : List ι) (x z : ι → ℤ) : Q M (rootW M g x) (rootW M g z) = Q M x z := by
  induction g with
  | nil => rfl
  | cons a g ih => simp only [rootW]; rw [Q_refl_refl hG, ih]

lemma rootW_reverse (hG : GCM M) (g : List ι) (x : ι → ℤ) : rootW M g.reverse (rootW M g x) = x := by
  induction g generalizing x with
  | nil => rfl
  | cons a g ih =>
    rw [List.reverse_cons, rootW_append]
    simp only [rootW]
    rw [refl_refl hG, ih]

lemma rootW_reverse' (hG : GCM M) (g : List ι) (x : ι → ℤ) : rootW M g (rootW M g.reverse x) = x := by
  have := rootW_reverse hG g.reverse x
  rwa [List.reverse_reverse] at this

lemma rootW_delta (hA : AffData M δ) (g : List ι) : rootW M g δ = δ := by
  induction g with
  | nil => rfl
  | cons a g ih => simp only [rootW]; rw [ih, refl_delta hA]

/-- **The reflection word acts as the reflection in `rootW w (e a)`.** -/
lemma rootW_reflWord (hG : GCM M) (w : List ι) (a : ι) (x : ι → ℤ) :
    rootW M (w ++ [a] ++ w.reverse) x = reflV M (rootW M w (e a)) x := by
  unfold reflV
  rw [rootW_append, rootW_append]
  simp only [rootW]
  unfold UGFinite.refl
  rw [rootW_sub_smul, rootW_reverse' hG]
  congr 2
  rw [← rootW_isom hG w (e a) (rootW M w.reverse x), rootW_reverse' hG]

/-- **Conjugating a shear.** If `rootW W x = x − (u, x) δ`, then `rootW (g W g⁻¹) x = x − (rootW g u, x) δ`. -/
lemma rootW_conj (hA : AffData M δ) {W : List ι} {u : ι → ℤ}
    (hW : ∀ x, rootW M W x = x - Q M u x • δ) (g : List ι) (x : ι → ℤ) :
    rootW M (g ++ W ++ g.reverse) x = x - Q M (rootW M g u) x • δ := by
  rw [rootW_append, rootW_append, hW, rootW_sub_smul, rootW_reverse' hA.gcm, rootW_delta hA]
  congr 2
  rw [← rootW_isom hA.gcm g u (rootW M g.reverse x), rootW_reverse' hA.gcm]

/-- **The shear word** of a discrepancy `u' = u + δ`. -/
lemma rootW_shear (hA : AffData M δ) {wu wu' : List ι} {au au' : ι}
    (hd : rootW M wu' (e au') = rootW M wu (e au) + δ) (hu : Q M (rootW M wu (e au)) (rootW M wu (e au)) = 2)
    (x : ι → ℤ) :
    rootW M ((wu ++ [au] ++ wu.reverse) ++ (wu' ++ [au'] ++ wu'.reverse)) x = x - Q M (rootW M wu (e au)) x • δ := by
  rw [rootW_append, rootW_reflWord hA.gcm, rootW_reflWord hA.gcm, hd]
  have := shear hA hu 1 x
  simp only [one_smul, one_mul] at this
  exact this

/-- The base shear: `x ↦ x − (e_{a_u}, x) δ`. -/
lemma rootW_base (hA : AffData M δ) {wu wu' : List ι} {au au' : ι}
    (hd : rootW M wu' (e au') = rootW M wu (e au) + δ) (x : ι → ℤ) :
    rootW M (wu.reverse ++ ((wu ++ [au] ++ wu.reverse) ++ (wu' ++ [au'] ++ wu'.reverse)) ++ wu) x = x - Q M (e au) x • δ := by
  have hu : Q M (rootW M wu (e au)) (rootW M wu (e au)) = 2 := by rw [rootW_isom hA.gcm, Q_e_e hA.gcm]
  have := rootW_conj hA (rootW_shear hA hd hu) wu.reverse x
  rw [List.reverse_reverse, rootW_reverse hA.gcm] at this
  exact this

/-! ### Path words and the shear words of `shearF` -/

section Fin

variable {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} {δ : Fin m → ℤ}

lemma pathsStep_some' (M : Matrix (Fin m) (Fin m) ℤ) (paths : Fin m → Option (List (Fin m)))
    {c : Fin m} {π : List (Fin m)} (h : pathsStep M paths c = some π) :
    paths c = some π ∨ ∃ p π', paths p = some π' ∧ p ≠ c ∧ M p c ≠ 0 ∧ π = stepWord M p c ++ π' := by
  unfold pathsStep at h
  split at h
  · rename_i π' hπ'
    simp only [Option.some.injEq] at h; subst h
    exact Or.inl hπ'
  · rename_i hc
    split at h
    · simp at h
    · rename_i p hp
      have hp' := List.find?_some hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hp'
      rcases hq : paths p with _ | π'
      · rw [hq] at h; simp at h
      · rw [hq] at h
        simp only [Option.map_some, Option.some.injEq] at h
        refine Or.inr ⟨p, π', hq, fun e => ?_, hp'.2, h.symm⟩
        subst e; rw [hq] at hc; simp at hc

lemma step_spec (hA : AffData M δ) {p c : Fin m} (hpc : p ≠ c) (hM : M p c ≠ 0) (x : Fin m → ℤ) :
    Q M (rootW M (stepWord M p c) (e p)) x = Q M (e c) x := by
  have hG := hA.gcm
  have h2 := neg_two_le hA p c
  have h0 := hG.off p c hpc
  unfold stepWord
  by_cases hm2 : M p c = -2
  · rw [if_pos hm2]
    simp only [rootW]
    rw [refl_e hG, Q_neg_left]
    have hz : Q M (e p + e c) (e p + e c) = 0 := by
      rw [Q_add_self hG, Q_e_e hG, Q_e_e hG, Q_e_e', hm2]; norm_num
    have := Q_eq_zero_of_psd hG hA.psd hz x
    rw [Q_add_left] at this
    linarith
  · rw [if_neg hm2]
    have hm1 : M p c = -1 := by omega
    have hcp : M c p = -1 := by rw [hG.symm]; exact hm1
    have e1 : rootW M [p, c] (e p) = e c := by
      simp only [rootW]
      unfold UGFinite.refl
      rw [Q_e_e', hcp]
      have : Q M (e p) (e p - (-1 : ℤ) • e c) = 1 := by
        rw [Q_sub_right, Q_smul_right, Q_e_e hG, Q_e_e', hm1]; norm_num
      rw [this]
      funext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e1]

/-- **Path words.** `rootW π (e a)` pairs like `e c`. -/
lemma pathWords_spec (hA : AffData M δ) (a : Fin m) :
    ∀ k (c : Fin m) (π : List (Fin m)),
      ((pathsStep M)^[k] fun c => if c = a then some [] else none) c = some π →
        ∀ x, Q M (rootW M π (e a)) x = Q M (e c) x := by
  intro k
  induction k with
  | zero =>
    intro c π h x
    simp only [Function.iterate_zero, id] at h
    by_cases hc : c = a
    · subst hc; simp only [if_true, Option.some.injEq] at h; subst h; rfl
    · simp [hc] at h
  | succ k ih =>
    intro c π h x
    rw [Function.iterate_succ_apply'] at h
    rcases pathsStep_some' M _ h with h' | ⟨p, π', hp, hpc, hM, rfl⟩
    · exact ih c π h' x
    · rw [rootW_append, ← rootW_reverse' hA.gcm (stepWord M p c) x, rootW_isom hA.gcm,
        ih p π' hp, ← rootW_isom hA.gcm (stepWord M p c), rootW_reverse' hA.gcm, step_spec hA hpc hM]

lemma discF_spec {a0 : Fin m} {δ' : Fin m → ℤ} {wu wu' : List (Fin m)} {au au' : Fin m}
    (h : discF M a0 = some (δ', wu, au, wu', au')) :
    rootW M wu' (e au') = rootW M wu (e au) + δ' ∧ ∀ i, 0 < δ' i := by
  unfold discF at h
  simp only at h
  split at h
  · simp at h
  rename_i j j' _
  split_ifs at h with h1 h2
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    refine ⟨?_, fun i => by have := of_decide_eq_true h1 i; simpa using this⟩
    unfold invRoot; abel
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    refine ⟨?_, fun i => by have := of_decide_eq_true h2 i; simpa using this⟩
    unfold invRoot; abel

/-- **The shear words of `shearF`** act as `x ↦ x − (e_c, x) δ`. -/
theorem shearF_words_spec {a0 : Fin m} {sd : ShearF m} (h : shearF M a0 = some sd)
    (hA : AffData M sd.δ) (c : Fin m) (x : Fin m → ℤ) :
    rootW M (sd.words c) x = x - Q M (e c) x • sd.δ := by
  unfold shearF at h
  split at h
  · simp at h
  rename_i δ' wu au wu' au' hdisc
  split_ifs at h with hall
  simp only [Option.some.injEq] at h
  subst h
  simp only
  obtain ⟨hd, -⟩ := discF_spec hdisc
  have hsome := of_decide_eq_true hall c
  obtain ⟨π, hπ⟩ := Option.isSome_iff_exists.1 hsome
  rw [hπ, Option.getD_some]
  have hbase := rootW_base hA hd
  have := rootW_conj hA (W := wu.reverse ++ ((wu ++ [au] ++ wu.reverse) ++ (wu' ++ [au'] ++ wu'.reverse)) ++ wu)
    (u := e au) hbase π x
  have e2 : reflWord wu au = wu ++ [au] ++ wu.reverse := rfl
  have e3 : reflWord wu' au' = wu' ++ [au'] ++ wu'.reverse := rfl
  rw [e2, e3, this]
  congr 2
  exact pathWords_spec hA au m c π hπ x

end Fin

end Affine

end QuiverMutation
