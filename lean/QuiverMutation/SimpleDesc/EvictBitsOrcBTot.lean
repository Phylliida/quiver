import QuiverMutation.SimpleDesc.EvictBitsOrcBGen

/-!
# LEVICT bit costs: the model totals record at most their a-priori bound

`mx_totAtB2`, `mx_totDtB2`, `mx_totAB`, `mx_totDB`: on every input `p`, the operand bound recorded by the
instrumented model total (including its sort: bucket merge or merge sort, whose keys are the entries `X_t`, their
fractional parts, residuals, `½ ± X_t`, `−|ρ_t|`, `−|λ_t|`) is at most the a-priori bound `tot…X _ p`.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

variable {n : ℕ}

lemma totAtX_cast {J : Type} [Fintype J] (n : ℕ) (p : J → ℤ) :
    ((totAtX n p : ℕ) : ℤ) = 2 * (4 * ((n : ℤ) + 1) ^ 2 * ((nrmO p : ℤ) + 1)) ^ 16 := by
  unfold totAtX; push_cast; ring

lemma totDtX_cast {J : Type} [Fintype J] (k : ℕ) (p : J → ℤ) :
    ((totDtX k p : ℕ) : ℤ) = 2 * (8 * ((k : ℤ) + 3) ^ 2 * ((nrmO p : ℤ) + 1)) ^ 12 := by
  unfold totDtX; push_cast; ring

lemma totAX_cast {J : Type} [Fintype J] (m : ℕ) (p : J → ℤ) :
    ((totAX m p : ℕ) : ℤ) = 2 * (4 * ((m : ℤ) + 1) ^ 2 * ((nrmO p : ℤ) + 1)) ^ 4 := by
  unfold totAX; push_cast; ring

lemma totDX_cast {J : Type} [Fintype J] (k : ℕ) (p : J → ℤ) :
    ((totDX k p : ℕ) : ℤ) = 2 * (8 * ((k : ℤ) + 3) ^ 2 * ((nrmO p : ℤ) + 1)) ^ 4 := by
  unfold totDX; push_cast; ring

/-- The `Ã` sort (bucket merge or merge sort) records at most `2B^16` if the keys are `RB _ B`. -/
lemma mx_atSelB_le (n : ℕ) (L : ℚ) (l : Fin (n + 1) → ℚ) {B : ℤ} (hB4 : 4 ≤ B) (hnB : (n : ℤ) + 1 ≤ B)
    (h1 : ∀ t, RB (l t / L) B) (h2 : ∀ t, |⌊l t / L⌋| ≤ B) (h3 : ∀ t, RB (frac (l t / L)) (B ^ 3))
    {X : ℕ} (hX : (X : ℤ) = 2 * B ^ 16) : (atSelB n L l).mx ≤ X := by
  have e4 := arith_at hB4 (by linarith) hnB
  unfold atSelB
  split_ifs
  · refine le_trans (mx_bucketB _ _) ?_
    have e1 := lq_ofFn_le (fun t => l t / L) (V := 2 * B) fun t => hq_le_of_rb (h1 t)
    have e3 : ((∑ t, lv (l t / L) : ℕ) : ℤ) ≤ ((n : ℤ) + 1) * B := by
      push_cast
      calc ∑ t, (lv (l t / L) : ℤ) ≤ ∑ _t : Fin (n + 1), B :=
            sum_le_sum fun t _ => by simp only [lv]; rw [Int.natCast_natAbs]; exact h2 t
        _ = ((n : ℤ) + 1) * B := by simp
    have e2 := lq_map_ofFn_le (fun t => l t / L) frac (V := 2 * B ^ 3) fun t => hq_le_of_rb (h3 t)
    simp only [Nat.cast_add, Nat.cast_one] at e1 e2
    have : ((lq (List.ofFn fun t => l t / L) + lq ((List.ofFn fun t => l t / L).map frac) +
        ∑ t, lv (l t / L) + 1 : ℕ) : ℤ) ≤ X := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith
    exact_mod_cast this
  · refine le_trans (mx_msortB' _) ?_
    have e5 : (0 : ℤ) ≤ ((n : ℤ) + 1) * (2 * B) := by positivity
    have e6 : (0 : ℤ) ≤ ((n : ℤ) + 1) * B := by positivity
    have e2 := lq_ofFn_le (fun t => frac (l t / L)) (V := 2 * B ^ 3) fun t => hq_le_of_rb (h3 t)
    simp only [Nat.cast_add, Nat.cast_one] at e2
    have : (lq (List.ofFn fun t => frac (l t / L)) : ℤ) ≤ X := by linarith
    exact_mod_cast this

/-- **The `Ã_n` total** records at most `totAtX n p`. -/
theorem mx_totAtB2 (n : ℕ) (p : Option (Fin n) → ℤ) : (totAtB2 n p).mx ≤ totAtX n p := by
  have hp := abs_le_nrmO p
  obtain ⟨B, hBdef⟩ : ∃ B : ℤ, B = 4 * ((n : ℤ) + 1) ^ 2 * ((nrmO p : ℤ) + 1) := ⟨_, rfl⟩
  have hl : ∀ t, RB (lamAt n p t / levAt n p) B ∧ |⌊lamAt n p t / levAt n p⌋| ≤ B ∧
      RB (frac (lamAt n p t / levAt n p)) (B ^ 3) := fun t => by
    have h := (totAt_bits n hp).2.1 t
    rw [← hBdef] at h
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hP0 : (0 : ℤ) ≤ nrmO p := by positivity
  have hB4 : 4 ≤ B := by
    have : (1 : ℤ) ≤ ((n : ℤ) + 1) ^ 2 * ((nrmO p : ℤ) + 1) := one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
    rw [hBdef]; nlinarith
  have hnB : (n : ℤ) + 1 ≤ B := by rw [hBdef]; nlinarith
  have hX : ((totAtX n p : ℕ) : ℤ) = 2 * B ^ 16 := by rw [totAtX_cast, hBdef]
  have hsel := mx_atSelB_le n (levAt n p) (lamAt n p) hB4 hnB (fun t => (hl t).1) (fun t => (hl t).2.1)
    (fun t => (hl t).2.2) hX
  exact max_le le_rfl (max_le le_rfl (max_le hsel (max_le le_rfl (Nat.zero_le _))))

lemma arith_b3 {B : ℤ} (hB : 8 ≤ B) : 7 * B ^ 2 + 20 * B + 1 ≤ 3 * B ^ 3 := by
  nlinarith [mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℤ) ≤ B ^ 2)]

/-- The `D̃` sort records at most `2B^12` if the keys `X_t` are `RB _ B` and the residuals `ρ_t` are `RB _ B³`. -/
lemma mx_dtSelB_le (k : ℕ) (L : ℚ) (l : Fin (k + 2) → ℚ) {B : ℤ} (hB8 : 8 ≤ B) (hkB : (k : ℤ) + 2 ≤ B)
    (h1 : ∀ t, RB (l t / L) B) (h2 : ∀ t, RB (l t - L * dtShift k L l t) (B ^ 3))
    {X : ℕ} (hX : (X : ℤ) = 2 * B ^ 12) : (dtSelB X k L l).mx ≤ X := by
  unfold dtSelB
  split_ifs
  · have key : ∀ t, (hq (l t / L) : ℤ) + hq (rres (l t / L)) + hq (dkey (l t / L)) +
        hq (frac (dkey (l t / L))) + lv (dkey (l t / L)) ≤ 3 * B ^ 3 := fun t => by
      have hD : DenB (l t / L) _ _ := (rb_denB (h1 t)).1
      have hDB := (rb_denB (h1 t)).2.1
      have hMB := (rb_denB (h1 t)).2.2
      have hD0 : (0 : ℤ) < ((l t / L).den : ℤ) := by exact_mod_cast (l t / L).pos
      have hM0 : (0 : ℤ) ≤ |(l t / L).num| := abs_nonneg _
      have a1 := hq_le_of_denB hD
      have a2 : (hq (rres (l t / L)) : ℤ) ≤ _ := hq_le_of_denB (Evict.DenB.rres hD)
      have hk := DenB.dkey' hD
      have a3 := hq_le_of_denB hk
      have a4 : (hq (frac (dkey (l t / L))) : ℤ) ≤ _ := hq_le_of_denB (Evict.DenB.frac hk)
      have a5 := lv_le_of_denB hk
      have b1 : (|(l t / L).num| + 1) * ((l t / L).den : ℤ) ≤ (B + 1) * B := by gcongr <;> linarith
      have b2 : (2 * |(l t / L).num| + ((l t / L).den : ℤ) + 1) * (2 * ((l t / L).den : ℤ)) ≤
          (3 * B + 1) * (2 * B) := by gcongr <;> linarith
      have b3 := arith_b3 hB8
      linarith
    have e3 : ((lq (List.ofFn fun t => l t / L) + lq ((List.ofFn fun t => l t / L).map rres) +
        lq ((List.ofFn fun t => l t / L).map dkey) + lq ((List.ofFn fun t => l t / L).map fun x => frac (dkey x)) +
        ((List.ofFn fun t => l t / L).map fun x => lv (dkey x)).sum : ℕ) : ℤ) ≤ ((k : ℤ) + 2) * (3 * B ^ 3) := by
      simp only [lq, List.map_ofFn, List.sum_ofFn]
      push_cast
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      calc ∑ t : Fin (k + 2), _ ≤ ∑ _t : Fin (k + 2), 3 * B ^ 3 :=
            sum_le_sum fun t _ => by simpa [Function.comp] using key t
        _ = ((k : ℤ) + 2) * (3 * B ^ 3) := by simp
    have e4 := arith_dt hB8 (by linarith) hkB (3 * B ^ 3) le_rfl
    have hbk : (dtBucketB (List.ofFn fun t => l t / L)).mx ≤ X := by
      refine le_trans (mx_dtBucketB _) ?_
      have : ((lq (List.ofFn fun t => l t / L) + lq ((List.ofFn fun t => l t / L).map rres) +
        lq ((List.ofFn fun t => l t / L).map dkey) + lq ((List.ofFn fun t => l t / L).map fun x => frac (dkey x)) +
        ((List.ofFn fun t => l t / L).map fun x => lv (dkey x)).sum + 1 : ℕ) : ℤ) ≤ X := by
        push_cast at e3 ⊢; linarith
      exact_mod_cast this
    exact max_le hbk (max_le le_rfl (Nat.zero_le _))
  · refine le_trans (mx_msortB' _) ?_
    have e2 := lq_ofFn_le (fun t => -|l t - L * dtShift k L l t|) (V := 2 * B ^ 3) fun t => by
      have hD : DenB (l t - L * dtShift k L l t) _ _ := (rb_denB (h2 t)).1
      have := hq_le_of_denB (DenB.negAbs' hD)
      simp only [negAbs] at this; linarith [(rb_denB (h2 t)).2.1, (rb_denB (h2 t)).2.2]
    have e4 := arith_dt hB8 (by linarith) hkB (2 * B ^ 3) (by nlinarith [pow_pos (by linarith : (0 : ℤ) < B) 3])
    push_cast at e2
    have : (lq (List.ofFn fun t => -|l t - L * dtShift k L l t|) : ℤ) ≤ X := by linarith
    exact_mod_cast this

/-- **The `D̃_{k+2}` total** records at most `totDtX k p`. -/
theorem mx_totDtB2 (k : ℕ) (p : Option (Fin (k + 2)) → ℤ) : (totDtB2 k p).mx ≤ totDtX k p := by
  have hp := abs_le_nrmO p
  obtain ⟨B, hBdef⟩ : ∃ B : ℤ, B = 8 * ((k : ℤ) + 3) ^ 2 * ((nrmO p : ℤ) + 1) := ⟨_, rfl⟩
  have hl := fun t => (totDt_bits k hp).2.1 t
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hP0 : (0 : ℤ) ≤ nrmO p := by positivity
  have hB8 : 8 ≤ B := by
    have : (1 : ℤ) ≤ ((k : ℤ) + 3) ^ 2 * ((nrmO p : ℤ) + 1) := one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
    rw [hBdef]; nlinarith
  have hkB : (k : ℤ) + 2 ≤ B := by rw [hBdef]; nlinarith
  have hX : ((totDtX k p : ℕ) : ℤ) = 2 * B ^ 12 := by rw [totDtX_cast, hBdef]
  have hsel := mx_dtSelB_le k (levDt k p) (lamOf (ωD k) (fun j => p (some j))) hB8 hkB
    (fun t => by rw [hBdef]; exact (hl t).2.1) (fun t => by rw [hBdef]; exact (hl t).2.2.2.2) hX
  exact max_le le_rfl (max_le le_rfl (max_le hsel (max_le le_rfl (Nat.zero_le _))))

/-- **The `A_m` total** records at most `totAX m p`. -/
theorem mx_totAB (m : ℕ) (p : Fin m → ℤ) : (totAB m p).mx ≤ totAX m p := by
  have hp := abs_le_nrmO p
  obtain ⟨B, hBdef⟩ : ∃ B : ℤ, B = 4 * ((m : ℤ) + 1) ^ 2 * ((nrmO p : ℤ) + 1) := ⟨_, rfl⟩
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have hP0 : (0 : ℤ) ≤ nrmO p := by positivity
  have hX : ((totAX m p : ℕ) : ℤ) = 2 * B ^ 4 := by rw [totAX_cast, hBdef]
  have hmB : (m : ℤ) + 1 ≤ B := by rw [hBdef]; nlinarith
  have hPB : 1 + (m : ℤ) * nrmO p ≤ B := by rw [hBdef]; nlinarith
  have hsel : (sortSelB (suffix (List.ofFn fun j => (p j : ℚ)))).mx ≤ totAX m p := by
    refine le_trans (mx_sortSelB _) ?_
    rw [suffix_lamA]
    have e1 := lq_ofFn_le (lamOf (ωA m) p) (V := 1 + m * nrmO p) fun t => by
      have := hq_le_of_denB (lamOf_denB (ωA_den m) one_pos hp t)
      simpa using this
    have : ((m + 1 : ℕ) : ℤ) * (1 + m * nrmO p) ≤ 2 * B ^ 4 :=
      arith_pow4 (by linarith) (by positivity) (by push_cast; linarith) (by positivity)
        (le_trans hPB (le_self_pow₀ (by linarith) (by norm_num)))
    zify; rw [hX]; linarith
  exact max_le le_rfl (max_le hsel (max_le le_rfl (Nat.zero_le _)))

/-- **The `D_{k+2}` total** records at most `totDX k p`. -/
theorem mx_totDB (k : ℕ) (p : Fin (k + 2) → ℤ) : (totDB k p).mx ≤ totDX k p := by
  have hp := abs_le_nrmO p
  obtain ⟨B, hBdef⟩ : ∃ B : ℤ, B = 8 * ((k : ℤ) + 3) ^ 2 * ((nrmO p : ℤ) + 1) := ⟨_, rfl⟩
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hP0 : (0 : ℤ) ≤ nrmO p := by positivity
  have hX : ((totDX k p : ℕ) : ℤ) = 2 * B ^ 4 := by rw [totDX_cast, hBdef]
  have hkB : (k : ℤ) + 2 ≤ B := by rw [hBdef]; nlinarith
  have hPB : 2 * (2 + ((k : ℤ) + 2) * (nrmO p * 2)) ≤ B := by rw [hBdef]; nlinarith
  have hl : ∀ t, (hq (lamOf (ωD k) p t) : ℤ) ≤ 2 + ((k : ℤ) + 2) * (nrmO p * 2) ∧
      (hq (negAbs (lamOf (ωD k) p t)) : ℤ) ≤ 2 + ((k : ℤ) + 2) * (nrmO p * 2) := fun t => by
    have h := lamOf_denB (ωD_den k) two_pos hp t
    have a1 := hq_le_of_denB h
    have a2 := hq_le_of_denB (DenB.negAbs' h)
    simp only [Fintype.card_fin] at a1 a2; push_cast at a1 a2
    exact ⟨a1, a2⟩
  have e1 := lq_ofFn_le (lamOf (ωD k) p) fun t => (hl t).1
  have e2 := lq_map_ofFn_le (lamOf (ωD k) p) negAbs fun t => (hl t).2
  have hfin : ((k + 2 : ℕ) : ℤ) * (2 * (2 + ((k : ℤ) + 2) * (nrmO p * 2))) ≤ 2 * B ^ 4 :=
    arith_pow4 (by linarith) (by positivity) (by push_cast; linarith) (by positivity)
      (le_trans hPB (le_self_pow₀ (by linarith) (by norm_num)))
  have hsel : (dSortB k p (lamD_list k p)).mx ≤ totDX k p := by
    rw [lamD_list_eq]
    unfold dSortB
    split_ifs
    · refine le_trans (mx_stepDB _) ?_
      zify; rw [hX]; nlinarith
    · simp only [BC.mx_bind, mx_btick, max_le_iff, le_refl, true_and]
      refine le_trans (mx_msortB' _) ?_
      zify; rw [hX]; nlinarith [(by positivity : (0 : ℤ) ≤ lq (List.ofFn (lamOf (ωD k) p)))]
  exact max_le le_rfl (max_le hsel (max_le le_rfl (Nat.zero_le _)))

end QuiverMutation.SimpleDesc.EvictSort5
