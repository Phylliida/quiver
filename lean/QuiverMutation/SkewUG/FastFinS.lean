import QuiverMutation.SkewUG.FastCompS

/-!
# Completeness of the affine fast path: assembly (SKEWAFF2)

**`fastS_complete`**: on affine data `AffDataS R e δ0` (`δ0` primitive) at negative level, `fastS R P` returns the
fired totals of a sort of `P`.
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite Affine

variable {m : ℕ} {R : Matrix (Fin m) (Fin m) ℤ} {e δ0 c0 : Fin m → ℤ}

/-! ### The lexicographic functional `P/L - ε ht` -/

lemma ht_pos_of_Spos (h : SGCM R e) {z : Fin m → ℤ} (hz : z ∈ Spos R) : 0 < ht z := by
  obtain ⟨hr, h0⟩ := hz
  have hne := hr.ne_zero h
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  have hi' : 0 < z i := lt_of_le_of_ne (h0 i) (Ne.symm hi)
  unfold ht
  exact lt_of_lt_of_le hi' (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i))

lemma evG_lx (L : ℚ) (p β z : Fin m → ℤ) :
    evG (lx L p β) z = LQ.mk (((evG p z : ℤ) : ℚ) / L) ((evG β z : ℤ) : ℚ) := by
  rw [lx, evG_lexF, evG_int, evG_int]
  simp only [evQ]
  push_cast
  rw [Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

lemma evG_neg_one (z : Fin m → ℤ) : evG (fun _ => (-1 : ℤ)) z = -ht z := by
  rw [evG_int]; simp [ht]

lemma lx_pos_iff {L : ℚ} (hL : 0 < L) (h : SGCM R e) (p : Fin m → ℤ) {z : Fin m → ℤ} (hz : z ∈ Spos R) :
    0 < evG (lx L p (fun _ => -1)) z ↔ 0 < evG p z := by
  rw [evG_lx, lex_pos_iff, evG_neg_one]
  have hh : (0 : ℚ) < ht z := by exact_mod_cast ht_pos_of_Spos h hz
  constructor
  · rintro (h1 | ⟨-, h2⟩)
    · have := mul_pos h1 hL
      rw [div_mul_cancel₀ _ hL.ne'] at this
      exact_mod_cast this
    · push_cast at h2; linarith
  · intro h1; left; exact div_pos (by exact_mod_cast h1) hL

/-- Sorts of `P/L - ε ht` are sorts of `P`. -/
lemma sorted_of_lx (h : SGCM R e) {L : ℚ} (hL : 0 < L) {P : Fin m → ℤ} {w : List (Fin m)}
    (hw : Sorted R.transpose (lx L P (fun _ => -1)) w) : Sorted R.transpose P w := by
  refine ⟨posPlay_monoS h w (fun z hz hpos => (lx_pos_iff hL h P hz).1 hpos) hw.1, fun j => ?_⟩
  have h2 := hw.2 j
  rw [playG_lx, lx_apply] at h2
  by_contra hc; push Not at hc
  have : (0 : LQ) < LQ.mk (((playG R.transpose P w j : ℤ) : ℚ) / L)
      ((playG R.transpose (fun _ => -1) w j : ℤ) : ℚ) :=
    (lex_pos_iff _ _).2 (Or.inl (div_pos (by exact_mod_cast hc) hL))
  exact absurd h2 (not_le.2 this)

/-! ### Completeness of the fast path -/

/-- The tail set is small. -/
lemma tail_ncard (hA : AffDataS R e δ0) (hc : ∑ a, c0 a * δ0 a = 1) {L : ℚ} (hL : 0 < L) (N : ℕ)
    {p β : Fin m → ℤ} (hht : ∀ z ∈ Spos R, 0 ≤ ∑ j, z j * p j → ht z ≤ N) :
    (NsetS R (lx L p β)).Finite ∧ (NsetS R (lx L p β)).ncard ≤ (N + 1) * (m + 1) ^ 10 := by
  have hmem : ∀ z ∈ NsetS R (lx L p β), z ∈ Spos R ∧ ht z ≤ N := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have h1 := hz.2
    rw [evG_lx, lex_pos_iff] at h1
    have h2 : (0 : ℚ) ≤ ((evG p z : ℤ) : ℚ) / L := by
      rcases h1 with h1 | ⟨h1, -⟩
      · exact h1.le
      · exact h1.ge
    have h3 : (0 : ℚ) ≤ ((evG p z : ℤ) : ℚ) := by
      have := mul_nonneg h2 hL.le
      rwa [div_mul_cancel₀ _ hL.ne'] at this
    have h4 : 0 ≤ evG p z := by exact_mod_cast h3
    rw [evG_int] at h4
    exact hht z hz.1 h4
  have hbox : ∀ z ∈ NsetS R (lx L p β), (∀ i, 0 ≤ z i) ∧ ∀ i, z i ≤ (N : ℤ) * δ0 i := by
    intro z hz
    obtain ⟨hs, hle⟩ := hmem z hz
    refine ⟨hs.2, fun i => ?_⟩
    have h1 : z i ≤ ht z := Finset.single_le_sum (fun j _ => hs.2 j) (Finset.mem_univ i)
    have h2 : (1 : ℤ) ≤ δ0 i := hA.pos i
    have h3 : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
    nlinarith
  have hfin : (NsetS R (lx L p β)).Finite := by
    have hpi : (Set.pi Set.univ fun i : Fin m => Set.Icc (0 : ℤ) ((N : ℤ) * δ0 i)).Finite :=
      Set.Finite.pi fun i => Set.finite_Icc _ _
    refine hpi.subset fun z hz => ?_
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    exact fun i => ⟨(hbox z hz).1 i, (hbox z hz).2 i⟩
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have := card_box hA hc N hfin.toFinset (fun z hz => by
    rw [Set.Finite.mem_toFinset] at hz
    exact ⟨(hmem z hz).1.1, (hbox z hz).1, (hbox z hz).2⟩)
  simpa only [Fintype.card_fin] using this

lemma Ftail_eq (m : ℕ) : Ftail m = (2 * m * Kper m * Dcap m + 1) * (m + 1) ^ 10 + 1 := rfl

/-- The core of the fast path: prefix + tail, for any shear data. -/
theorem fastS_core (hA : AffDataS R e δ0) (hc : ∑ a, c0 a * δ0 a = 1) (hm : 0 < m) {P : Fin m → ℤ}
    (hl : ∑ a, δ0 a * P a < 0) (W : Fin (m - 1) → List (Fin m)) (kk : Fin (m - 1) → ℤ)
    (hWs : ∀ a z, rrW R (W a) z = z - (kk a * pairC R z (emb a)) • δ0) (hk1 : ∀ a, 1 ≤ kk a)
    (hkK : ∀ a, kk a ≤ Kper m) (cvS : Fin (m - 1) → ℚ)
    (hcv : ∀ j, ∑ a, cvS a * R (emb a) j = (((∑ a, δ0 a) * P j - ∑ a, δ0 a * P a : ℤ) : ℚ))
    (s : Fin (m - 1) → ℤ)
    (hs : ∀ a, s a = -round (cvS a / (((∑ a, δ0 a) * kk a * (-∑ a, δ0 a * P a) : ℤ) : ℚ))) :
    ∃ w, Sorted R.transpose P w ∧ ((prefixTot R W s P (fun _ => -1)).bind fun r =>
      (tailT R (Ftail m) r.2.1 r.2.2).map fun T => r.1 + T) = some (regG R.transpose P w) := by
  have h := hA.sgcm
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = ∑ a, δ0 a * P a := ⟨_, rfl⟩
  obtain ⟨Sd, hSd⟩ : ∃ Sd, Sd = ∑ a, δ0 a := ⟨_, rfl⟩
  rw [← hℓ] at hl hcv hs
  rw [← hSd] at hcv hs
  have hSd0 : 0 < Sd := by
    rw [hSd]; exact Finset.sum_pos (fun a _ => hA.pos a) ⟨lastF hm, Finset.mem_univ _⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℚ, L = -((ℓ : ℤ) : ℚ) := ⟨_, rfl⟩
  have hL : 0 < L := by
    rw [hLdef]; have : (ℓ : ℚ) < 0 := by exact_mod_cast hl
    linarith
  obtain ⟨E, hE⟩ : ∃ E, E = prefixW W s := ⟨_, rfl⟩
  rw [prefixTot_eq hA W kk hWs s P (fun _ => -1), ← hE]
  simp only [Option.bind_some]
  have hp'eq : playG R.transpose P E = fun j => P j - (∑ a, s a * kk a * R (emb a) j) * ℓ := by
    rw [hE, play_prefixW hA W kk hWs s P, evG_int, hℓ]
  -- the tail
  have hDc : Sd ≤ (Dcap m : ℤ) := by
    have := sum_delta_le hA hc hm; rw [hSd]; unfold Dcap; push_cast; exact this
  obtain ⟨hfin, hcard⟩ := tail_ncard (β := playG R.transpose (fun _ => -1) E) hA hc hL
    (2 * m * Kper m * Dcap m) (p := playG R.transpose P E) fun z hz hzp => by
      have := tail_ht_le hA hm hℓ hSd hl hDc cvS hcv kk hk1 hkK s hs _ hp'eq hz hzp
      exact_mod_cast this
  have hcard' : (NsetS R (lx L (playG R.transpose P E) (playG R.transpose (fun _ => -1) E))).ncard ≤
      Ftail m := by rw [Ftail_eq]; omega
  obtain ⟨w, hw, hsort⟩ := tailT_complete h hL (Ftail m) _ _ hfin hcard'
  rw [hw]
  simp only [Option.map_some]
  -- the sort of `P`
  have hQfam : Qfam P (fun _ => 1) δ0 (1 / L) = lx L P (fun _ => -1) :=
    Qfam_eq_lx (by rw [← hSd]; exact hSd0) (by rw [hLdef, hℓ]) hL
  have hreg : Regular R.transpose (lx L P (fun _ => -1)) := by
    rw [← hQfam]; exact Qfam_regularS h (fun _ => one_pos) _
  have hlev : evG (lx L P (fun _ => -1)) δ0 < 0 := by
    rw [evG_lx, LQ.zero_def, LQ.mk_lt_mk, evG_int]
    left
    have : ((∑ j, δ0 j * P j : ℤ) : ℚ) = -L := by rw [hLdef, hℓ]; ring
    rw [this, neg_div, div_self hL.ne']
    norm_num
  have hplay : playG R.transpose (lx L P (fun _ => -1)) E =
      lx L (playG R.transpose P E) (playG R.transpose (fun _ => -1) E) := playG_lx _ _ _ _ _
  have hact : IsAct R.transpose (playG R.transpose (lx L P (fun _ => -1)) E) (mats R.transpose w) :=
    ⟨w, by rw [hplay]; exact hsort, rfl⟩
  obtain ⟨w1, hw1, hw1m⟩ := isAct_wordS hA hlev hreg E hact
  refine ⟨w1, sorted_of_lx h hL hw1, ?_⟩
  rw [← regG_append, ← actR_mats, mats_append, ← hw1m, actR_mats]

/-- `fastS` unfolded on affine data. -/
lemma fastS_unfold {P : Fin m → ℤ} (hδ : nullV R = δ0) (hok : nullOK R δ0 = true)
    (hl : ∑ a, δ0 a * P a < 0) (hsh : ∀ a : Fin (m - 1), (shearOf R δ0 (emb a)).isSome) :
    fastS R P = (prefixTot R (fun a => ((shearOf R δ0 (emb a)).get (hsh a)).2)
      (fun a => -round (gsolve (m - 1) (subAT R)
        (fun i => (((∑ a, δ0 a) * P (emb i) - ∑ a, δ0 a * P a : ℤ) : ℚ)) a /
        (((∑ a, δ0 a) * (((shearOf R δ0 (emb a)).get (hsh a)).1 : ℤ) * (-∑ a, δ0 a * P a) : ℤ) : ℚ)))
      P (fun _ => -1)).bind fun r => (tailT R (Ftail m) r.2.1 r.2.2).map fun T => r.1 + T := by
  unfold fastS
  subst hδ
  simp only [hok, Bool.true_eq_false, if_false]
  rw [if_neg (not_le.2 hl), dif_pos hsh]

/-- **Completeness of the affine fast path.** On affine data with primitive null vector `δ0` at negative level,
the fast path returns the fired totals of a sort of `P`. -/
theorem fastS_complete (hA : AffDataS R e δ0) (hc : ∑ a, c0 a * δ0 a = 1) (hm : 0 < m) {P : Fin m → ℤ}
    (hl : ∑ a, δ0 a * P a < 0) :
    ∃ w, Sorted R.transpose P w ∧ fastS R P = some (regG R.transpose P w) := by
  have hδ := nullV_eq hA hc hm
  have hok := nullOK_eq hA hc hm
  rw [hδ] at hok
  have hsh : ∀ a : Fin (m - 1), (shearOf R δ0 (emb a)).isSome := fun a => shearOf_isSome hA hc (emb a)
  rw [fastS_unfold hδ hok hl hsh]
  have hspec : ∀ a, 1 ≤ ((shearOf R δ0 (emb a)).get (hsh a)).1 ∧
      ((shearOf R δ0 (emb a)).get (hsh a)).1 ≤ Kper m ∧
      ∀ z, rrW R ((shearOf R δ0 (emb a)).get (hsh a)).2 z =
        z - ((((shearOf R δ0 (emb a)).get (hsh a)).1 : ℤ) * pairC R z (emb a)) • δ0 := fun a =>
    shearOf_spec hA (show shearOf R δ0 (emb a) = some (((shearOf R δ0 (emb a)).get (hsh a)).1,
      ((shearOf R δ0 (emb a)).get (hsh a)).2) by rw [Prod.mk.eta]; exact (Option.some_get _).symm)
  exact fastS_core hA hc hm hl _ (fun a => (((shearOf R δ0 (emb a)).get (hsh a)).1 : ℤ))
    (fun a => (hspec a).2.2) (fun a => by have := (hspec a).1; dsimp only; exact_mod_cast this)
    (fun a => by have := (hspec a).2.1; dsimp only; exact_mod_cast this) _
    (cv_identity hA hm _ (gsolve_spec (m - 1) (subAT R) _ (inj_subAT hA hm))) _ (fun a => rfl)

end SkewUG

end QuiverMutation
