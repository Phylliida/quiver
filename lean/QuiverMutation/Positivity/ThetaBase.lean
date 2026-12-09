import QuiverMutation.Positivity.Theta

/-!
# The theta series of a basis vector

For `μ = e_l` (the frozen vertex attached to `l` only): `csd(extB B μ) = liftU(csd B) · Ψ_f` (`ψ`-check), hence
`thetaX = Ψ_f` and `thetaF = 1` (`thetaF_basis`).
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ}

/-- `e_l` as an integer vector. -/
def eZ (l : Fin n) : Fin n → ℤ := fun i => if i = l then 1 else 0

lemma parT_one {m : ℕ} (w : Fin m →₀ ℕ) (mm : Wt m) : parT w (1 : OpFam m) mm = 0 := by
  have h : logS (1 : PS m) = 0 := by
    have := logS_expS (X := (0 : PS m)) (DegGe.zero)
    rwa [expS_zero'] at this
  simp only [parT, Pi.one_apply, Module.End.one_apply, h]
  ext c; simp [coeff_projR]

lemma psiR_eq_one_of {m : ℕ} {B' : Mat m} (hB' : IsSkew B') {w : Fin m →₀ ℕ} (hw : w ≠ 0) {x : (OpFam m)ˣ}
    (hx : x ∈ G B' (Sall m) AddClosed.sall)
    (hpar : ∀ mm, parT w (zeroPart B' (Sall m) AddClosed.sall (zfun B' w) x).val mm = 0) :
    psiR B' (Sall m) AddClosed.sall w x = 1 := by
  symm
  refine psiR_eq_of AddClosed.sall zero_not_mem_sall hB' hw hx (G B' _ _).one_mem fun mm => ?_
  rw [hpar]; exact parT_one w mm

lemma om_eb_right {m : ℕ} (B' : Mat m) (a : Fin m →₀ ℕ) (k : Fin m) :
    om B' a (eb k) = ∑ i, (a i : ℤ) * B' i k := by
  classical
  simp only [om, eb, Finsupp.single_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma om_eb_left {m : ℕ} (B' : Mat m) (k : Fin m) (b : Fin m →₀ ℕ) :
    om B' (eb k) b = ∑ j, B' k j * (b j : ℤ) := by
  classical
  simp only [om, eb, Finsupp.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma zval_zfun_last (B : Mat n) (l : Fin n) (x : Fin (n + 1) →₀ ℕ) :
    zval (zfun (extB B (eZ l)) (eb (Fin.last n))) x = x l.castSucc := by
  rw [zval_zfun, om_eb_right, Fin.sum_univ_castSucc]
  simp [eZ]

lemma om_last_left (B : Mat n) (l : Fin n) (w : Fin (n + 1) →₀ ℕ) :
    om (extB B (eZ l)) (eb (Fin.last n)) w = -(w l.castSucc : ℤ) := by
  rw [om_eb_left, Fin.sum_univ_castSucc]
  simp [eZ]

lemma face_not_par {w a : Fin (n + 1) →₀ ℕ} (hw : w (Fin.last n) ≠ 0) (ha0 : a ≠ 0)
    (ha : a (Fin.last n) = 0) : ¬ Par w a := by
  intro h
  apply ha0
  ext j
  have h1 := h j (Fin.last n)
  rw [ha] at h1
  simp at h1
  rcases h1 with h2 | h2
  · simpa using h2
  · exact absurd h2 hw

lemma prim_eb {m : ℕ} (k : Fin m) : IsPrim (eb k) := by
  refine ⟨eb_ne_zero k, fun u hu hpar => ⟨u k, ?_⟩⟩
  rw [par_eb_iff] at hpar
  rw [hpar]; ext i; simp [eb, Finsupp.single_apply]

variable {B : Mat n} (hB : IsSkew B) (l : Fin n)

/-- **`ψ`-check for a basis vector**: `csd(extB B e_l) = liftU(csd B) · Ψ_f`. -/
theorem csd_ext_basis : csd (isSkew_extB hB (eZ l)) =
    liftU hB (eZ l) (csd_mem hB) * liU (isSkew_extB hB (eZ l)) (eb (Fin.last n)) 1 := by
  classical
  have hB' := isSkew_extB hB (eZ l)
  obtain ⟨L, hLdef⟩ : ∃ L, L = liftU hB (eZ l) (csd_mem hB) := ⟨_, rfl⟩
  rw [← hLdef]
  set Ψf := liU hB' (eb (Fin.last n)) 1
  set T := pushE liftV '' Sall n
  have hT : AddClosed T := addClosed_image AddClosed.sall
  have hT0 : (0 : Fin (n + 1) →₀ ℕ) ∉ T := zero_not_mem_image liftV_ne zero_not_mem_sall
  have hTS : T ⊆ Sall (n + 1) := fun x hx => (im_sub_face hx).1
  have hTf : ∀ x ∈ T, x (Fin.last n) = 0 := fun x hx => by
    have := (im_sub_face hx).2; rw [zval_zf] at this; exact_mod_cast this
  have hLT : L ∈ G (extB B (eZ l)) T hT := by rw [hLdef]; exact liftU_mem_im hB (eZ l) (csd_mem hB)
  have hL : L ∈ G (extB B (eZ l)) (Sall (n + 1)) AddClosed.sall := G_mono _ _ hTS hLT
  have hΨ := liU_mem hB' (eb (Fin.last n)) 1
  have hx := (G _ _ _).mul_mem hL hΨ
  have hfne : (eb (Fin.last n) : Fin (n + 1) →₀ ℕ) ≠ 0 := eb_ne_zero _
  have ne : ∀ (v : Fin (n + 1) →₀ ℕ), v ≠ 0 → ∀ t : ℕ, 1 ≤ t → t • v ∈ Sall (n + 1) := fun v hv t ht h => by
    rw [smul_eq_zero] at h; exact h.elim (fun h' => by omega) hv
  refine thetaD_injective AddClosed.sall zero_not_mem_sall hB' (csd_mem hB') hx ?_
  ext a
  by_cases ha0 : a = 0
  · subst ha0; rw [coeff_ThetaD, coeff_ThetaD, if_pos rfl, if_pos rfl]
  by_cases haF : a (Fin.last n) = 0
  · -- face directions
    have hzf : zval (zf (n := n)) a = 0 := by rw [zval_zf, haF]; rfl
    have hI : ∀ x ∈ Sall (n + 1), 0 ≤ zval (zf (n := n)) x := fun x _ => zf_nonneg x
    have hLz : L ∈ G (extB B (eZ l)) (Szero zf (Sall (n + 1))) (AddClosed.sall.zero _) := by
      rw [hLdef, ← face_ext hB (eZ l)]; exact zeroPart_mem AddClosed.sall zero_not_mem_sall hB' zf (csd_mem hB')
    have hΨp : Ψf ∈ G (extB B (eZ l)) (Spos zf (Sall (n + 1))) (AddClosed.sall.pos _) :=
      liU_mem_of hB' _ _ _ fun t ht => ⟨ne _ hfne t ht, by
        rw [zval_zf]; simp [eb]; exact_mod_cast ht⟩
    have hzx : zeroPart (extB B (eZ l)) (Sall (n + 1)) AddClosed.sall zf (L * Ψf) = L := by
      refine zeroPart_eq AddClosed.sall zero_not_mem_sall zf ⟨hLz, L * Ψf * L⁻¹, ?_, 1, (G _ _ _).one_mem,
        by group⟩
      have := conj_mem_pos AddClosed.sall zf hΨp ((G _ _ _).inv_mem hLz)
      rwa [inv_inv] at this
    rw [thetaD_face AddClosed.sall zero_not_mem_sall hB' zf hI hx hzf, hzx,
      thetaD_face AddClosed.sall zero_not_mem_sall hB' zf hI (csd_mem hB') hzf, face_ext hB (eZ l), ← hLdef]
  · -- directions with `f`-component
    obtain ⟨w, hw, s, hs⟩ := exists_prim ha0
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact ha0 hs
    have hpar : Par w a := hs ▸ par_smul w s
    have hwF : w (Fin.last n) ≠ 0 := by
      intro h; apply haF; rw [hs]; simp [h]
    have hT' : ∀ (v : Fin (n + 1) →₀ ℕ), IsPrim v →
        coeff a (ThetaD (extB B (eZ l)) (Sall (n + 1)) AddClosed.sall (L * Ψf)) =
          coeff a (logG (extB B (eZ l)) (psiR (extB B (eZ l)) (Sall (n + 1)) AddClosed.sall w (L * Ψf)).val) :=
      fun _ _ => by
        rw [← thetaR, thetaR_eq_projR hB' AddClosed.sall zero_not_mem_sall hw hx, coeff_projR,
          if_pos ⟨ha0, hpar⟩]
    rw [hT' w hw, csd_thetaD, csdTheta, map_sum]
    -- decomposition of `L` at `q = zfun B̂ w` inside the face
    set q := zfun (extB B (eZ l)) w
    obtain ⟨Lp, hLp, L0, hL0, Lm, hLm, eL⟩ := decomp_exists hT hT0 q hB' hLT
    have sP : Spos q T ⊆ Spos q (Sall (n + 1)) := fun x hx => ⟨hTS hx.1, hx.2⟩
    have sZ : Szero q T ⊆ Szero q (Sall (n + 1)) := fun x hx => ⟨hTS hx.1, hx.2⟩
    have sN : Sneg q T ⊆ Sneg q (Sall (n + 1)) := fun x hx => ⟨hTS hx.1, hx.2⟩
    have hL0' : L0 ∈ G (extB B (eZ l)) (Szero q (Sall (n + 1))) (AddClosed.sall.zero q) := G_mono _ _ sZ hL0
    have hLp' : Lp ∈ G (extB B (eZ l)) (Spos q (Sall (n + 1))) (AddClosed.sall.pos q) := G_mono _ _ sP hLp
    have hLm' : Lm ∈ G (extB B (eZ l)) (Sneg q (Sall (n + 1))) (AddClosed.sall.neg q) := G_mono _ _ sN hLm
    have hL0par : ∀ mm, parT w L0.val mm = 0 := fun mm =>
      parT_eq_zero (hT.zero q) (fun x hx => face_not_par hwF (fun h => hT0 (h ▸ hx.1)) (hTf x hx.1))
        (show IsGElt _ _ _ from hL0) mm
    by_cases hwf : w = eb (Fin.last n)
    · -- `w = e_f`
      subst hwf
      have hq0 : ∀ x : Fin (n + 1) →₀ ℕ, 0 ≤ zval q x := fun x => by
        rw [zval_zfun_last]; positivity
      have hLm1 : Lm = 1 := units_eq_one_of_empty (G_mono _ _ (fun x hx => absurd hx.2 (not_lt.2 (hq0 x))) hLm)
      have hΨz : Ψf ∈ G (extB B (eZ l)) (Szero q (Sall (n + 1))) (AddClosed.sall.zero _) :=
        liU_mem_of hB' _ _ _ fun t ht => ⟨ne _ hfne t ht, by
          rw [zval_zfun_last]; simp [eb, Fin.castSucc_ne_last]⟩
      have hzq : zeroPart (extB B (eZ l)) (Sall (n + 1)) AddClosed.sall q (L * Ψf) = L0 * Ψf := by
        refine zeroPart_eq AddClosed.sall zero_not_mem_sall q ⟨(G _ _ (AddClosed.sall.zero q)).mul_mem hL0' hΨz,
          Lp, hLp', 1, (G _ _ _).one_mem, ?_⟩
        rw [eL, hLm1]; group
      have hpsi : psiR (extB B (eZ l)) (Sall (n + 1)) AddClosed.sall (eb (Fin.last n)) (L * Ψf) = Ψf := by
        symm
        refine psiR_eq_of AddClosed.sall zero_not_mem_sall hB' hfne hx
          (liU_mem_of hB' _ _ _ fun t ht => ⟨ne _ hfne t ht, ne _ hfne t ht, par_smul _ t⟩) fun mm => ?_
        rw [hzq, Units.val_mul, parT_mul hB' AddClosed.sall hfne (show IsGElt _ _ _ from hL0')
          (show IsGElt _ _ _ from hΨz), hL0par, zero_add]
      rw [hpsi, logG_liU, one_smul, Fin.sum_univ_castSucc]
      have h0 : ∑ i : Fin n, coeff a (dilogH i.castSucc) = 0 := Finset.sum_eq_zero fun i _ => by
        rw [← liH_eb]
        refine coeff_liH_of_not fun t ht h => haF ?_
        rw [h]; simp [eb, Fin.castSucc_ne_last]
      rw [h0, zero_add, liH_eb]
    · -- mixed directions: the `ψ` is trivial
      have hpsi : psiR (extB B (eZ l)) (Sall (n + 1)) AddClosed.sall w (L * Ψf) = 1 := by
        refine psiR_eq_one_of hB' hw.1 hx fun mm => ?_
        have hfw : ¬ Par w (eb (Fin.last n)) := fun h => hwf (hw.eq_eb h)
        have hΨpar : ∀ mm, parT w Ψf.val mm = 0 := fun mm =>
          parT_eq_zero ((AddClosed.sall).ray _) (fun x hx h => hfw (by
            obtain ⟨t, ht⟩ := (prim_eb (Fin.last n)).2 x hx.2.1 hx.2.2
            exact par_of_smul (by rintro rfl; simp at ht; exact hx.2.1 ht) (ht ▸ h)))
            (show IsGElt _ _ _ from liU_mem_of hB' (eb (Fin.last n)) 1 ((AddClosed.sall).ray _)
              fun t ht => ⟨ne _ hfne t ht, ne _ hfne t ht, par_smul _ t⟩) mm
        have hqf : zval q (eb (Fin.last n)) = -(w l.castSucc : ℤ) := by
          rw [zval_zfun, om_last_left]
        rcases Nat.eq_zero_or_pos (w l.castSucc) with hwl | hwl
        · have hΨz : Ψf ∈ G (extB B (eZ l)) (Szero q (Sall (n + 1))) (AddClosed.sall.zero _) :=
            liU_mem_of hB' _ _ _ fun t ht => ⟨ne _ hfne t ht, by rw [zval_nsmul, hqf, hwl]; simp⟩
          have hzq : zeroPart (extB B (eZ l)) (Sall (n + 1)) AddClosed.sall q (L * Ψf) = L0 * Ψf := by
            refine zeroPart_eq AddClosed.sall zero_not_mem_sall q ⟨(G _ _ (AddClosed.sall.zero q)).mul_mem hL0' hΨz,
              Lp, hLp', Ψf⁻¹ * Lm * Ψf, conj_mem_neg AddClosed.sall q hLm' hΨz, ?_⟩
            rw [eL]; group
          rw [hzq, Units.val_mul, parT_mul hB' AddClosed.sall hw.1 (show IsGElt _ _ _ from hL0')
            (show IsGElt _ _ _ from hΨz), hL0par, hΨpar, add_zero]
        · have hΨn : Ψf ∈ G (extB B (eZ l)) (Sneg q (Sall (n + 1))) (AddClosed.sall.neg _) :=
            liU_mem_of hB' _ _ _ fun t ht => ⟨ne _ hfne t ht, by
              rw [zval_nsmul, hqf, nsmul_eq_mul]
              have : (0 : ℤ) < w l.castSucc := by exact_mod_cast hwl
              nlinarith⟩
          have hzq : zeroPart (extB B (eZ l)) (Sall (n + 1)) AddClosed.sall q (L * Ψf) = L0 := by
            refine zeroPart_eq AddClosed.sall zero_not_mem_sall q ⟨hL0', Lp, hLp',
              Lm * Ψf, (G _ _ _).mul_mem hLm' hΨn, ?_⟩
            rw [eL]; group
          rw [hzq, hL0par]
      rw [hpsi, logG_one' hB', map_zero]
      apply Finset.sum_eq_zero
      intro i _
      rw [← liH_eb i]
      refine coeff_liH_of_not fun t ht h => hwf ?_
      -- `a = t • e_i` with `a` having an `f`-component forces `i = f`, then `w = e_f`
      apply hw.eq_eb
      have hpa : Par (eb i) a := by rw [h]; exact par_smul _ t
      exact par_trans ha0 hpar (by
        have hi : i = Fin.last n := by
          by_contra hi; apply haF; rw [h]; simp [eb, Finsupp.single_apply, Ne.symm hi]
        subst hi; exact par_symm' hpa)

lemma thetaX_basis : thetaX hB (eZ l) = liU (isSkew_extB hB (eZ l)) (eb (Fin.last n)) 1 := by
  rw [thetaX, csd_ext_basis hB l]; group

lemma fsh_zero : fsh (0 : Fin n →₀ ℕ) = eb (Fin.last n) := by simp [fsh]

/-- **Base case**: the theta series of `e_l` is `1`. -/
theorem thetaF_basis : thetaF hB (eZ l) = 1 := by
  classical
  have hB' := isSkew_extB hB (eZ l)
  have hfne : (eb (Fin.last n) : Fin (n + 1) →₀ ℕ) ≠ 0 := eb_ne_zero _
  have hmem : liU hB' (eb (Fin.last n)) 1 ∈ G (extB B (eZ l)) (raySet (Sall (n + 1)) (eb (Fin.last n)))
      ((AddClosed.sall).ray _) :=
    liU_mem_of hB' _ _ _ fun t ht => ⟨fun h => by rw [smul_eq_zero] at h; exact h.elim (by omega) hfne,
      fun h => by rw [smul_eq_zero] at h; exact h.elim (by omega) hfne, par_smul _ t⟩
  have hf1 : ∀ x ∈ raySet (Sall (n + 1)) (eb (Fin.last n)), 1 ≤ fdeg x := by
    intro x hx
    obtain ⟨t, ht⟩ := (prim_eb (Fin.last n)).2 x hx.2.1 hx.2.2
    have : t ≠ 0 := by rintro rfl; simp at ht; exact hx.2.1 ht
    show 1 ≤ x (Fin.last n)
    rw [ht]; simp [eb]; omega
  ext a
  rw [coeff_thetaF, thetaX_basis, kap_eq_hpart_logG hB' _ le_rfl hf1 hmem, logG_liU, one_smul,
    coeff_hpart, if_pos (show fdeg (fsh a) = 1 from fsh_last a), coeff_one]
  by_cases ha : a = 0
  · subst ha
    rw [fsh_zero, if_pos rfl]
    have := coeff_liH_smul hfne (t := 1) one_ne_zero
    rw [one_smul] at this; rw [this]; simp [liC]
  · rw [if_neg ha]
    refine coeff_liH_of_not fun t ht h => ha ?_
    obtain ⟨i, hi⟩ := exists_ne_of_ne_zero ha
    exfalso; apply hi
    have := congrArg (fun x => x i.castSucc) h
    simpa [fsh_cast, eb, Finsupp.single_apply, Fin.castSucc_ne_last] using this

end QuiverMutation.Positivity
