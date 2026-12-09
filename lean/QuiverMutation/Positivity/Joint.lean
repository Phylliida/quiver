import QuiverMutation.Positivity.JointAux

/-!
# The joint step of the walk (CSDPOS A4–A9)

* `QPos d`: walls of every generalized CSD (positive data on the coordinate rays, any rank) are positive modulo
  degree `> d`.
* `R2Pos d`: the same for walls whose direction lies in a coordinate 2-face.
* `ray_pos`: positivity of the rays of the zero part of a generalized CSD at an integer functional (Lemma B).
* `joint_step`: the outgoing wall of a joint is positive, given `QPos (d-1)`, the incoming wall, and `R2Pos d` when
  the joint contains two basis vectors. This is the hypothesis `hjoint` of `walk_posMod`.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

/-- `Q(d)`: walls of generalized CSDs are positive modulo degree `> d`. -/
def QPos (d : ℕ) : Prop :=
  ∀ (r : ℕ) (B : Mat r) (hB : IsSkew B) (c : Fin r → ℕ → ℕ) (N : ℕ) (w : Fin r →₀ ℕ), IsPrim w →
    ∀ y : Fin r → ℝ, GenZ y w → zval y w = 0 →
      PosMod hB d w (zeroPart B (Sall r) AddClosed.sall y (gcsd hB c N))

/-- `R2'(d)`: walls of generalized CSDs in a coordinate 2-face are positive modulo degree `> d`. -/
def R2Pos (d : ℕ) : Prop :=
  ∀ (r : ℕ) (B : Mat r) (hB : IsSkew B) (c : Fin r → ℕ → ℕ) (N : ℕ) (a b : Fin r) (w : Fin r →₀ ℕ), a ≠ b →
    IsPrim w → (∀ i, i ≠ a → i ≠ b → w i = 0) → ∀ y : Fin r → ℝ, GenZ y w → zval y w = 0 →
      PosMod hB d w (zeroPart B (Sall r) AddClosed.sall y (gcsd hB c N))

lemma eq_eb_of_tdeg_one {n : ℕ} {u : Fin n →₀ ℕ} (h : tdeg u = 1) : ∃ i, u = eb i := by
  classical
  have hu : u ≠ 0 := by rintro rfl; simp at h
  obtain ⟨i, hi⟩ := exists_ne_of_ne_zero hu
  refine ⟨i, Finsupp.ext fun l => ?_⟩
  rw [tdeg_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  have hi1 : u i = 1 := by have := Nat.pos_of_ne_zero hi; omega
  have hrest : ∑ b ∈ univ.erase i, u b = 0 := by omega
  by_cases hl : l = i
  · subst hl; simp [eb, hi1]
  · have := (Finset.sum_eq_zero_iff.1 hrest) l (Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩)
    simp [eb, Finsupp.single_apply, Ne.symm hl, this]

/-- **Lemma B**: rays of the zero part of a generalized CSD at an integer functional `pullZ v' q`. -/
theorem ray_pos {r n : ℕ} {B : Mat n} (hB : IsSkew B) {v' : Fin r → (Fin n →₀ ℕ)} (hv' : ∀ a, v' a ≠ 0)
    (c'' : Fin r → ℕ → ℕ) (NN : ℕ) (q : Fin n → ℤ) {d : ℕ} (hd : 1 ≤ d)
    (hab : ∀ x ∈ Szero (pullZ v' q) (Sall r), ∀ y ∈ Szero (pullZ v' q) (Sall r), om (pullB B v') x y = 0)
    (hQ : QPos (d - 1))
    (hR : ∀ a b : Fin r, a ≠ b → tdeg (v' a) = 1 → tdeg (v' b) = 1 → R2Pos d)
    (hthree : ∀ a b e : Fin r, a ≠ b → a ≠ e → b ≠ e → tdeg (v' a) = 1 → tdeg (v' b) = 1 →
      tdeg (v' e) = 1 → False)
    {r'' : Fin r →₀ ℕ} (hr''T : r'' ∈ Szero (pullZ v' q) (Sall r)) (hr'' : IsPrim r'') :
    ∃ (c : ℕ → ℕ) (N : ℕ), ∀ s : ℕ, 1 ≤ s → tdeg (pushE v' (s • r'')) ≤ d →
      coeff (s • r'') (logG (pullB B v') (zeroPart (pullB B v') (Sall r) AddClosed.sall (pullZ v' q)
        (gcsd (isSkew_pullB (v := v') hB) c'' NN)).val) = coeff (s • r'') (posRay r'' c N) := by
  classical
  have hB'' := isSkew_pullB (v := v') hB
  set g'' := gcsd hB'' c'' NN
  have hg'' := gcsd_mem hB'' c'' NN
  set T := Szero (pullZ v' q) (Sall r)
  have hT : AddClosed T := AddClosed.sall.zero _
  have hT0 : (0 : Fin r →₀ ℕ) ∉ T := fun h => h.1 rfl
  set H := zeroPart (pullB B v') (Sall r) AddClosed.sall (pullZ v' q) g''
  have hH : H ∈ G (pullB B v') T hT := zeroPart_mem AddClosed.sall zero_not_mem_sall hB'' _ hg''
  set y₂ := genFun r''
  have hy₂ : GenZ y₂ r'' := genZ_genFun hr''.1
  have hy₂0 : zval y₂ r'' = 0 := zval_genFun_self r''
  set Wl := zeroPart (pullB B v') T hT y₂ H
  have hWl : Wl = zeroPart (pullB B v') (Sall r) AddClosed.sall (lexZ (pullZ v' q) y₂) g'' :=
    (zeroPart_lexZ AddClosed.sall zero_not_mem_sall hB'' (pullZ v' q) y₂ hg'').symm
  -- the log of the wall is the restriction of `log H` to the ray
  obtain ⟨hl0, hls, _⟩ := log_exists hB'' hT hH
  have hlogW : logG (pullB B v') Wl.val = restr (Szero y₂ T) (logG (pullB B v') H.val) := by
    rw [zeroPart_abel hB'' hT hT0 hab hH y₂]
    refine logG_expG hB'' hT ?_ ?_
    · rw [coeff_restr]; split_ifs <;> simp [hl0]
    · intro a ha hc
      rw [coeff_restr] at hc
      split_ifs at hc with h
      · exact h.1
      · exact absurd rfl hc
  have hcoefW : ∀ s : ℕ, 1 ≤ s → coeff (s • r'') (logG (pullB B v') Wl.val) =
      coeff (s • r'') (logG (pullB B v') H.val) := by
    intro s hs
    rw [hlogW, coeff_restr, if_pos]
    refine ⟨AddClosed.nsmul_mem hT hr''T s hs, ?_⟩
    rw [zval_nsmul, hy₂0, smul_zero]
  -- a real generic functional with the same low-degree sign pattern
  obtain ⟨ε, -, hyg, hyp⟩ := exists_perturb (y₁ := realZ (pullZ v' q)) (y₂ := y₂) (v := r'')
    (fun c _ h2 => hy₂ c h2) d
  have hyp' := samePat_lex_realZ hyp
  set y := realZ (pullZ v' q) + ε • y₂
  have hyr : zval y r'' = 0 := by
    rw [zval_add_smul, zval_realZ, hy₂0, hr''T.2]; simp
  -- conclusion from positivity of the real wall
  have finish : ∀ e, e ≤ d → PosMod hB'' e r'' (zeroPart (pullB B v') (Sall r) AddClosed.sall y g'') →
      (∀ s : ℕ, 1 ≤ s → tdeg (pushE v' (s • r'')) ≤ d → tdeg (s • r'') ≤ e) →
      ∃ (c : ℕ → ℕ) (N : ℕ), ∀ s : ℕ, 1 ≤ s → tdeg (pushE v' (s • r'')) ≤ d →
        coeff (s • r'') (logG (pullB B v') H.val) = coeff (s • r'') (posRay r'' c N) := by
    intro e he hP hdeg
    have hP' := posMod_samePat hB'' hg'' (hyp'.mono he) hP
    rw [← hWl] at hP'
    have hWmem : Wl ∈ G (pullB B v') (Sall r) AddClosed.sall :=
      G_mono _ _ (fun a ha => ha.1.1) (zeroPart_mem hT hT0 hB'' y₂ hH)
    obtain ⟨c, N, hcN⟩ := eqUpTo_of_posMod hB'' hWmem hP'
    exact ⟨c, N, fun s hs hsd => by rw [← hcoefW s hs]; exact hcN _ (hdeg s hs hsd)⟩
  by_cases h2 : ∃ a, r'' a ≠ 0 ∧ 2 ≤ tdeg (v' a)
  · -- a non-basis generator is used: degree drop, `Q(d-1)`
    obtain ⟨a, hra, hva⟩ := h2
    refine finish (d - 1) (Nat.sub_le _ _) (hQ r _ hB'' c'' NN r'' hr'' y hyg hyr) fun s hs hsd => ?_
    have hxa : (s • r'') a ≠ 0 := by
      simp only [Finsupp.smul_apply, smul_eq_mul]; exact Nat.mul_ne_zero (by omega) hra
    have := tdeg_pushE_gt hv' hxa hva
    omega
  push_neg at h2
  have h1 : ∀ a, r'' a ≠ 0 → tdeg (v' a) = 1 := fun a ha => by
    have := h2 a ha; have := one_le_tdeg (hv' a); omega
  obtain ⟨a, ha⟩ := exists_ne_of_ne_zero hr''.1
  by_cases hbas : ∀ i, i ≠ a → r'' i = 0
  · -- a basis vector: the incoming data
    have hra : r'' = eb a := by
      apply hr''.eq_eb
      intro i j
      by_cases hi : i = a <;> by_cases hj : j = a
      · subst hi; subst hj; ring
      · subst hi; simp [eb, Finsupp.single_apply, Ne.symm hj, hbas j hj]
      · subst hj; simp [eb, Finsupp.single_apply, Ne.symm hi, hbas i hi]
      · simp [eb, Finsupp.single_apply, Ne.symm hi, Ne.symm hj, hbas i hi, hbas j hj]
    refine ⟨c'' a, NN, fun s hs _ => ?_⟩
    rw [← hcoefW s hs, hWl]
    have hz0 : zval (lexZ (pullZ v' q) y₂) (eb a) = 0 := by
      rw [zval_lexZ, ← hra, hr''T.2, hy₂0]; rfl
    have hgen : ∀ x, x ≠ 0 → zval (lexZ (pullZ v' q) y₂) x = 0 → Par (eb a) x := by
      intro x _ hx
      rw [zval_lexZ] at hx
      have := (lex_zero_iff _ _).1 hx
      rw [← hra]; exact hy₂.par this.2
    rw [logG_zeroPart_basis hB'' hg'' hz0 hgen, gcsd_thetaD, posTheta, projR_sum, hra]
    rw [Finset.sum_eq_single a]
    · rw [projR_posRay_eb (hra ▸ hr'') a (c'' a) NN, if_pos rfl]
    · intro b _ hba
      rw [projR_posRay_eb (hra ▸ hr'') b (c'' b) NN, if_neg]
      intro h; exact hba (Finsupp.single_left_injective one_ne_zero h).symm
    · simp
  · -- two basis generators: the 2-face case
    push_neg at hbas
    obtain ⟨b, hba, hrb⟩ := hbas
    have hsupp : ∀ i, i ≠ a → i ≠ b → r'' i = 0 := by
      intro i hia hib
      by_contra hri
      exact hthree a b i (Ne.symm hba) (Ne.symm hia) (Ne.symm hib) (h1 a ha) (h1 b hrb) (h1 i hri)
    refine finish d le_rfl (hR a b (Ne.symm hba) (h1 a ha) (h1 b hrb) r _ hB'' c'' NN a b r''
      (Ne.symm hba) hr'' hsupp y hyg hyr) fun s _ hsd => (tdeg_le_pushE hv' _).trans hsd

/-- **The joint step** (hypothesis `hjoint` of `walk_posMod`): the outgoing wall at a joint of the walk is
positive, given the incoming wall in direction `v`, `Q(d-1)`, and `R'2(d)` if the joint contains two basis vectors. -/
theorem joint_step {d : ℕ} (hd : 1 ≤ d) (hQ : QPos (d - 1)) {n : ℕ} {B : Mat n} (hB : IsSkew B)
    (c : Fin n → ℕ → ℕ) (N : ℕ) {v : Fin n →₀ ℕ} (hv : IsPrim v) {z : Fin n → ℝ} (hz : GenZ z v) (t : ℝ)
    (hR : ∀ i j : Fin n, i ≠ j → zval (zt z (zfun B v) t) (eb i) = 0 → zval (zt z (zfun B v) t) (eb j) = 0 →
      R2Pos d)
    (hin : PosMod hB d v
      (zeroPart B (Sall n) AddClosed.sall (lexZ (zt z (zfun B v) t) (zfun B v)) (gcsd hB c N))) :
    PosMod hB d v
      (zeroPart B (Sall n) AddClosed.sall (lexZ (zt z (zfun B v) t) (-(zfun B v))) (gcsd hB c N)) := by
  classical
  set p := zfun B v with hp
  set zc := zt z p t with hzc
  set g := gcsd hB c N
  have hg := gcsd_mem hB c N
  have hgen : ∀ a ∈ Sall n, zval z a = 0 → Par v a := fun a _ ha => hz.par ha
  set Sc := Szero zc (Sall n)
  have hSc : AddClosed Sc := AddClosed.sall.zero zc
  have hSc0 : (0 : Fin n →₀ ℕ) ∉ Sc := fun h => h.1 rfl
  set J := zeroPart B (Sall n) AddClosed.sall zc g
  have hJ : J ∈ G B Sc hSc := zeroPart_mem AddClosed.sall zero_not_mem_sall hB zc hg
  have hlex : ∀ q : Fin n → ℤ, zeroPart B (Sall n) AddClosed.sall (lexZ zc q) g = zeroPart B Sc hSc q J :=
    fun q => zeroPart_lexZ AddClosed.sall zero_not_mem_sall hB zc q hg
  have F3 : ∀ a ∈ Sc, om B a v = 0 → Par v a := by
    intro a ha h0
    apply hgen a ha.1
    have := ha.2
    rw [hzc, zval_zt, hp, zval_zfun, h0] at this
    simpa using this
  have F2 : ∀ w ∈ Sc, ¬ Par v w → ∀ a ∈ Sc, om B a w = 0 → Par w a := fun w hw hwv a ha haw =>
    par_of_zero hB hz ha.2 hw.2 (om_ne_of_zero hB hgen hw.1 hw.2 hwv) haw
  have hpsi : ∀ w, IsPrim w → (∀ a ∈ Szero (zfun B w) Sc, Par w a) →
      psiR B Sc hSc w J = zeroPart B Sc hSc (zfun B w) J := by
    intro w hw hray
    rw [← zeroPart_ray_eq_psiR hB hSc hSc0 hw.1 hJ (z := (0 : Fin n → ℤ)) (by simp [zval])
      (fun a ha _ => hray a ha)]
    exact zeroPart_self (hSc.zero _) (zero_not_mem_Szero hSc0 _) (hSc.zero _) (0 : Fin n → ℤ)
      (fun a ha => ⟨ha, by simp [zval]⟩) (zeroPart_mem hSc hSc0 hB (zfun B w) hJ)
  -- incoming walls
  set Wset := (lowExps n d).filter (fun w => IsPrim w ∧ zval zc w = 0)
  set e : (Fin n →₀ ℕ) → ℕ := fun w => if w = v then d else d - 1
  have hPw : ∀ w ∈ Wset, PosMod hB (e w) w (psiR B Sc hSc w J) := by
    intro w hwW
    obtain ⟨-, hw, hwz⟩ := Finset.mem_filter.1 hwW
    have hwSc : w ∈ Sc := ⟨hw.1, hwz⟩
    by_cases hwv : w = v
    · subst hwv
      simp only [e, if_pos rfl]
      rw [hpsi w hw (fun a ha => F3 a ha.1 (by rw [← zval_zfun]; exact ha.2)), ← hlex]
      exact hin
    · have hnpar : ¬ Par v w := fun h => hwv (prim_unique hv hw h).symm
      simp only [e, if_neg hwv]
      rw [hpsi w hw (fun a ha => F2 w hwSc hnpar a ha.1 (by rw [← zval_zfun]; exact ha.2)), ← hlex]
      exact incoming_posMod hB hg hz hgen hw.1 hwz hnpar (d - 1)
        (fun z' hz' hz'w => hQ n B hB c N w hw z' hz' hz'w)
  have hEw : ∀ w ∈ Wset, ∃ (cw : ℕ → ℕ) (Nw : ℕ),
      EqUpTo (e w) (logG B (psiR B Sc hSc w J).val) (posRay w cw Nw) := by
    intro w hwW
    have hw := (Finset.mem_filter.1 hwW).2.1
    refine eqUpTo_of_posMod hB (G_mono _ _ (fun a ha => ha.1.1)
      (psiR_spec hSc hSc0 hB hw.1 hJ).1) (hPw w hwW)
  choose! cw Nw hcw using hEw
  have hThJ : ∀ w ∈ Wset, ∀ x, x ≠ 0 → Par w x →
      coeff x (ThetaD B Sc hSc J) = coeff x (logG B (psiR B Sc hSc w J).val) := by
    intro w hwW x hx0 hpar
    have := thetaR_eq_projR hB hSc hSc0 (Finset.mem_filter.1 hwW).2.1 hJ
    rw [thetaR] at this
    rw [this, coeff_projR, if_pos ⟨hx0, hpar⟩]
  -- the comparison element
  set r := Wset.card
  let eW : Fin r ≃ {x // x ∈ Wset} := Wset.equivFin.symm
  set v' : Fin r → (Fin n →₀ ℕ) := fun a => (eW a).1 with hv'def
  have hv'W : ∀ a, v' a ∈ Wset := fun a => (eW a).2
  have hv'P : ∀ a, IsPrim (v' a) := fun a => (Finset.mem_filter.1 (hv'W a)).2.1
  have hv'0 : ∀ a, v' a ≠ 0 := fun a => (hv'P a).1
  have hv'inj : Function.Injective v' := fun a b h => eW.injective (Subtype.ext h)
  have hv'surj : ∀ w ∈ Wset, ∃ a, v' a = w := fun w hw => ⟨eW.symm ⟨w, hw⟩, by simp [hv'def]⟩
  set NN := ∑ w ∈ Wset, Nw w
  set c'' : Fin r → ℕ → ℕ := fun a s => if s ≤ Nw (v' a) then cw (v' a) s else 0
  have hB'' := isSkew_pullB (v := v') hB
  set g'' := gcsd hB'' c'' NN
  have hg'' := gcsd_mem hB'' c'' NN
  set J' := pushU hv'0 hB AddClosed.sall ⟨g'', hg''⟩
  have himg : pushE v' '' Sall r ⊆ Sc := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun h => hx ((pushE_eq_zero_iff hv'0 x).1 h), ?_⟩
    rw [← zval_pullZ]
    have hz' : pullZ v' zc = 0 := funext fun a => (Finset.mem_filter.1 (hv'W a)).2.2
    rw [hz']; simp [zval]
  have hJ'im := pushU_mem hv'0 hB AddClosed.sall ⟨g'', hg''⟩
  have hJ' : J' ∈ G B Sc hSc := G_mono _ _ himg hJ'im
  have him0 := zero_not_mem_image hv'0 (zero_not_mem_sall (n := r))
  have hThJ' : ThetaD B Sc hSc J' = ∑ a, posRay (v' a) (cw (v' a)) (Nw (v' a)) := by
    rw [← ThetaD_mono hSc hSc0 hB (addClosed_image AddClosed.sall) him0 himg hJ'im,
      ThetaD_pushU hv'0 hB AddClosed.sall zero_not_mem_sall, gcsd_thetaD, posTheta, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pushPS_posRay hv'0 (eb_ne_zero a), pushE_eb]
    exact posRay_trunc _ _ (Finset.single_le_sum (f := Nw) (fun _ _ => Nat.zero_le _) (hv'W a))
  have hsumcoef : ∀ w ∈ Wset, ∀ x, x ≠ 0 → Par w x →
      coeff x (∑ a, posRay (v' a) (cw (v' a)) (Nw (v' a))) = coeff x (posRay w (cw w) (Nw w)) := by
    intro w hw x hx0 hpar
    obtain ⟨a, rfl⟩ := hv'surj w hw
    rw [map_sum, Finset.sum_eq_single a]
    · intro b _ hba
      by_contra hc
      obtain ⟨s, -, hxs⟩ := posRay_supp _ _ hc
      apply hba; apply hv'inj
      exact prim_unique (hv'P b) (hv'P a) (par_trans hx0 (hxs ▸ par_smul (v' b) s) (par_symm' hpar))
    · simp
  have hcomp : ∀ x, x ≠ 0 → (∀ w, IsPrim w → Par w x → tdeg x ≤ e w) →
      coeff x (ThetaD B Sc hSc J) = coeff x (ThetaD B Sc hSc J') := by
    intro x hx0 hxe
    by_cases hxSc : x ∈ Sc
    · obtain ⟨w, hw, s, hs⟩ := exists_prim hx0
      have hs1 : s ≠ 0 := by rintro rfl; simp at hs; exact hx0 hs
      have hpar : Par w x := hs ▸ par_smul w s
      have hle := hxe w hw hpar
      have hwz : zval zc w = 0 := by
        have h := hxSc.2
        rw [hs, zval_nsmul] at h
        exact (smul_eq_zero.1 h).resolve_left hs1
      have hwd : tdeg w ≤ d := by
        have h1 : tdeg w ≤ tdeg x := by
          rw [hs, map_nsmul, smul_eq_mul]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hs1)
        have h2 : e w ≤ d := by simp only [e]; split_ifs <;> omega
        omega
      have hwW : w ∈ Wset := Finset.mem_filter.2 ⟨mem_lowExps.2 hwd, hw, hwz⟩
      rw [hThJ w hwW x hx0 hpar, hcw w hwW x hle, hThJ', hsumcoef w hwW x hx0 hpar]
    · have h1 : coeff x (ThetaD B Sc hSc J) = 0 := by
        by_contra h; exact hxSc ((ThetaD_supp hSc hSc0 hB hJ).1 x hx0 h)
      have h2 : coeff x (ThetaD B Sc hSc J') = 0 := by
        by_contra h; exact hxSc ((ThetaD_supp hSc hSc0 hB hJ').1 x hx0 h)
      rw [h1, h2]
  have hEq1 : EqUpTo (d - 1) (ThetaD B Sc hSc J) (ThetaD B Sc hSc J') := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; rw [coeff_ThetaD, coeff_ThetaD, if_pos rfl, if_pos rfl]
    · exact hcomp x hx0 fun w _ _ => le_trans hx (by simp only [e]; split_ifs <;> omega)
  have hc : J⁻¹ * J' ∈ G B (geS Sc tdeg d) (hSc.geS _ _) := by
    have := thetaD_unique_mod hSc hSc0 hB hJ hJ' (d - 1) hEq1
    rwa [Nat.sub_add_cancel hd] at this
  have hq : ∀ x ∈ Szero (-p) Sc, tdeg x = d → coeff x (ThetaD B Sc hSc J) = coeff x (ThetaD B Sc hSc J') := by
    intro x hx hxd
    have hx0 : x ≠ 0 := hx.1.1
    have hpv : Par v x := F3 x hx.1 (by
      have := hx.2; rw [zval_neg_int, hp, zval_zfun] at this; linarith)
    refine hcomp x hx0 fun w hw hwx => ?_
    have : w = v := (prim_unique hv hw (par_trans hx0 hpv (par_symm' hwx))).symm
    rw [this]; simp [e, hxd]
  have htr := zeroPart_trunc hSc hSc0 hB hJ hJ' hd hc (-p) hq
  -- the outgoing wall of the comparison element
  set T := Szero (pullZ v' (-p)) (Sall r)
  have hT : AddClosed T := AddClosed.sall.zero _
  have hT0 : (0 : Fin r →₀ ℕ) ∉ T := fun h => h.1 rfl
  have hTw : ∀ x ∈ T, Par v (pushE v' x) := by
    intro x hx
    refine F3 _ (himg ⟨x, hx.1, rfl⟩) ?_
    have := hx.2
    rw [zval_pullZ, zval_neg_int, hp, zval_zfun] at this
    linarith
  have hTsat : ∀ x : Fin r →₀ ℕ, ∀ s : ℕ, 1 ≤ s → s • x ∈ T → x ∈ T := by
    intro x s hs hx
    refine ⟨fun h => hx.1 (by rw [h, smul_zero]), ?_⟩
    have := hx.2
    rw [zval_nsmul] at this
    exact (smul_eq_zero.1 this).resolve_left (by omega)
  have hab : ∀ x ∈ T, ∀ y ∈ T, om (pullB B v') x y = 0 := by
    intro x hx y hy
    rw [om_pullB]
    have hy0 : pushE v' y ≠ 0 := fun h => hy.1 ((pushE_eq_zero_iff hv'0 y).1 h)
    exact om_self_par hB hy0 (par_trans hv.1 (par_symm' (hTw y hy)) (hTw x hx))
  have heb : ∀ a, tdeg (v' a) = 1 → ∃ i, v' a = eb i := fun a h => eq_eb_of_tdeg_one h
  have hthree : ∀ a b e' : Fin r, a ≠ b → a ≠ e' → b ≠ e' → tdeg (v' a) = 1 → tdeg (v' b) = 1 →
      tdeg (v' e') = 1 → False := by
    intro a b e' hab' hae hbe ha hb he'
    obtain ⟨i, hi⟩ := heb a ha
    obtain ⟨j, hj⟩ := heb b hb
    obtain ⟨l, hl⟩ := heb e' he'
    have hz' : ∀ x, zval zc (v' x) = 0 := fun x => (Finset.mem_filter.1 (hv'W x)).2.2
    have ne : ∀ {x y : Fin r} {i j : Fin n}, x ≠ y → v' x = eb i → v' y = eb j → i ≠ j :=
      fun hxy hx hy hij => hxy (hv'inj (by rw [hx, hy, hij]))
    exact no_three_eb hB hv hz hgen (ne hab' hi hj) (ne hae hi hl) (ne hbe hj hl)
      (hi ▸ hz' a) (hj ▸ hz' b) (hl ▸ hz' e')
  have hR' : ∀ a b : Fin r, a ≠ b → tdeg (v' a) = 1 → tdeg (v' b) = 1 → R2Pos d := by
    intro a b hab' ha hb
    obtain ⟨i, hi⟩ := heb a ha
    obtain ⟨j, hj⟩ := heb b hb
    have hz' : ∀ x, zval zc (v' x) = 0 := fun x => (Finset.mem_filter.1 (hv'W x)).2.2
    exact hR i j (fun hij => hab' (hv'inj (by rw [hi, hj, hij]))) (hi ▸ hz' a) (hj ▸ hz' b)
  have hH : zeroPart (pullB B v') (Sall r) AddClosed.sall (pullZ v' (-p)) g'' ∈ G (pullB B v') T hT :=
    zeroPart_mem AddClosed.sall zero_not_mem_sall hB'' _ hg''
  have hout : PosMod hB d v (zeroPart B Sc hSc (-p) J') := by
    rw [← zeroPart_mono hSc hSc0 hB (addClosed_image AddClosed.sall) him0 himg (-p) hJ'im,
      zeroPart_pushU hv'0 hB AddClosed.sall zero_not_mem_sall (-p) ⟨g'', hg''⟩,
      pushU_congr hv'0 hB AddClosed.sall hT _ ⟨_, hH⟩ rfl]
    exact posMod_pushU_of_rays hv'0 hB hT hT0 hTsat hv hTw ⟨_, hH⟩ fun r'' hr''T hr'' _ =>
      ray_pos hB hv'0 c'' NN (-p) hd hab hQ hR' hthree hr''T hr''
  rw [hlex (-p)]
  refine hout.congr hB ?_
  have e2 : (zeroPart B Sc hSc (-p) J')⁻¹ * zeroPart B Sc hSc (-p) J =
      ((zeroPart B Sc hSc (-p) J)⁻¹ * zeroPart B Sc hSc (-p) J')⁻¹ := by group
  rw [e2]
  exact G_mono _ _ (fun a (ha : a ∈ geS (Szero (-p) Sc) tdeg (d + 1)) =>
    (⟨ha.1.1.1, ha.2⟩ : a ∈ geS (Sall n) tdeg (d + 1))) ((G B _ _).inv_mem htr)

end QuiverMutation.Positivity
