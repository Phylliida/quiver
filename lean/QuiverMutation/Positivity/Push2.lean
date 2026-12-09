import QuiverMutation.Positivity.Face2

/-!
# Walls of a generalized CSD through a change of monoid

* `ray_pos_gen`: rays of the zero part of `g'' = gcsd(pullB B v', c'')` at a real functional `pullZ v' q`, from
  positivity of the walls of `g''` at real generic points.
* `wall_pos_push`: if `π_*` maps the data of `g''` to the data of `g = gcsd(B, c)`, the walls of `g` are positive as soon
  as the walls of `g''` are positive in the relevant degrees.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {r n : ℕ} {B : Mat n} (hB : IsSkew B) {v' : Fin r → (Fin n →₀ ℕ)} (hv' : ∀ a, v' a ≠ 0)

/-- Hypothesis shape: the walls of `g''` along rays of `T` are positive in the degrees that matter. -/
def WallHyp (hB : IsSkew B) (v' : Fin r → (Fin n →₀ ℕ)) (c'' : Fin r → ℕ → ℕ) (NN d : ℕ)
    (T : Set (Fin r →₀ ℕ)) : Prop :=
  ∀ r'' : Fin r →₀ ℕ, IsPrim r'' → r'' ∈ T → ∀ y : Fin r → ℝ, GenZ y r'' → zval y r'' = 0 →
    ∃ e, e ≤ d ∧ (∀ s : ℕ, 1 ≤ s → tdeg (pushE v' (s • r'')) ≤ d → tdeg (s • r'') ≤ e) ∧
      PosMod (isSkew_pullB (v := v') hB) e r''
        (zeroPart (pullB B v') (Sall r) AddClosed.sall y (gcsd (isSkew_pullB (v := v') hB) c'' NN))

include hv' in
theorem ray_pos_gen (c'' : Fin r → ℕ → ℕ) (NN : ℕ) (q : Fin n → ℝ) {d : ℕ}
    (hab : ∀ x ∈ Szero (pullZ v' q) (Sall r), ∀ y ∈ Szero (pullZ v' q) (Sall r), om (pullB B v') x y = 0)
    (hW : WallHyp hB v' c'' NN d (Szero (pullZ v' q) (Sall r)))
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
  obtain ⟨hl0, -, -⟩ := log_exists hB'' hT hH
  have hlogW : logG (pullB B v') Wl.val = restr (Szero y₂ T) (logG (pullB B v') H.val) := by
    rw [zeroPart_abel hB'' hT hT0 hab hH y₂]
    refine logG_expG hB'' hT ?_ ?_
    · rw [coeff_restr]; split_ifs <;> simp [hl0]
    · intro a _ hc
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
  obtain ⟨ε, -, hyg, hyp⟩ := exists_perturb (y₁ := pullZ v' q) (y₂ := y₂) (v := r'')
    (fun c _ h2 => hy₂ c h2) d
  have hyr : zval (pullZ v' q + ε • y₂) r'' = 0 := by
    rw [zval_add_smul, hy₂0, hr''T.2]; simp
  obtain ⟨e, he, hdeg, hP⟩ := hW r'' hr'' hr''T _ hyg hyr
  have hP' := posMod_samePat hB'' hg'' (hyp.mono he) hP
  rw [← hWl] at hP'
  have hWmem : Wl ∈ G (pullB B v') (Sall r) AddClosed.sall :=
    G_mono _ _ (fun a ha => ha.1.1) (zeroPart_mem hT hT0 hB'' y₂ hH)
  obtain ⟨c, N, hcN⟩ := eqUpTo_of_posMod hB'' hWmem hP'
  exact ⟨c, N, fun s hs hsd => by rw [← hcoefW s hs]; exact hcN _ (hdeg s hs hsd)⟩

include hv' in
/-- **Walls through a change of monoid.** -/
theorem wall_pos_push (c : Fin n → ℕ → ℕ) (N : ℕ) (c'' : Fin r → ℕ → ℕ) (NN : ℕ)
    (hθ : pushPS hv' (posTheta c'' NN) = posTheta c N) {d : ℕ} {w : Fin n →₀ ℕ} (hw : IsPrim w)
    {y : Fin n → ℝ} (hy : GenZ y w) (hW : WallHyp hB v' c'' NN d (Szero (pullZ v' y) (Sall r))) :
    PosMod hB d w (zeroPart B (Sall n) AddClosed.sall y (gcsd hB c N)) := by
  classical
  have hB'' := isSkew_pullB (v := v') hB
  set g'' := gcsd hB'' c'' NN
  have hg'' := gcsd_mem hB'' c'' NN
  have him0 := zero_not_mem_image hv' (zero_not_mem_sall (n := r))
  have himS : pushE v' '' Sall r ⊆ Sall n := by
    rintro _ ⟨x, hx, rfl⟩; exact fun h => hx ((pushE_eq_zero_iff hv' x).1 h)
  have hpm := pushU_mem hv' hB AddClosed.sall ⟨g'', hg''⟩
  have heq : gcsd hB c N = pushU hv' hB AddClosed.sall ⟨g'', hg''⟩ := by
    refine thetaD_injective AddClosed.sall zero_not_mem_sall hB (gcsd_mem hB c N) (G_mono _ _ himS hpm) ?_
    rw [gcsd_thetaD, ← ThetaD_mono AddClosed.sall zero_not_mem_sall hB (addClosed_image AddClosed.sall) him0
      himS hpm, ThetaD_pushU hv' hB AddClosed.sall zero_not_mem_sall]
    exact (by rw [show ThetaD (pullB B v') (Sall r) AddClosed.sall g'' = posTheta c'' NN from gcsd_thetaD _ _ _, hθ])
  set T := Szero (pullZ v' y) (Sall r)
  have hT : AddClosed T := AddClosed.sall.zero _
  have hT0 : (0 : Fin r →₀ ℕ) ∉ T := fun h => h.1 rfl
  have hH : zeroPart (pullB B v') (Sall r) AddClosed.sall (pullZ v' y) g'' ∈ G (pullB B v') T hT :=
    zeroPart_mem AddClosed.sall zero_not_mem_sall hB'' _ hg''
  have hTw : ∀ x ∈ T, Par w (pushE v' x) := fun x hx => hy.par (by rw [← zval_pullZ]; exact hx.2)
  rw [heq, ← zeroPart_mono AddClosed.sall zero_not_mem_sall hB (addClosed_image AddClosed.sall) him0 himS y hpm,
    zeroPart_pushU hv' hB AddClosed.sall zero_not_mem_sall y ⟨g'', hg''⟩,
    pushU_congr hv' hB AddClosed.sall hT _ ⟨_, hH⟩ rfl]
  have hab : ∀ x ∈ T, ∀ z ∈ T, om (pullB B v') x z = 0 := by
    intro x hx z hz
    rw [om_pullB]
    have hz0 : pushE v' z ≠ 0 := fun h => hz.1 ((pushE_eq_zero_iff hv' z).1 h)
    exact om_self_par hB hz0 (par_trans hw.1 (par_symm' (hTw z hz)) (hTw x hx))
  refine posMod_pushU_of_rays hv' hB hT hT0 ?_ hw hTw ⟨_, hH⟩ fun r'' hr''T hr'' _ =>
    ray_pos_gen hB hv' c'' NN y hab hW hr''T hr''
  intro x s hs hx
  refine ⟨fun h => hx.1 (by rw [h, smul_zero]), ?_⟩
  have := hx.2
  rw [zval_nsmul] at this
  exact (smul_eq_zero.1 this).resolve_left (by omega)

end QuiverMutation.Positivity
