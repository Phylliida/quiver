import QuiverMutation.Positivity.PentWalls

/-!
# Splitting the data of a generalized CSD

* `abel_walls`: rank 2 with `B = 0`: interior walls are trivial.
* `pent_walls_neg`: rank 2 with `B 0 1 = -1` (swap of coordinates).
* `Rank2Walls`, `walls_split`: if `π_*` maps the data of `gcsd(pullB B v', c'')` to the data of `gcsd(B, c)`, the walls of
  `gcsd(B, c)` are positive modulo degree `> d` given `QPos (d-1)` and positivity of the walls of every 2-face of
  `gcsd(pullB B v', c'')`.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

/-- All walls of `gcsd hB c N` are positive modulo degree `> d`. -/
def Rank2Walls {r : ℕ} (d : ℕ) (B : Mat r) (hB : IsSkew B) (c : Fin r → ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ w : Fin r →₀ ℕ, IsPrim w → ∀ y : Fin r → ℝ, GenZ y w → zval y w = 0 →
    PosMod hB d w (zeroPart B (Sall r) AddClosed.sall y (gcsd hB c N))

section Abel
variable {B : Mat 2} (hB : IsSkew B) (h01 : B 0 1 = 0)

include hB h01 in
theorem abel_walls (c : Fin 2 → ℕ → ℕ) (N d : ℕ) : Rank2Walls d B hB c N := by
  classical
  intro w hw y hy hyw
  by_cases hw0 : w = eb 0
  · subst hw0; exact posMod_basis hB _ _ d 0 hy hyw
  by_cases hw1 : w = eb 1
  · subst hw1; exact posMod_basis hB _ _ d 1 hy hyw
  have b00 : B 0 0 = 0 := by have := hB 0 0; linarith
  have b11 : B 1 1 = 0 := by have := hB 1 1; linarith
  have b10 : B 1 0 = 0 := by have := hB 0 1; rw [h01] at this; simpa using this
  have hom : ∀ a b : Fin 2 →₀ ℕ, om B a b = 0 := fun a b => by
    simp [om, Fin.sum_univ_two, b00, b11, b10, h01]
  set g := gcsd hB c N
  have hg := gcsd_mem hB c N
  have hab : ∀ a ∈ Sall 2, ∀ b ∈ Sall 2, om B a b = 0 := fun a _ b _ => hom a b
  obtain ⟨hl0, hls, -⟩ := log_exists hB AddClosed.sall hg
  -- `log g` is the diagonal data
  have hlog : logG B g.val = posTheta c N := by
    rw [← gcsd_thetaD hB c N]
    ext a
    rw [coeff_ThetaD]
    split_ifs with ha0
    · subst ha0; exact hl0
    · have hT : ∀ x ∈ Sall 2, x ∈ Szero (zfun B a) (Sall 2) := fun x hx => ⟨hx, by rw [zval_zfun, hom]⟩
      have hgT : g ∈ G B (Szero (zfun B a) (Sall 2)) (AddClosed.sall.zero _) := G_mono _ _ hT hg
      have h1 : zeroPart B (Sall 2) AddClosed.sall (zfun B a) g = g :=
        zeroPart_self AddClosed.sall zero_not_mem_sall AddClosed.sall _ hT hg
      have hT0 : (0 : Fin 2 →₀ ℕ) ∉ Szero (zfun B a) (Sall 2) := fun h => h.1 rfl
      rw [thetaR, psiR, h1, zeroPart_abel hB (AddClosed.sall.zero _) hT0
        (fun x hx z hz => hom x z) hgT (xiF a)]
      rw [logG_expG hB (AddClosed.sall.zero (zfun B a))]
      · rw [coeff_restr, if_pos ⟨hT a ha0, (zval_xiF_eq_zero_iff a a).2 (fun i j => by ring)⟩]
      · rw [coeff_restr]; split_ifs
        · exact hl0
        · rfl
      · intro x _ hx
        rw [coeff_restr] at hx
        split_ifs at hx with h
        · exact h.1
        · exact absurd rfl hx
  have hW := zeroPart_abel hB AddClosed.sall zero_not_mem_sall hab hg y
  have hres : restr (Szero y (Sall 2)) (logG B g.val) = 0 := by
    ext x
    rw [coeff_restr, map_zero]
    split_ifs with hx
    · rw [hlog, posTheta, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_contra hc
      obtain ⟨t, ht, rfl⟩ := posRay_supp _ _ hc
      have := hy.par hx.2
      have h := hw.eq_eb (par_of_smul ht this)
      fin_cases i
      · exact hw0 (by simpa using h)
      · exact hw1 (by simpa using h)
    · rfl
  rw [hres, expG_zero] at hW
  have h1 : zeroPart B (Sall 2) AddClosed.sall y g = 1 := Units.ext hW
  rw [h1]; exact posMod_one hB d w

end Abel

/-- Swapping the two coordinates. -/
noncomputable def swap2 : Fin 2 → (Fin 2 →₀ ℕ) := ![eb 1, eb 0]

lemma swap2_ne : ∀ a, swap2 a ≠ 0 := by intro a; fin_cases a <;> simp [swap2, eb]

/-- The `A₂` CSD with `B 0 1 = -1`. -/
theorem pent_walls_neg {B : Mat 2} (hB : IsSkew B) (h01 : B 0 1 = -1) (d : ℕ) :
    Rank2Walls d B hB (fun _ => delta1) 1 := by
  intro w hw y hy hyw
  have hB' := isSkew_pullB (v := swap2) hB
  have h01' : pullB B swap2 0 1 = 1 := by
    simp only [pullB, swap2, Matrix.cons_val_zero, Matrix.cons_val_one, om_eb]
    have := hB 0 1; rw [h01] at this; simp [this]
  refine wall_pos_push hB swap2_ne _ _ (fun _ => delta1) 1 ?_ hw hy ?_
  · rw [posTheta, map_sum, Fin.sum_univ_two, Fin.sum_univ_two,
      pushPS_posRay swap2_ne (eb_ne_zero 0), pushPS_posRay swap2_ne (eb_ne_zero 1), pushE_eb, pushE_eb]
    simp only [swap2, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [add_comm]
  · intro r'' hr'' _ y'' hy'' hyr''
    exact ⟨d, le_rfl, fun s _ hsd => (tdeg_le_pushE swap2_ne _).trans hsd,
      pent_walls hB' h01' d hr'' hy'' hyr''⟩

/-- **Splitting**: walls through a change of monoid, with the 2-faces as hypothesis. -/
theorem walls_split {d : ℕ} (hd : 1 ≤ d) (hQ : QPos (d - 1)) {n r : ℕ} {B : Mat n} (hB : IsSkew B)
    (c : Fin n → ℕ → ℕ) (N : ℕ) {v' : Fin r → (Fin n →₀ ℕ)} (hv' : ∀ a, v' a ≠ 0) (c'' : Fin r → ℕ → ℕ)
    (NN : ℕ) (hθ : pushPS hv' (posTheta c'' NN) = posTheta c N)
    (hface : ∀ a b : Fin r, a ≠ b → Rank2Walls d (pullB (pullB B v') (ι2 a b))
      (isSkew_pullB (v := ι2 a b) (isSkew_pullB (v := v') hB)) (fun i => c'' (sel2 a b i)) NN) :
    Rank2Walls d B hB c N := by
  classical
  intro w hw y hy _
  have hB'' := isSkew_pullB (v := v') hB
  refine wall_pos_push hB hv' c N c'' NN hθ hw hy ?_
  intro r'' hr'' _ y'' hy'' hyr''
  refine ⟨d, le_rfl, fun s _ hsd => (tdeg_le_pushE hv' _).trans hsd, ?_⟩
  by_cases hbas : ∃ a, r'' = eb a
  · obtain ⟨a, rfl⟩ := hbas
    exact posMod_basis hB'' c'' NN d a hy'' hyr''
  by_cases hfc : ∃ a b, a ≠ b ∧ InFace a b r''
  · obtain ⟨a, b, hab, hF⟩ := hfc
    refine posMod_face hB'' hab c'' NN hr'' hF hy'' (hface a b hab _ (prim_proj2 hab hr'' hF) _
      (genZ_pull2 hab hF hy'') ?_)
    rw [zval_pullZ, pushE_proj2 hab hF, hyr'']
  · refine posMod_wide hd hQ hB'' c'' NN hr'' (fun i j => ?_) hy'' hyr''
    by_contra hno
    push_neg at hno
    by_cases hij : i = j
    · subst hij
      apply hbas
      refine ⟨i, hr''.eq_eb ?_⟩
      intro k l
      by_cases hk : k = i <;> by_cases hl : l = i
      · subst hk; subst hl; ring
      · subst hk; simp [eb, Finsupp.single_apply, Ne.symm hl, hno l hl hl]
      · subst hl; simp [eb, Finsupp.single_apply, Ne.symm hk, hno k hk hk]
      · simp [eb, Finsupp.single_apply, Ne.symm hk, Ne.symm hl, hno k hk hk, hno l hl hl]
    · exact hfc ⟨i, j, hij, fun l hli hlj => hno l hli hlj⟩

end QuiverMutation.Positivity
