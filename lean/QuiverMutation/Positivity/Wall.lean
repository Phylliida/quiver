import QuiverMutation.Positivity.SignPat

/-!
# Positive wall elements and the incoming wall (`docs/formalization-survey/pos/CSDPOS.md` A3, base case)

* `posU hB v c N = exp{posRay v c N, ·}` and `PosMod hB d v W`: `W` agrees with some `posU` modulo `G^{≥ d+1}`.
* `IsPrim v`: `v` generates its ray monoid.
* `zeroPart_ray_eq_psiR` (A3): for `z` with `z(v) = 0` and zero set inside the ray of `v` on `ω(·,v)^⊥`,
  `(g_0^{ω(·,v)})_0^z = ψ_v(g)`.
* `logG_psiR_gcsd`: `log ψ_v(gcsd c N) = posRay (e_a) (c a) N` if `v = e_a`, and `0` for other primitive `v`;
  hence `posMod_psiR_gcsd`.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ} {B : Mat n} (hB : IsSkew B)

/-- The positive wall element `exp{posRay v c N, ·}`. -/
noncomputable def posU (v : Fin n →₀ ℕ) (c : ℕ → ℕ) (N : ℕ) : (OpFam n)ˣ :=
  expU hB AddClosed.sall (posRay_coeff_zero v c N) (fun a ha _ => ha)

lemma posU_mem (v : Fin n →₀ ℕ) (c : ℕ → ℕ) (N : ℕ) : posU hB v c N ∈ G B (Sall n) AddClosed.sall :=
  expU_mem _ _ _ _

/-- `W` is positive (direction `v`) modulo degree `> d`. -/
def PosMod (d : ℕ) (v : Fin n →₀ ℕ) (W : (OpFam n)ˣ) : Prop :=
  ∃ (c : ℕ → ℕ) (N : ℕ), W⁻¹ * posU hB v c N ∈ G B (geS (Sall n) tdeg (d + 1)) (AddClosed.sall.geS _ _)

lemma PosMod.congr {d : ℕ} {v : Fin n →₀ ℕ} {W W' : (OpFam n)ˣ} (h : PosMod hB d v W)
    (e : W⁻¹ * W' ∈ G B (geS (Sall n) tdeg (d + 1)) (AddClosed.sall.geS _ _)) : PosMod hB d v W' := by
  obtain ⟨c, N, hc⟩ := h
  refine ⟨c, N, ?_⟩
  have : W'⁻¹ * posU hB v c N = (W⁻¹ * W')⁻¹ * (W⁻¹ * posU hB v c N) := by group
  rw [this]
  exact (G B _ _).mul_mem ((G B _ _).inv_mem e) hc

lemma PosMod.mono {d e : ℕ} {v : Fin n →₀ ℕ} {W : (OpFam n)ˣ} (h : PosMod hB d v W) (hed : e ≤ d) :
    PosMod hB e v W := by
  unfold PosMod at h ⊢
  obtain ⟨c, N, hc⟩ := h
  refine ⟨c, N, G_mono (AddClosed.sall.geS _ _) (AddClosed.sall.geS _ _) ?_ hc⟩
  intro a ha
  exact ⟨ha.1, le_trans (by omega) ha.2⟩

lemma posMod_of_logG {d : ℕ} {v : Fin n →₀ ℕ} {W : (OpFam n)ˣ} (hW : W ∈ G B (Sall n) AddClosed.sall)
    {c : ℕ → ℕ} {N : ℕ} (h : logG B W.val = posRay v c N) : PosMod hB d v W := by
  unfold PosMod
  refine ⟨c, N, ?_⟩
  have : W = posU hB v c N := by
    apply Units.ext
    rw [posU, expU_val, ← h, (log_exists hB AddClosed.sall hW).2.2]
  rw [this, inv_mul_cancel]
  exact (G B _ _).one_mem

/-! ### Primitive vectors -/

/-- `v` generates the monoid of its ray. -/
def IsPrim (v : Fin n →₀ ℕ) : Prop := v ≠ 0 ∧ ∀ w, w ≠ 0 → Par v w → ∃ t : ℕ, w = t • v

lemma par_symm' {v a : Fin n →₀ ℕ} (h : Par v a) : Par a v := fun i j => by have := h j i; linarith

lemma par_of_smul {v w : Fin n →₀ ℕ} {t : ℕ} (ht : t ≠ 0) (h : Par v (t • w)) : Par v w := fun i j => by
  have := h i j
  simp only [Finsupp.smul_apply, smul_eq_mul] at this
  push_cast at this
  have ht' : (t : ℤ) ≠ 0 := by exact_mod_cast ht
  have : (t : ℤ) * ((w i : ℤ) * v j) = t * ((w j : ℤ) * v i) := by linarith
  exact mul_left_cancel₀ ht' this

lemma IsPrim.eq_eb {v : Fin n →₀ ℕ} (hv : IsPrim v) {a : Fin n} (h : Par v (eb a)) : v = eb a := by
  obtain ⟨t, ht⟩ := hv.2 (eb a) (eb_ne_zero a) h
  have h1 := congrArg tdeg ht
  simp only [map_nsmul, smul_eq_mul, eb, Finsupp.degree_single] at h1
  have : t = 1 := Nat.eq_one_of_mul_eq_one_right h1.symm
  rw [this, one_smul] at ht
  exact ht.symm

/-! ### `thetaR` is the ray restriction of `ThetaD` -/

variable {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S) (hS0 : (0 : Fin n →₀ ℕ) ∉ S)

include hB in
/-- Middle factors depend only on the sign pattern on `T`. -/
lemma zeroPart_congr_sign {Γ Γ' : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']
    {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hT0 : (0 : Fin n →₀ ℕ) ∉ T)
    {z₁ : Fin n → Γ} {z₂ : Fin n → Γ'} (hpos : ∀ a ∈ T, (0 < zval z₁ a ↔ 0 < zval z₂ a))
    (hzero : ∀ a ∈ T, (zval z₁ a = 0 ↔ zval z₂ a = 0)) {x : (OpFam n)ˣ} (hx : x ∈ G B T hT) :
    zeroPart B T hT z₁ x = zeroPart B T hT z₂ x := by
  have hneg : ∀ a ∈ T, zval z₁ a < 0 → zval z₂ a < 0 := by
    intro a ha h
    rcases lt_trichotomy (zval z₂ a) 0 with h1 | h1 | h1
    · exact h1
    · exact absurd ((hzero a ha).2 h1) h.ne
    · exact absurd ((hpos a ha).2 h1) (not_lt.2 h.le)
  obtain ⟨h0, xp, hxp, xm, hxm, e⟩ := isZeroPart_zeroPart hT hT0 hB z₁ hx
  symm
  exact zeroPart_eq hT hT0 z₂ ⟨G_mono (hT.zero z₁) (hT.zero z₂) (fun a ha => ⟨ha.1, (hzero a ha.1).1 ha.2⟩) h0,
    xp, G_mono (hT.pos z₁) (hT.pos z₂) (fun a ha => ⟨ha.1, (hpos a ha.1).1 ha.2⟩) hxp,
    xm, G_mono (hT.neg z₁) (hT.neg z₂) (fun a ha => ⟨ha.1, hneg a ha.1 ha.2⟩) hxm, e⟩

lemma zval_zfun_smul (v b : Fin n →₀ ℕ) (t : ℕ) : zval (zfun B (t • v)) b = t * zval (zfun B v) b := by
  rw [zval_zfun, zval_zfun]
  simp only [om, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

lemma projR_smul {v : Fin n →₀ ℕ} (hv : v ≠ 0) {t : ℕ} (ht : t ≠ 0) (F : PS n) :
    projR (t • v) F = projR v F := by
  classical
  ext c
  rw [coeff_projR, coeff_projR]
  have : Par (t • v) c ↔ Par v c := by
    constructor
    · intro h
      exact par_symm' (par_of_smul ht (par_symm' h))
    · intro h i j
      have := h i j
      simp only [Finsupp.smul_apply, smul_eq_mul]; push_cast
      calc (c i : ℤ) * (t * v j) = t * (c i * v j) := by ring
        _ = t * (c j * v i) := by rw [this]
        _ = c j * (t * v i) := by ring
  simp only [this]

include hS0 hB in
lemma thetaR_eq_projR {v : Fin n →₀ ℕ} (hv : IsPrim v) {g : (OpFam n)ˣ} (hg : g ∈ G B S hS) :
    thetaR B S hS v g = projR v (ThetaD B S hS g) := by
  have hsupp := thetaR_supp hS hS0 hB hv.1 hg
  ext a
  rw [coeff_projR]
  split_ifs with ha
  · rw [coeff_ThetaD, if_neg ha.1]
    obtain ⟨t, rfl⟩ := hv.2 a ha.1 ha.2
    have ht : t ≠ 0 := by rintro rfl; exact ha.1 (zero_smul ℕ v)
    have hsa := thetaR_supp hS hS0 hB ha.1 hg
    have key : ∀ m, euler m (thetaR B S hS (t • v) g) = euler m (thetaR B S hS v g) := by
      intro m
      rw [euler_thetaR hS hS0 hB ha.1 hg, euler_thetaR hS hS0 hB hv.1 hg, parT, parT, projR_smul hv.1 ht,
        zeroPart_congr_sign hB hS hS0 (z₂ := zfun B v) (fun b _ => ?_) (fun b _ => ?_) hg]
      · rw [zval_zfun_smul]
        have : (0 : ℤ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht
        constructor
        · intro h; exact pos_of_mul_pos_right h this.le
        · intro h; exact mul_pos this h
      · rw [zval_zfun_smul]
        have : (t : ℤ) ≠ 0 := by exact_mod_cast ht
        constructor
        · intro h; exact (mul_eq_zero.1 h).resolve_left this
        · intro h; rw [h, mul_zero]
    have : thetaR B S hS (t • v) g = thetaR B S hS v g :=
      sub_eq_zero.1 (euler_injective_off_const (fun m => by rw [map_sub, key, sub_self])
        (by rw [map_sub, hsa.2, hsupp.2, sub_self]))
    rw [this]
  · by_contra hne
    by_cases ha0 : a = 0
    · subst ha0; exact hne hsupp.2
    · exact ha ⟨ha0, (hsupp.1 a ha0 hne).2.2⟩


/-! ### A3: the zero part on the ray at infinity -/

lemma zval_eq_zero_of_par {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {z : Fin n → Γ} {v a : Fin n →₀ ℕ} (hv : v ≠ 0) (hzv : zval z v = 0) (h : Par v a) : zval z a = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hc; push_neg at hc; exact hv (Finsupp.ext hc)
  have e : v j • a = a j • v := by
    ext i
    have := h i j
    simp only [Finsupp.smul_apply, smul_eq_mul]
    exact_mod_cast (by linarith : ((v j : ℤ) * a i) = a j * v i)
  have h2 : v j • zval z a = 0 := by
    have := congrArg (zvalL z) e
    simp only [map_nsmul] at this
    change v j • zval z a = a j • zval z v at this
    rw [this, hzv, smul_zero]
  rcases lt_trichotomy (zval z a) 0 with h3 | h3 | h3
  · exact absurd h2 (nsmul_neg h3 hj).ne
  · exact h3
  · exact absurd h2 (nsmul_pos h3 hj).ne'

include hS0 hB in
/-- **A3**: `(g_0^{ω(·,v)})_0^z = ψ_v(g)` when `z(v) = 0` and `z` vanishes on `ω(·,v)^⊥` only along the ray. -/
theorem zeroPart_ray_eq_psiR {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {v : Fin n →₀ ℕ} (hv : v ≠ 0) {g : (OpFam n)ˣ} (hg : g ∈ G B S hS) {z : Fin n → Γ}
    (hzv : zval z v = 0) (hgen : ∀ a ∈ Szero (zfun B v) S, zval z a = 0 → Par v a) :
    zeroPart B (Szero (zfun B v) S) (hS.zero _) z (zeroPart B S hS (zfun B v) g) = psiR B S hS v g := by
  have hS0' := zero_not_mem_Szero hS0 (S := S) (zfun B v)
  have hg0 := zeroPart_mem hS hS0 hB (zfun B v) hg
  obtain ⟨hx, xp, hxp, xm, hxm, e⟩ := isZeroPart_zeroPart (hS.zero _) hS0' hB z hg0
  refine psiR_eq_of hS hS0 hB hv hg (G_mono ((hS.zero _).zero z) (hS.ray v)
    (fun a (ha : a ∈ Szero z (Szero (zfun B v) S)) =>
      (⟨ha.1.1, fun h0 => hS0 (h0 ▸ ha.1.1), hgen a ha.1 ha.2⟩ : a ∈ raySet S v)) hx) fun m => ?_
  have m0 : ∀ {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T), T ⊆ Szero (zfun B v) S →
      ∀ {u : (OpFam n)ˣ}, u ∈ G B T hT → IsGElt B (Szero (zfun B v) S) u.val :=
    fun hT h _ hu => G_mono hT (hS.zero _) h hu
  have hxp0 := m0 _ (fun _ h => h.1) hxp
  have hx0 := m0 _ (fun _ h => h.1) hx
  have hxm0 := m0 _ (fun _ h => h.1) hxm
  have hnp : ∀ a ∈ Spos z (Szero (zfun B v) S), ¬ Par v a := fun a ha hp =>
    (ha.2.ne' (zval_eq_zero_of_par hv hzv hp))
  have hnm : ∀ a ∈ Sneg z (Szero (zfun B v) S), ¬ Par v a := fun a ha hp =>
    (ha.2.ne (zval_eq_zero_of_par hv hzv hp))
  conv_rhs => rw [e]
  rw [Units.val_mul, Units.val_mul, parT_mul hB hS hv ((hxp0.mul hx0 (hS.zero _))) hxm0,
    parT_mul hB hS hv hxp0 hx0, parT_eq_zero ((hS.zero _).pos z) hnp hxp,
    parT_eq_zero ((hS.zero _).neg z) hnm hxm, zero_add, add_zero]

/-! ### The incoming walls of `gcsd` -/

lemma projR_posRay_eb {v : Fin n →₀ ℕ} (hv : IsPrim v) (a : Fin n) (c : ℕ → ℕ) (N : ℕ) :
    projR v (posRay (eb a) c N) = if v = eb a then posRay (eb a) c N else 0 := by
  classical
  ext b
  rw [coeff_projR]
  split_ifs with h1 h2 h2
  · rfl
  · rw [map_zero]
    by_contra hne
    obtain ⟨s, hs, rfl⟩ := posRay_supp c N hne
    exact h2 (hv.eq_eb (par_of_smul hs h1.2))
  · rw [h2] at h1
    push_neg at h1
    by_contra hne
    obtain ⟨s, hs, rfl⟩ := posRay_supp c N (Ne.symm hne)
    have hb0 : s • eb a ≠ 0 := by
      intro h0; have := congrArg tdeg h0; simp [eb, hs] at this
    exact h1 hb0 (par_smul (eb a) s)
  · simp


lemma projR_zero' (v : Fin n →₀ ℕ) : projR v (0 : PS n) = 0 := by
  classical
  ext b; rw [coeff_projR]; simp

lemma projR_sum (v : Fin n →₀ ℕ) {ι : Type*} (s : Finset ι) (F : ι → PS n) :
    projR v (∑ i ∈ s, F i) = ∑ i ∈ s, projR v (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [projR_zero']
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, projR_add, ih]

lemma posRay_zero (v : Fin n →₀ ℕ) (N : ℕ) : posRay v (fun _ => 0) N = 0 := by
  simp [posRay]

include hB in
/-- The incoming walls of `gcsd`: `ψ_v(gcsd c N)` is positive (it is `exp(posRay (e_a) (c a) N)` for
`v = e_a`, and trivial for other primitive `v`). -/
theorem posMod_psiR_gcsd {v : Fin n →₀ ℕ} (hv : IsPrim v) (c : Fin n → ℕ → ℕ) (N d : ℕ) :
    PosMod hB d v (psiR B (Sall n) AddClosed.sall v (gcsd hB c N)) := by
  classical
  have hmem : psiR B (Sall n) AddClosed.sall v (gcsd hB c N) ∈ G B (Sall n) AddClosed.sall :=
    G_mono _ _ (fun a ha => ha.1)
      (psiR_spec AddClosed.sall zero_not_mem_sall hB hv.1 (gcsd_mem hB c N)).1
  have hlog : logG B (psiR B (Sall n) AddClosed.sall v (gcsd hB c N)).val =
      ∑ a, if v = eb a then posRay (eb a) (c a) N else 0 := by
    rw [← thetaR, thetaR_eq_projR hB AddClosed.sall zero_not_mem_sall hv (gcsd_mem hB c N), gcsd_thetaD,
      posTheta, projR_sum]
    exact Finset.sum_congr rfl fun a _ => projR_posRay_eb hv a (c a) N
  by_cases h : ∃ a, v = eb a
  · obtain ⟨a, rfl⟩ := h
    refine posMod_of_logG hB hmem (c := c a) (N := N) ?_
    rw [hlog, Finset.sum_eq_single a]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg]
      intro hab
      apply hb
      have := congrArg (fun f => f a) hab
      simp only [eb, Finsupp.single_eq_same] at this
      by_contra hba
      rw [Finsupp.single_eq_of_ne (Ne.symm hba)] at this
      exact one_ne_zero this
    · intro h; exact absurd (Finset.mem_univ a) h
  · push_neg at h
    refine posMod_of_logG hB hmem (c := fun _ => 0) (N := N) ?_
    rw [hlog, posRay_zero]
    exact Finset.sum_eq_zero fun a _ => if_neg (h a)

end QuiverMutation.Positivity
