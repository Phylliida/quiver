import QuiverMutation.Positivity.Face

/-!
# Walls in a coordinate 2-face are walls of a rank-2 generalized CSD

`R2Pos d` (walls of rank-`r` generalized CSDs in a coordinate 2-face) follows from `R2two d` (rank 2).
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

/-- `R2(d)`: walls of rank-2 generalized CSDs are positive modulo degree `> d`. -/
def R2two (d : ℕ) : Prop :=
  ∀ (B : Mat 2) (hB : IsSkew B) (c : Fin 2 → ℕ → ℕ) (N : ℕ) (w : Fin 2 →₀ ℕ), IsPrim w →
    ∀ y : Fin 2 → ℝ, GenZ y w → zval y w = 0 →
      PosMod hB d w (zeroPart B (Sall 2) AddClosed.sall y (gcsd hB c N))

variable {r : ℕ}

/-- The face functional: `0` on `a, b`, `1` elsewhere. -/
def faceI (a b : Fin r) : Fin r → ℤ := fun i => if i = a ∨ i = b then 0 else 1

/-- The face embedding `ℕ² → ℕ^r`. -/
noncomputable def ι2 (a b : Fin r) : Fin 2 → (Fin r →₀ ℕ) := ![eb a, eb b]

def sel2 (a b : Fin r) : Fin 2 → Fin r := ![a, b]

noncomputable def proj2 (a b : Fin r) (x : Fin r →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![x a, x b]

def InFace (a b : Fin r) (x : Fin r →₀ ℕ) : Prop := ∀ i, i ≠ a → i ≠ b → x i = 0

lemma ι2_ne (a b : Fin r) : ∀ i, ι2 a b i ≠ 0 := by
  intro i; fin_cases i <;> simp [ι2, eb]

@[simp] lemma proj2_zero (a b : Fin r) (x : Fin r →₀ ℕ) : proj2 a b x 0 = x a := by simp [proj2]
@[simp] lemma proj2_one (a b : Fin r) (x : Fin r →₀ ℕ) : proj2 a b x 1 = x b := by simp [proj2]

lemma zval_faceI (a b : Fin r) (x : Fin r →₀ ℕ) : 0 ≤ zval (faceI a b) x := by
  simp only [zval, faceI]
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp

lemma zval_faceI_eq_zero {a b : Fin r} {x : Fin r →₀ ℕ} : zval (faceI a b) x = 0 ↔ InFace a b x := by
  constructor
  · intro h i hia hib
    have hnn : ∀ j ∈ (univ : Finset (Fin r)), 0 ≤ x j • faceI a b j := fun j _ => by
      simp only [faceI]; split_ifs <;> simp
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h i (mem_univ i)
    simp only [faceI, if_neg (not_or.2 ⟨hia, hib⟩), nsmul_eq_mul, mul_one] at this
    exact_mod_cast this
  · intro h
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [faceI]
    split_ifs with hi
    · simp
    · push_neg at hi; rw [h i hi.1 hi.2]; simp

lemma pushE_ι2_apply {a b : Fin r} (hab : a ≠ b) (x : Fin 2 →₀ ℕ) (i : Fin r) :
    pushE (ι2 a b) x i = if i = a then x 0 else if i = b then x 1 else 0 := by
  rw [pushE_apply, Fin.sum_univ_two]
  simp only [ι2, Matrix.cons_val_zero, Matrix.cons_val_one, Finsupp.add_apply, Finsupp.smul_apply, eb,
    Finsupp.single_apply, smul_eq_mul]
  by_cases hia : i = a
  · subst hia; simp [hab, Ne.symm hab]
  · by_cases hib : i = b
    · subst hib; simp [hab, Ne.symm hab, hia, Ne.symm hia]
    · simp [Ne.symm hia, Ne.symm hib, hia, hib]

lemma inFace_pushE {a b : Fin r} (hab : a ≠ b) (x : Fin 2 →₀ ℕ) : InFace a b (pushE (ι2 a b) x) :=
  fun i hia hib => by rw [pushE_ι2_apply hab, if_neg hia, if_neg hib]

lemma pushE_proj2 {a b : Fin r} (hab : a ≠ b) {x : Fin r →₀ ℕ} (hx : InFace a b x) :
    pushE (ι2 a b) (proj2 a b x) = x := by
  ext i
  rw [pushE_ι2_apply hab]
  by_cases hia : i = a
  · subst hia; simp
  · by_cases hib : i = b
    · subst hib; simp [hia]
    · simp [hia, hib, hx i hia hib]

lemma proj2_pushE {a b : Fin r} (hab : a ≠ b) (x : Fin 2 →₀ ℕ) : proj2 a b (pushE (ι2 a b) x) = x := by
  ext i
  fin_cases i
  · simp [pushE_ι2_apply hab]
  · simp [pushE_ι2_apply hab, Ne.symm hab]

lemma proj2_smul (a b : Fin r) (t : ℕ) (x : Fin r →₀ ℕ) : proj2 a b (t • x) = t • proj2 a b x := by
  ext i; fin_cases i <;> simp

lemma pushE_ι2_eq {a b : Fin r} (hab : a ≠ b) (x : Fin 2 →₀ ℕ) (i : Fin r) :
    pushE (ι2 a b) x i = (if i = a ∨ i = b then 1 else 0) * x (if i = a then 0 else 1) := by
  rw [pushE_ι2_apply hab]
  by_cases hia : i = a
  · simp [hia]
  · by_cases hib : i = b
    · subst hib; simp [hia, Ne.symm hab]
    · simp [hia, hib]

lemma par_pushE_ι2 {a b : Fin r} (hab : a ≠ b) {x u : Fin 2 →₀ ℕ} (h : Par x u) :
    Par (pushE (ι2 a b) x) (pushE (ι2 a b) u) := by
  intro i j
  rw [pushE_ι2_eq hab, pushE_ι2_eq hab, pushE_ι2_eq hab, pushE_ι2_eq hab]
  push_cast
  linear_combination ((if i = a ∨ i = b then (1 : ℤ) else 0) * (if j = a ∨ j = b then (1 : ℤ) else 0)) *
    h (if i = a then 0 else 1) (if j = a then 0 else 1)

lemma prim_proj2 {a b : Fin r} (hab : a ≠ b) {w : Fin r →₀ ℕ} (hw : IsPrim w) (hwF : InFace a b w) :
    IsPrim (proj2 a b w) := by
  refine ⟨fun h => hw.1 ?_, fun u hu hpar => ?_⟩
  · rw [← pushE_proj2 hab hwF, h, map_zero]
  · have hU0 : pushE (ι2 a b) u ≠ 0 := fun h => hu ((pushE_eq_zero_iff (ι2_ne a b) u).1 h)
    have hP := par_pushE_ι2 hab hpar
    rw [pushE_proj2 hab hwF] at hP
    obtain ⟨t, ht⟩ := hw.2 _ hU0 hP
    refine ⟨t, ?_⟩
    have := congrArg (proj2 a b) ht
    rwa [proj2_pushE hab, proj2_smul] at this

lemma zval_eb' {Γ : Type*} [AddCommGroup Γ] (z : Fin r → Γ) (a : Fin r) : zval z (eb a) = z a := by
  classical
  simp [zval, eb, Finsupp.single_apply]

lemma genZ_pull2 {a b : Fin r} (hab : a ≠ b) {w : Fin r →₀ ℕ} (hwF : InFace a b w) {y : Fin r → ℝ}
    (hy : GenZ y w) : GenZ (pullZ (ι2 a b) y) (proj2 a b w) := by
  classical
  intro c₂ hc₂
  set c : Fin r → ℤ := fun i => (if i = a then c₂ 0 else 0) + (if i = b then c₂ 1 else 0)
  have hzc : zvalZ y c = 0 := by
    rw [← hc₂]
    simp only [zvalZ, Fin.sum_univ_two, pullZ, ι2, Matrix.cons_val_zero, Matrix.cons_val_one, zval_eb', c]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  obtain ⟨k, m, hk, he⟩ := hy c hzc
  refine ⟨k, m, hk, funext fun i => ?_⟩
  have ha := congrFun he a
  have hb := congrFun he b
  simp only [Pi.smul_apply, smul_eq_mul, c, toL, if_pos rfl, if_neg hab, if_neg (Ne.symm hab)] at ha hb
  fin_cases i
  · simpa [toL] using ha
  · simpa [toL] using hb

variable {B : Mat r} (hB : IsSkew B)

/-- The face part of `gcsd` is the pushed-forward rank-2 `gcsd`. -/
theorem face_eq {a b : Fin r} (hab : a ≠ b) (c : Fin r → ℕ → ℕ) (N : ℕ) :
    zeroPart B (Sall r) AddClosed.sall (faceI a b) (gcsd hB c N) =
      pushU (ι2_ne a b) hB AddClosed.sall
        ⟨gcsd (isSkew_pullB (v := ι2 a b) hB) (fun i => c (sel2 a b i)) N, gcsd_mem _ _ _⟩ := by
  classical
  have hg := gcsd_mem hB c N
  have hI : ∀ x ∈ Sall r, 0 ≤ zval (faceI a b) x := fun x _ => zval_faceI a b x
  have hg0 := zeroPart_mem AddClosed.sall zero_not_mem_sall hB (faceI a b) hg
  have him0 := zero_not_mem_image (ι2_ne a b) (zero_not_mem_sall (n := 2))
  have himS : pushE (ι2 a b) '' Sall 2 ⊆ Sall r := by
    rintro _ ⟨x, hx, rfl⟩; exact fun h => hx ((pushE_eq_zero_iff (ι2_ne a b) x).1 h)
  have hpm := pushU_mem (ι2_ne a b) hB AddClosed.sall
    ⟨gcsd (isSkew_pullB (v := ι2 a b) hB) (fun i => c (sel2 a b i)) N, gcsd_mem _ _ _⟩
  refine thetaD_injective AddClosed.sall zero_not_mem_sall hB (G_mono _ _ (fun _ h => h.1) hg0)
    (G_mono _ _ himS hpm) ?_
  rw [← ThetaD_mono AddClosed.sall zero_not_mem_sall hB (addClosed_image AddClosed.sall) him0 himS hpm,
    ThetaD_pushU (ι2_ne a b) hB AddClosed.sall zero_not_mem_sall, gcsd_thetaD, posTheta, map_sum,
    Fin.sum_univ_two, pushPS_posRay (ι2_ne a b) (eb_ne_zero 0), pushPS_posRay (ι2_ne a b) (eb_ne_zero 1),
    pushE_eb, pushE_eb]
  simp only [ι2, sel2, Matrix.cons_val_zero, Matrix.cons_val_one]
  ext x
  have hab' : ∀ i, coeff x (posRay (eb i) (c i) N) ≠ 0 → x = x i • eb i := by
    intro i hi
    obtain ⟨s, _, hs⟩ := posRay_supp _ _ hi
    rw [hs]; simp [eb]
  by_cases hxF : zval (faceI a b) x = 0
  · rw [← thetaD_face AddClosed.sall zero_not_mem_sall hB (faceI a b) hI hg hxF, gcsd_thetaD, posTheta,
      map_sum, map_add, Finset.sum_eq_add a b hab]
    · intro i _ hi
      by_contra hc
      have hx := hab' i hc
      have hF := zval_faceI_eq_zero.1 hxF i hi.1 hi.2
      have : x i ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hx; rw [hx] at hc; simp [posRay_coeff_zero] at hc
      exact this hF
    · simp
    · simp
  · have h1 : coeff x (ThetaD B (Sall r) AddClosed.sall (zeroPart B (Sall r) AddClosed.sall (faceI a b)
        (gcsd hB c N))) = 0 := by
      rw [← ThetaD_mono AddClosed.sall zero_not_mem_sall hB (AddClosed.sall.zero _)
        (fun h => h.1 rfl) (fun _ h => h.1) hg0]
      by_contra hc
      by_cases hx0 : x = 0
      · subst hx0; exact hc (ThetaD_supp _ (fun h => h.1 rfl) hB hg0).2
      · exact hxF ((ThetaD_supp _ (fun h => h.1 rfl) hB hg0).1 x hx0 hc).2
    rw [h1, map_add]
    have h2 : ∀ i, (i = a ∨ i = b) → coeff x (posRay (eb i) (c i) N) = 0 := by
      intro i hi
      by_contra hc
      apply hxF
      rw [hab' i hc, zval_nsmul, zval_eb']
      simp [faceI, hi]
    rw [h2 a (Or.inl rfl), h2 b (Or.inr rfl), add_zero]

/-- **Face transfer**: positivity of a rank-2 wall gives positivity of the wall in the face. -/
theorem posMod_face {d : ℕ} {a b : Fin r} (hab : a ≠ b) (c : Fin r → ℕ → ℕ) (N : ℕ) {w : Fin r →₀ ℕ}
    (hw : IsPrim w) (hwF : InFace a b w) {y : Fin r → ℝ} (hy : GenZ y w)
    (h2 : PosMod (isSkew_pullB (v := ι2 a b) hB) d (proj2 a b w)
      (zeroPart (pullB B (ι2 a b)) (Sall 2) AddClosed.sall (pullZ (ι2 a b) y)
        (gcsd (isSkew_pullB (v := ι2 a b) hB) (fun i => c (sel2 a b i)) N))) :
    PosMod hB d w (zeroPart B (Sall r) AddClosed.sall y (gcsd hB c N)) := by
  classical
  have hB2 := isSkew_pullB (v := ι2 a b) hB
  set g₂ := gcsd hB2 (fun i => c (sel2 a b i)) N
  have hg₂ := gcsd_mem hB2 (fun i => c (sel2 a b i)) N
  have hwI : zval (faceI a b) w = 0 := zval_faceI_eq_zero.2 hwF
  have him0 := zero_not_mem_image (ι2_ne a b) (zero_not_mem_sall (n := 2))
  have himS : pushE (ι2 a b) '' Sall 2 ⊆ Sall r := by
    rintro _ ⟨x, hx, rfl⟩; exact fun h => hx ((pushE_eq_zero_iff (ι2_ne a b) x).1 h)
  rw [zeroPart_face AddClosed.sall zero_not_mem_sall hB (faceI a b) (fun x _ => zval_faceI a b x) y
    (fun x _ hx => zval_eq_zero_of_par hw.1 hwI (hy.par hx)) (gcsd_mem hB c N), face_eq hB hab,
    ← zeroPart_mono AddClosed.sall zero_not_mem_sall hB (addClosed_image AddClosed.sall) him0 himS y
      (pushU_mem _ _ _ _), zeroPart_pushU (ι2_ne a b) hB AddClosed.sall zero_not_mem_sall y ⟨g₂, hg₂⟩]
  set T := Szero (pullZ (ι2 a b) y) (Sall 2)
  have hT : AddClosed T := AddClosed.sall.zero _
  have hT0 : (0 : Fin 2 →₀ ℕ) ∉ T := fun h => h.1 rfl
  have hH : zeroPart (pullB B (ι2 a b)) (Sall 2) AddClosed.sall (pullZ (ι2 a b) y) g₂ ∈
      G (pullB B (ι2 a b)) T hT := zeroPart_mem AddClosed.sall zero_not_mem_sall hB2 _ hg₂
  rw [pushU_congr (ι2_ne a b) hB AddClosed.sall hT _ ⟨_, hH⟩ rfl]
  have hgen2 := genZ_pull2 hab hwF hy
  refine posMod_pushU_of_rays (ι2_ne a b) hB hT hT0 ?_ hw ?_ ⟨_, hH⟩ ?_
  · intro x s hs hx
    refine ⟨fun h => hx.1 (by rw [h, smul_zero]), ?_⟩
    have := hx.2
    rw [zval_nsmul] at this
    exact (smul_eq_zero.1 this).resolve_left (by omega)
  · intro x hx
    apply hy.par
    rw [← zval_pullZ]; exact hx.2
  · intro r'' hr''T hr'' _
    have hrw : r'' = proj2 a b w :=
      (prim_unique (prim_proj2 hab hw hwF) hr'' (hgen2.par hr''T.2)).symm
    have hWm : zeroPart (pullB B (ι2 a b)) (Sall 2) AddClosed.sall (pullZ (ι2 a b) y) g₂ ∈
        G (pullB B (ι2 a b)) (Sall 2) AddClosed.sall := G_mono _ _ (fun _ h => h.1) hH
    obtain ⟨c', N', hc'⟩ := eqUpTo_of_posMod hB2 hWm h2
    refine ⟨c', N', fun s _ hsd => ?_⟩
    rw [hrw]
    exact hc' _ ((tdeg_le_pushE (ι2_ne a b) _).trans (hrw ▸ hsd))

/-- `R2(d) ⇒ R'2(d)`. -/
theorem r2Pos_of_two {d : ℕ} (h : R2two d) : R2Pos d := by
  intro r B hB c N a b w hab hw hwF y hy hyw
  refine posMod_face hB hab c N hw hwF hy (h _ _ _ _ (proj2 a b w) (prim_proj2 hab hw hwF) _
    (genZ_pull2 hab hwF hy) ?_)
  rw [zval_pullZ, pushE_proj2 hab hwF, hyw]

end QuiverMutation.Positivity
