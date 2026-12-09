import QuiverMutation.Positivity.Pent

/-!
# Walls of the rank-2 CSDs with `|b| ≤ 1`

* `posMod_basis`: walls in the coordinate directions are the data (all ranks).
* `csd2_eq`: for `B 0 1 = 1`, `gcsd (standard data) = Ψ_{e₀} Ψ_{e₁}` (`ψ`-check).
* `pent_walls`: all walls of it are positive (in every degree): the only nontrivial interior wall is
  `Ψ_{e₀+e₁}` (pentagon).
* `abel_walls`: for `B = 0` the interior walls are trivial.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

section General
variable {n : ℕ} {B : Mat n} (hB : IsSkew B)

include hB in
lemma logG_one' : logG B (1 : (OpFam n)ˣ).val = 0 := by
  rw [Units.val_one, ← expG_zero B]
  exact logG_expG hB AddClosed.sall (by simp) (fun a _ h => by simp at h)

include hB in
/-- Walls in the coordinate directions are the data. -/
lemma posMod_basis (c : Fin n → ℕ → ℕ) (N d : ℕ) (k : Fin n) {y : Fin n → ℝ} (hy : GenZ y (eb k))
    (hyk : zval y (eb k) = 0) :
    PosMod hB d (eb k) (zeroPart B (Sall n) AddClosed.sall y (gcsd hB c N)) := by
  classical
  have hg := gcsd_mem hB c N
  have hmem : zeroPart B (Sall n) AddClosed.sall y (gcsd hB c N) ∈ G B (Sall n) AddClosed.sall :=
    G_mono _ _ (fun _ h => h.1) (zeroPart_mem AddClosed.sall zero_not_mem_sall hB y hg)
  have hk : IsPrim (eb k) := by
    refine ⟨eb_ne_zero k, fun u hu hpar => ⟨u k, ?_⟩⟩
    rw [par_eb_iff] at hpar
    rw [hpar]; ext i; simp [eb, Finsupp.single_apply]
  refine posMod_of_logG hB hmem (c := c k) (N := N) ?_
  rw [logG_zeroPart_basis hB hg hyk (fun a _ ha => hy.par ha), gcsd_thetaD, posTheta, projR_sum,
    Finset.sum_eq_single k]
  · rw [projR_posRay_eb hk k (c k) N, if_pos rfl]
  · intro b _ hbk
    rw [projR_posRay_eb hk b (c b) N, if_neg]
    intro h; exact hbk (Finsupp.single_left_injective one_ne_zero h).symm
  · simp

lemma posMod_one (d : ℕ) (v : Fin n →₀ ℕ) : PosMod hB d v (1 : (OpFam n)ˣ) :=
  posMod_of_logG hB (G B _ _).one_mem (c := fun _ => 0) (N := 0) (by rw [logG_one' hB, posRay_zero])

include hB in
lemma liU_mem_of (v : Fin n →₀ ℕ) (q : ℚ) {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T)
    (hvT : ∀ t : ℕ, 1 ≤ t → t • v ∈ T) : liU hB v q ∈ G B T hT := by
  have hs : SuppIn T (q • liH v) := by
    intro a _ ha
    rw [coeff_smul] at ha
    obtain ⟨t, ht, rfl⟩ := coeff_liH_ne_zero (right_ne_zero_of_mul ha)
    exact hvT t (Nat.pos_of_ne_zero ht)
  have : liU hB v q = expU hB hT (liH_smul_coeff_zero v q) hs := Units.ext rfl
  rw [this]; exact expU_mem _ _ _ _

lemma logG_liU (v : Fin n →₀ ℕ) (q : ℚ) : logG B (liU hB v q).val = q • liH v :=
  logG_expG hB AddClosed.sall (liH_smul_coeff_zero v q) (fun a ha _ => ha)

/-- Standard single datum `t = 1`. -/
def delta1 : ℕ → ℕ := fun s => if s = 1 then 1 else 0

lemma posRay_delta1 (v : Fin n →₀ ℕ) : posRay v delta1 1 = liH v := by
  simp [posRay, delta1]

end General

/-! ### Rank 2 with `B 0 1 = 1` -/

section Rank2
variable {B : Mat 2} (hB : IsSkew B) (h01 : B 0 1 = 1)

include hB h01 in
lemma om2 (a b : Fin 2 →₀ ℕ) : om B a b = (a 0 : ℤ) * b 1 - a 1 * b 0 := by
  obtain ⟨b00, b11, b10⟩ := B_vals hB h01
  simp [om, Fin.sum_univ_two, b00, b11, b10, h01]
  ring

lemma prim_e01 : IsPrim (eb 0 + eb 1 : Fin 2 →₀ ℕ) := by
  refine ⟨fun h => by have := congrArg (fun x => x 0) h; simp [eb] at this, fun u hu hpar => ⟨u 0, ?_⟩⟩
  have h := hpar 0 1
  simp [eb, Finsupp.single_apply] at h
  ext i; fin_cases i
  · simp [eb]
  · simp [eb]; exact_mod_cast h.symm

lemma interior_of_prim {w : Fin 2 →₀ ℕ} (hw : IsPrim w) (h0 : w ≠ eb 0) (h1 : w ≠ eb 1) :
    w 0 ≠ 0 ∧ w 1 ≠ 0 := by
  constructor
  · intro hw0
    apply h1; apply hw.eq_eb
    intro i j; fin_cases i <;> fin_cases j <;> simp [eb, hw0]
  · intro hw1
    apply h0; apply hw.eq_eb
    intro i j; fin_cases i <;> fin_cases j <;> simp [eb, hw1]

include hB h01 in
/-- `ψ`-check: the CSD is `Ψ_{e₀} Ψ_{e₁}`. -/
theorem csd2_eq : gcsd hB (fun _ => delta1) 1 = liU hB (eb 0) 1 * liU hB (eb 1) 1 := by
  classical
  have m0 := liU_mem hB (eb 0) 1
  have m1 := liU_mem hB (eb 1) 1
  have hx := (G B _ _).mul_mem m0 m1
  refine thetaD_injective AddClosed.sall zero_not_mem_sall hB (gcsd_mem hB _ 1) hx ?_
  rw [gcsd_thetaD, posTheta, Fin.sum_univ_two, posRay_delta1, posRay_delta1]
  -- the zero parts at `zfun B w`
  have hZ : ∀ w : Fin 2 →₀ ℕ, IsPrim w →
      psiR B (Sall 2) AddClosed.sall w (liU hB (eb 0) 1 * liU hB (eb 1) 1) =
        zeroPart B (Sall 2) AddClosed.sall (zfun B w) (liU hB (eb 0) 1 * liU hB (eb 1) 1) := by
    intro w hw
    rw [← zeroPart_ray_eq_psiR hB AddClosed.sall zero_not_mem_sall hw.1 hx (z := (0 : Fin 2 → ℤ))
      (by simp [zval]) (fun a ha _ => ?_)]
    · exact zeroPart_self (AddClosed.sall.zero _) (zero_not_mem_Szero zero_not_mem_sall _)
        (AddClosed.sall.zero _) (0 : Fin 2 → ℤ) (fun a ha => ⟨ha, by simp [zval]⟩)
        (zeroPart_mem AddClosed.sall zero_not_mem_sall hB _ hx)
    · have h := ha.2
      rw [zval_zfun, om2 hB h01] at h
      intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  have hT : ∀ w : Fin 2 →₀ ℕ, IsPrim w → ∀ a, a ≠ 0 → Par w a →
      coeff a (ThetaD B (Sall 2) AddClosed.sall (liU hB (eb 0) 1 * liU hB (eb 1) 1)) =
        coeff a (logG B (zeroPart B (Sall 2) AddClosed.sall (zfun B w)
          (liU hB (eb 0) 1 * liU hB (eb 1) 1)).val) := by
    intro w hw a ha0 hpar
    rw [← hZ w hw, ← thetaR, thetaR_eq_projR hB AddClosed.sall zero_not_mem_sall hw hx, coeff_projR,
      if_pos ⟨ha0, hpar⟩]
  ext a
  by_cases ha0 : a = 0
  · subst ha0; rw [coeff_ThetaD, if_pos rfl, map_add, liH_coeff_zero, liH_coeff_zero, add_zero]
  obtain ⟨w, hw, s, hs⟩ := exists_prim ha0
  have hpar : Par w a := hs ▸ par_smul w s
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact ha0 hs
  rw [hT w hw a ha0 hpar]
  have mz : ∀ (z : Fin 2 → ℤ), ∀ i : Fin 2, (∀ t : ℕ, 1 ≤ t → zval z (t • eb i) = 0) →
      liU hB (eb i) 1 ∈ G B (Szero z (Sall 2)) (AddClosed.sall.zero z) := fun z i h =>
    liU_mem_of hB _ _ _ fun t ht => ⟨by simp [Sall, eb]; omega, h t ht⟩
  have mp : ∀ (z : Fin 2 → ℤ), ∀ i : Fin 2, (∀ t : ℕ, 1 ≤ t → 0 < zval z (t • eb i)) →
      liU hB (eb i) 1 ∈ G B (Spos z (Sall 2)) (AddClosed.sall.pos z) := fun z i h =>
    liU_mem_of hB _ _ _ fun t ht => ⟨by simp [Sall, eb]; omega, h t ht⟩
  have mn : ∀ (z : Fin 2 → ℤ), ∀ i : Fin 2, (∀ t : ℕ, 1 ≤ t → zval z (t • eb i) < 0) →
      liU hB (eb i) 1 ∈ G B (Sneg z (Sall 2)) (AddClosed.sall.neg z) := fun z i h =>
    liU_mem_of hB _ _ _ fun t ht => ⟨by simp [Sall, eb]; omega, h t ht⟩
  have zf : ∀ (u : Fin 2 →₀ ℕ) (t : ℕ) (i : Fin 2), zval (zfun B u) (t • eb i) = t * om B (eb i) u := by
    intro u t i; rw [zval_nsmul, zval_zfun, nsmul_eq_mul]
  have ev : ∀ (u : Fin 2 →₀ ℕ) (t : ℕ), zval (zfun B u) (t • eb 0) = t * u 1 ∧
      zval (zfun B u) (t • eb 1) = -(t * u 0) := by
    intro u t
    rw [zf, zf, om2 hB h01, om2 hB h01]
    simp [eb]
  by_cases hw0 : w = eb 0
  · subst hw0
    have hz := zeroPart_eq (B := B) AddClosed.sall zero_not_mem_sall (zfun B (eb 0))
      (x := liU hB (eb 0) 1) (g := liU hB (eb 0) 1 * liU hB (eb 1) 1)
      ⟨mz _ 0 (fun t _ => by rw [(ev _ t).1]; simp [eb]), 1, (G B _ _).one_mem, liU hB (eb 1) 1,
        mn _ 1 (fun t ht => by rw [(ev _ t).2]; simp [eb]; omega), by simp⟩
    rw [hz, logG_liU, one_smul, map_add, coeff_liH_of_not (v := eb 1) (fun t ht h => by
      have := congrArg (fun x => x 0) (hs.symm.trans h); simp [eb] at this; omega), add_zero]
  by_cases hw1 : w = eb 1
  · subst hw1
    have hz := zeroPart_eq (B := B) AddClosed.sall zero_not_mem_sall (zfun B (eb 1))
      (x := liU hB (eb 1) 1) (g := liU hB (eb 0) 1 * liU hB (eb 1) 1)
      ⟨mz _ 1 (fun t _ => by rw [(ev _ t).2]; simp [eb]), liU hB (eb 0) 1,
        mp _ 0 (fun t ht => by rw [(ev _ t).1]; simp [eb]; omega), 1, (G B _ _).one_mem, by simp⟩
    rw [hz, logG_liU, one_smul, map_add, coeff_liH_of_not (v := eb 0) (fun t ht h => by
      have := congrArg (fun x => x 1) (hs.symm.trans h); simp [eb] at this; omega), zero_add]
  · obtain ⟨hw0', hw1'⟩ := interior_of_prim hw hw0 hw1
    have p0 : (0 : ℤ) < w 0 := by exact_mod_cast Nat.pos_of_ne_zero hw0'
    have p1 : (0 : ℤ) < w 1 := by exact_mod_cast Nat.pos_of_ne_zero hw1'
    have hz := zeroPart_eq (B := B) AddClosed.sall zero_not_mem_sall (zfun B w)
      (x := 1) (g := liU hB (eb 0) 1 * liU hB (eb 1) 1)
      ⟨(G B _ _).one_mem, liU hB (eb 0) 1, mp _ 0 (fun t ht => by
        rw [(ev _ t).1]; exact mul_pos (by exact_mod_cast ht) p1), liU hB (eb 1) 1, mn _ 1 (fun t ht => by
        rw [(ev _ t).2]; exact neg_neg_of_pos (mul_pos (by exact_mod_cast ht) p0)), by simp⟩
    rw [hz, logG_one' hB, map_zero, map_add, coeff_liH_of_not (v := eb 0) (fun t ht h => ?_),
      coeff_liH_of_not (v := eb 1) (fun t ht h => ?_), add_zero]
    · have e1 := congrArg (fun x => x 0) (hs.symm.trans h)
      have e2 : s * w 0 = 0 := by simpa [eb] using e1
      rcases Nat.mul_eq_zero.1 e2 with h' | h'
      · exact hs0 h'
      · exact hw0' h'
    · have e1 := congrArg (fun x => x 1) (hs.symm.trans h)
      have e2 : s * w 1 = 0 := by simpa [eb] using e1
      rcases Nat.mul_eq_zero.1 e2 with h' | h'
      · exact hs0 h'
      · exact hw1' h'

lemma zval2 (y : Fin 2 → ℝ) (a : Fin 2 →₀ ℕ) : zval y a = (a 0 : ℝ) * y 0 + (a 1 : ℝ) * y 1 := by
  simp [zval, Fin.sum_univ_two, nsmul_eq_mul]

lemma eb_ne_eb01 (i : Fin 2) : (eb i : Fin 2 →₀ ℕ) ≠ 0 := eb_ne_zero i

include hB h01 in
/-- **Walls of the `A₂` CSD** (all degrees). -/
theorem pent_walls (d : ℕ) {w : Fin 2 →₀ ℕ} (hw : IsPrim w) {y : Fin 2 → ℝ} (hy : GenZ y w)
    (hyw : zval y w = 0) :
    PosMod hB d w (zeroPart B (Sall 2) AddClosed.sall y (gcsd hB (fun _ => delta1) 1)) := by
  classical
  by_cases hw0 : w = eb 0
  · subst hw0; exact posMod_basis hB _ _ d 0 hy hyw
  by_cases hw1 : w = eb 1
  · subst hw1; exact posMod_basis hB _ _ d 1 hy hyw
  obtain ⟨hw0', hw1'⟩ := interior_of_prim hw hw0 hw1
  have p0 : (0 : ℝ) < w 0 := by exact_mod_cast Nat.pos_of_ne_zero hw0'
  have p1 : (0 : ℝ) < w 1 := by exact_mod_cast Nat.pos_of_ne_zero hw1'
  have hy0 : y 0 ≠ 0 := fun h => hw0 (hw.eq_eb (hy.par (by rw [zval_eb']; exact h)))
  have hy1 : y 1 ≠ 0 := fun h => hw1 (hw.eq_eb (hy.par (by rw [zval_eb']; exact h)))
  have hrel := hyw
  rw [zval2] at hrel
  have zt : ∀ (v : Fin 2 →₀ ℕ) (t : ℕ), zval y (t • v) = t * zval y v := fun v t => by
    rw [zval_nsmul, nsmul_eq_mul]
  have ne : ∀ (v : Fin 2 →₀ ℕ), v ≠ 0 → ∀ t : ℕ, 1 ≤ t → t • v ∈ Sall 2 := fun v hv t ht h => by
    rw [smul_eq_zero] at h; exact h.elim (fun h' => by omega) hv
  have he01 : (eb 0 + eb 1 : Fin 2 →₀ ℕ) ≠ 0 := prim_e01.1
  have ze01 : zval y (eb 0 + eb 1) = y 0 + y 1 := by rw [zval_add, zval_eb', zval_eb']
  have mP : ∀ v : Fin 2 →₀ ℕ, v ≠ 0 → 0 < zval y v →
      liU hB v 1 ∈ G B (Spos y (Sall 2)) (AddClosed.sall.pos y) := fun v hv h =>
    liU_mem_of hB _ _ _ fun t ht => ⟨ne v hv t ht, by rw [zt]; exact mul_pos (by exact_mod_cast ht) h⟩
  have mN : ∀ v : Fin 2 →₀ ℕ, v ≠ 0 → zval y v < 0 →
      liU hB v 1 ∈ G B (Sneg y (Sall 2)) (AddClosed.sall.neg y) := fun v hv h =>
    liU_mem_of hB _ _ _ fun t ht => ⟨ne v hv t ht, by
      rw [zt]; exact mul_neg_of_pos_of_neg (by exact_mod_cast ht) h⟩
  have one_case : ∀ {gp gm : (OpFam 2)ˣ}, gp ∈ G B (Spos y (Sall 2)) (AddClosed.sall.pos y) →
      gm ∈ G B (Sneg y (Sall 2)) (AddClosed.sall.neg y) →
      PosMod hB d w (zeroPart B (Sall 2) AddClosed.sall y (gp * gm)) := by
    intro gp gm hp hm
    rw [zeroPart_eq AddClosed.sall zero_not_mem_sall y ⟨(G B _ _).one_mem, gp, hp, gm, hm, by simp⟩]
    exact posMod_one hB d w
  rw [csd2_eq hB h01]
  rcases lt_or_gt_of_ne hy0 with h0 | h0
  · have h1 : 0 < y 1 := by nlinarith
    rw [pentagon hB h01]
    rcases lt_trichotomy (y 0 + y 1) 0 with hs | hs | hs
    · rw [mul_assoc]
      exact one_case (mP _ (eb_ne_zero 1) (by rw [zval_eb']; exact h1))
        ((G B _ _).mul_mem (mN _ he01 (by rw [ze01]; exact hs)) (mN _ (eb_ne_zero 0) (by rw [zval_eb']; exact h0)))
    · have hw01 : w = eb 0 + eb 1 := prim_unique hw prim_e01 (hy.par (by rw [ze01]; exact hs))
      have hz := zeroPart_eq (B := B) AddClosed.sall zero_not_mem_sall y (x := liU hB (eb 0 + eb 1) 1)
        (g := liU hB (eb 1) 1 * liU hB (eb 0 + eb 1) 1 * liU hB (eb 0) 1)
        ⟨liU_mem_of hB _ _ _ fun t ht => ⟨ne _ he01 t ht, by rw [zt, ze01, hs, mul_zero]⟩,
          liU hB (eb 1) 1, mP _ (eb_ne_zero 1) (by rw [zval_eb']; exact h1),
          liU hB (eb 0) 1, mN _ (eb_ne_zero 0) (by rw [zval_eb']; exact h0), rfl⟩
      rw [hz, hw01]
      refine posMod_of_logG hB (liU_mem hB _ 1) (c := delta1) (N := 1) ?_
      rw [logG_liU, one_smul, posRay_delta1]
    · exact one_case ((G B _ _).mul_mem (mP _ (eb_ne_zero 1) (by rw [zval_eb']; exact h1))
        (mP _ he01 (by rw [ze01]; exact hs))) (mN _ (eb_ne_zero 0) (by rw [zval_eb']; exact h0))
  · have h1 : y 1 < 0 := by nlinarith
    exact one_case (mP _ (eb_ne_zero 0) (by rw [zval_eb']; exact h0))
      (mN _ (eb_ne_zero 1) (by rw [zval_eb']; exact h1))

end Rank2

end QuiverMutation.Positivity
