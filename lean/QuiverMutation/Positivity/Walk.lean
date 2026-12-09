import QuiverMutation.Positivity.Wall

/-!
# The joint walk (`docs/formalization-survey/pos/CSDPOS.md` §B, §C)

For `z : Fin n → ℝ` generic on `v^⊥` and `p = ω(·, v)` the walk `w_t = lex(z + t p, p)` reduces the positivity of
`W(z) = g_0^z` to the positivity of the incoming wall `ψ_v(g)` and a *joint step* at each critical value `t_c > 0`:
`PosMod (J_0^{p}) → PosMod (J_0^{-p})` for `J = g_0^{z + t_c p}` (`walk_posMod`).
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ} {B : Mat n} (hB : IsSkew B)

/-- `p` as a real functional. -/
def realZ (p : Fin n → ℤ) : Fin n → ℝ := fun i => (p i : ℝ)

lemma zval_realZ (p : Fin n → ℤ) (a : Fin n →₀ ℕ) : zval (realZ p) a = ((zval p a : ℤ) : ℝ) := by
  simp [zval, realZ, nsmul_eq_mul]

lemma zval_add_smul (z w : Fin n → ℝ) (t : ℝ) (a : Fin n →₀ ℕ) :
    zval (z + t • w) a = zval z a + t * zval w a := by
  simp only [zval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The point `z + t p` of the walk. -/
noncomputable def zt (z : Fin n → ℝ) (p : Fin n → ℤ) (t : ℝ) : Fin n → ℝ := z + t • realZ p

lemma zval_zt (z : Fin n → ℝ) (p : Fin n → ℤ) (t : ℝ) (a : Fin n →₀ ℕ) :
    zval (zt z p t) a = zval z a + t * ((zval p a : ℤ) : ℝ) := by
  rw [zt, zval_add_smul, zval_realZ]

/-- The critical values of the walk below degree `d`. -/
noncomputable def crit (z : Fin n → ℝ) (p : Fin n → ℤ) (d : ℕ) : Finset ℝ :=
  ((lowExps n d).filter fun a => zval p a ≠ 0).image fun a => -(zval z a) / ((zval p a : ℤ) : ℝ)

lemma mem_crit {z : Fin n → ℝ} {p : Fin n → ℤ} {d : ℕ} {a : Fin n →₀ ℕ} (ha : tdeg a ≤ d)
    (hp : zval p a ≠ 0) : -(zval z a) / ((zval p a : ℤ) : ℝ) ∈ crit z p d :=
  Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨mem_lowExps.2 ha, hp⟩, rfl⟩

lemma lin_eq {x y s : ℝ} (hy : y ≠ 0) : x + s * y = y * (s - (-x / y)) := by
  field_simp; ring

/-- Same lexicographic sign: a convenient sufficient condition. -/
lemma lex_sign_of {x x' : ℝ} {y y' : ℤ}
    (h1 : 0 < x ↔ 0 < x') (h2 : x = 0 ↔ x' = 0) (h3 : x = 0 → (0 < y ↔ 0 < y') ∧ (y = 0 ↔ y' = 0)) :
    ((0 : ℝ ×ₗ ℤ) < toLex (x, y) ↔ (0 : ℝ ×ₗ ℤ) < toLex (x', y')) ∧
      (toLex (x, y) = (0 : ℝ ×ₗ ℤ) ↔ toLex (x', y') = (0 : ℝ ×ₗ ℤ)) := by
  rw [lex_pos_iff, lex_pos_iff, lex_zero_iff, lex_zero_iff]
  by_cases hx : x = 0
  · have hx' := h2.1 hx
    obtain ⟨h4, h5⟩ := h3 hx
    simp only [hx, hx', lt_irrefl, false_or, true_and, h4, h5]
  · have hx' : x' ≠ 0 := fun h => hx (h2.2 h)
    refine ⟨⟨fun h => Or.inl (h1.1 (h.resolve_right fun h' => hx h'.1)),
      fun h => Or.inl (h1.2 (h.resolve_right fun h' => hx' h'.1))⟩,
      ⟨fun h => absurd h.1 hx, fun h => absurd h.1 hx'⟩⟩


/-! ### Sign equivalence -/

/-- `u` and `u'` have the same sign. -/
def SgnEq {Γ Γ' : Type*} [AddCommGroup Γ] [LinearOrder Γ] [AddCommGroup Γ'] [LinearOrder Γ'] (u : Γ) (u' : Γ') :
    Prop := (0 < u ↔ 0 < u') ∧ (u = 0 ↔ u' = 0)

section Sgn
variable {Γ Γ' Γ'' : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [AddCommGroup Γ''] [LinearOrder Γ'']
  [IsOrderedAddMonoid Γ'']

lemma SgnEq.symm {u : Γ} {u' : Γ'} (h : SgnEq u u') : SgnEq u' u := ⟨h.1.symm, h.2.symm⟩
lemma SgnEq.trans {u : Γ} {u' : Γ'} {u'' : Γ''} (h : SgnEq u u') (h' : SgnEq u' u'') : SgnEq u u'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩
lemma SgnEq.rfl' (u : Γ) : SgnEq u u := ⟨Iff.rfl, Iff.rfl⟩
lemma sgnEq_zero : SgnEq (0 : Γ) (0 : Γ') := ⟨by simp, by simp⟩

lemma sgn_lex_of_ne {x : Γ} (y : Γ') (hx : x ≠ 0) : SgnEq (toLex (x, y)) x := by
  refine ⟨?_, ?_⟩
  · rw [lex_pos_iff]; exact ⟨fun h => h.resolve_right fun h' => hx h'.1, Or.inl⟩
  · rw [lex_zero_iff]; exact ⟨fun h => h.1, fun h => absurd h hx⟩

lemma sgn_lex_of_eq {x : Γ} (y : Γ') (hx : x = 0) : SgnEq (toLex (x, y)) y := by
  refine ⟨?_, ?_⟩
  · rw [lex_pos_iff]
    exact ⟨fun h => h.elim (fun h' => absurd hx h'.ne') fun h' => h'.2, fun h => Or.inr ⟨hx, h⟩⟩
  · rw [lex_zero_iff]; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

end Sgn

lemma sgn_int_real (y : ℤ) : SgnEq y (y : ℝ) := ⟨by simp, by simp⟩

lemma sgn_mul_pos {x y r : ℝ} (hr : 0 < r) (h : x = r * y) : SgnEq x y := by
  subst h
  exact ⟨⟨fun h => pos_of_mul_pos_right h hr.le, fun h => mul_pos hr h⟩,
    ⟨fun h => (mul_eq_zero.1 h).resolve_left hr.ne', fun h => by rw [h, mul_zero]⟩⟩

lemma sgn_mul_neg {x y r : ℝ} (hr : r < 0) (h : x = r * y) : SgnEq x (-y) := by
  refine sgn_mul_pos (r := -r) (by linarith) ?_
  rw [h]; ring

lemma sgn_neg_int (y : ℤ) : SgnEq (-y) (-(y : ℝ)) := by
  refine ⟨?_, ?_⟩ <;> simp


/-! ### The walk -/

/-- `z₁`, `z₂` have the same sign on every `a ∈ ℕⁿ∖0` of degree `≤ d`. -/
def SamePat {Γ Γ' : Type*} [AddCommGroup Γ] [LinearOrder Γ] [AddCommGroup Γ'] [LinearOrder Γ'] (d : ℕ)
    (z₁ : Fin n → Γ) (z₂ : Fin n → Γ') : Prop :=
  ∀ a ∈ Sall n, tdeg a ≤ d → SgnEq (zval z₁ a) (zval z₂ a)

variable {g : (OpFam n)ˣ}

include hB in
lemma posMod_samePat {Γ Γ' : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] (hg : g ∈ G B (Sall n) AddClosed.sall)
    {d : ℕ} {v : Fin n →₀ ℕ} {z₁ : Fin n → Γ} {z₂ : Fin n → Γ'} (h : SamePat d z₁ z₂)
    (hP : PosMod hB d v (zeroPart B (Sall n) AddClosed.sall z₁ g)) :
    PosMod hB d v (zeroPart B (Sall n) AddClosed.sall z₂ g) :=
  hP.congr hB (zeroPart_signPat AddClosed.sall zero_not_mem_sall hB hg z₁ z₂ d
    (fun a ha hd => (h a ha hd).1) (fun a ha hd => (h a ha hd).2))

lemma zval_neg_int (p : Fin n → ℤ) (a : Fin n →₀ ℕ) : zval (-p) a = -zval p a := by
  simp [zval, Finset.sum_neg_distrib]

lemma first_eq {x y s : ℝ} (hy : y ≠ 0) : x + s * y = (s - (-x / y)) * y := by
  rw [lin_eq hy]; ring

include hB in
/-- **The walk**: positivity of `W(z)` from the incoming wall and the joint steps (CSDPOS §C). -/
theorem walk_posMod {v : Fin n →₀ ℕ} (hv : IsPrim v) (hg : g ∈ G B (Sall n) AddClosed.sall)
    {z : Fin n → ℝ} (hzv : zval z v = 0) (hgen : ∀ a ∈ Sall n, zval z a = 0 → Par v a) (d : ℕ)
    (hbase : PosMod hB d v (psiR B (Sall n) AddClosed.sall v g))
    (hjoint : ∀ t : ℝ, 0 < t →
      PosMod hB d v (zeroPart B (Sall n) AddClosed.sall (lexZ (zt z (zfun B v) t) (zfun B v)) g) →
      PosMod hB d v (zeroPart B (Sall n) AddClosed.sall (lexZ (zt z (zfun B v) t) (-(zfun B v))) g)) :
    PosMod hB d v (zeroPart B (Sall n) AddClosed.sall z g) := by
  set p := zfun B v with hp
  have hpar0 : ∀ a, Par v a → zval p a = 0 := fun a ha => by
    rw [hp, zval_zfun]; exact om_self_par hB hv.1 ha
  have main : ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → ((crit z p d).filter (t < ·)).card = k →
      PosMod hB d v (zeroPart B (Sall n) AddClosed.sall (lexZ (zt z p t) p) g) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t ht hk
      by_cases hk0 : (crit z p d).filter (t < ·) = ∅
      · -- no critical value above `t`: the incoming wall
        have hpat : SamePat d (lexZ p z) (lexZ (zt z p t) p) := by
          intro a _ hd
          rw [zval_lexZ, zval_lexZ, zval_zt]
          by_cases hpa : zval p a = 0
          · rw [hpa]
            simp only [Int.cast_zero, mul_zero, add_zero]
            by_cases hza : zval z a = 0
            · refine (sgn_lex_of_eq _ rfl).trans ?_
              rw [hza]
              exact (sgnEq_zero (Γ := ℝ) (Γ' := ℤ)).trans (sgn_lex_of_eq (0 : ℤ) rfl).symm
            · exact (sgn_lex_of_eq _ rfl).trans (sgn_lex_of_ne _ hza).symm
          · have hy : ((zval p a : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hpa
            have hc := mem_crit (z := z) hd hpa
            have hct : -(zval z a) / ((zval p a : ℤ) : ℝ) ≤ t := by
              by_contra hlt
              push_neg at hlt
              have : -(zval z a) / ((zval p a : ℤ) : ℝ) ∈ (crit z p d).filter (t < ·) :=
                Finset.mem_filter.2 ⟨hc, hlt⟩
              rw [hk0] at this; exact Finset.notMem_empty _ this
            refine (sgn_lex_of_ne _ hpa).trans ((sgn_int_real _).trans ?_)
            rcases hct.lt_or_eq with hlt | heq
            · refine (sgn_mul_pos (sub_pos.2 hlt) (first_eq hy)).symm.trans ?_
              exact (sgn_lex_of_ne _ (by rw [first_eq hy]; exact mul_ne_zero (sub_pos.2 hlt).ne' hy)).symm
            · have h0 : zval z a + t * ((zval p a : ℤ) : ℝ) = 0 := by rw [first_eq hy, heq, sub_self, zero_mul]
              exact (sgn_int_real _).symm.trans (sgn_lex_of_eq _ h0).symm
        refine posMod_samePat hB hg hpat ?_
        rw [zeroPart_lexZ AddClosed.sall zero_not_mem_sall hB p z hg,
          zeroPart_ray_eq_psiR hB AddClosed.sall zero_not_mem_sall hv.1 hg hzv (fun a ha h => hgen a ha.1 h)]
        exact hbase
      · have hne := Finset.nonempty_iff_ne_empty.2 hk0
        set tc := ((crit z p d).filter (t < ·)).min' hne
        have htc : tc ∈ (crit z p d).filter (t < ·) := Finset.min'_mem _ _
        have htc1 : t < tc := (Finset.mem_filter.1 htc).2
        have hmin : ∀ c ∈ crit z p d, t < c → tc ≤ c := fun c hc htc' =>
          Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hc, htc'⟩)
        have hcard : ((crit z p d).filter (tc < ·)).card < k := by
          rw [← hk]
          apply Finset.card_lt_card
          refine ⟨fun c hc => ?_, fun hsub => ?_⟩
          · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hc).1, lt_trans htc1 (Finset.mem_filter.1 hc).2⟩
          · exact lt_irrefl _ (Finset.mem_filter.1 (hsub htc)).2
        have hJ := hjoint tc (by linarith) (ih _ hcard tc (by linarith) rfl)
        refine posMod_samePat hB hg ?_ hJ
        intro a _ hd
        rw [zval_lexZ, zval_lexZ, zval_zt, zval_zt, zval_neg_int]
        by_cases hpa : zval p a = 0
        · rw [hpa]
          simp only [Int.cast_zero, mul_zero, add_zero, neg_zero]
          exact SgnEq.rfl' _
        · have hy : ((zval p a : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hpa
          set c := -(zval z a) / ((zval p a : ℤ) : ℝ) with hcdef
          have hc : c ∈ crit z p d := mem_crit hd hpa
          rw [first_eq hy, first_eq hy, ← hcdef]
          rcases lt_trichotomy c tc with hlt | heq | hgt
          · have hct : c ≤ t := by
              by_contra h; push_neg at h; exact absurd (hmin c hc h) (not_le.2 hlt)
            refine (sgn_lex_of_ne _ (mul_ne_zero (sub_pos.2 hlt).ne' hy)).trans
              ((sgn_mul_pos (sub_pos.2 hlt) rfl).trans ?_)
            rcases hct.lt_or_eq with hlt' | heq'
            · exact (sgn_mul_pos (sub_pos.2 hlt') rfl).symm.trans
                (sgn_lex_of_ne _ (mul_ne_zero (sub_pos.2 hlt').ne' hy)).symm
            · rw [heq', sub_self, zero_mul]
              exact (sgn_int_real _).symm.trans (sgn_lex_of_eq _ rfl).symm
          · rw [heq, sub_self, zero_mul]
            refine (sgn_lex_of_eq _ rfl).trans ((sgn_neg_int _).trans ?_)
            have hr : t - tc < 0 := by linarith
            exact (sgn_mul_neg hr rfl).symm.trans (sgn_lex_of_ne _ (mul_ne_zero hr.ne hy)).symm
          · have hr1 : tc - c < 0 := by linarith
            have hr2 : t - c < 0 := by linarith
            exact (sgn_lex_of_ne _ (mul_ne_zero hr1.ne hy)).trans ((sgn_mul_neg hr1 rfl).trans
              ((sgn_mul_neg hr2 rfl).symm.trans (sgn_lex_of_ne _ (mul_ne_zero hr2.ne hy)).symm))
  have h0 := main _ 0 le_rfl rfl
  refine posMod_samePat hB hg ?_ h0
  intro a ha _
  rw [zval_lexZ, zval_zt, zero_mul, add_zero]
  by_cases hza : zval z a = 0
  · rw [hza, hpar0 a (hgen a ha hza)]
    exact (sgn_lex_of_eq (0 : ℤ) rfl).trans (sgnEq_zero (Γ := ℤ) (Γ' := ℝ))
  · exact sgn_lex_of_ne _ hza

end QuiverMutation.Positivity
