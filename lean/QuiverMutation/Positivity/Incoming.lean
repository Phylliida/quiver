import QuiverMutation.Positivity.JointZero

/-!
# Incoming walls at a joint (`docs/formalization-survey/pos/CSDPOS.md` A5)

At a critical point `z_c = z + t ω(·,v)` of the walk, the wall of `g` at the lexicographic point `lex(z_c, ω(·,w))`
(`w ≠ v` primitive in the zero set of `z_c`) agrees, modulo degree `> d`, with the wall at a *real* point
`z_c + ε ω(·,w)` that is generic on `w^⊥` (`exists_perturb`: avoid a countable set of `ε`). Hence any positivity
statement for generic real points transfers (`incoming_posMod`).
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ} {B : Mat n} (hB : IsSkew B)

lemma zvalZ_add_smul (z w : Fin n → ℝ) (t : ℝ) (c : Fin n → ℤ) :
    zvalZ (z + t • w) c = zvalZ z c + t * zvalZ w c := by
  simp only [zvalZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma zvalZ_realZ_zfun (c : Fin n → ℤ) (v : Fin n →₀ ℕ) : zvalZ (realZ (zfun B v)) c = (omZ B c v : ℝ) := by
  simp only [zvalZ, realZ, zfun, Matrix.mulVec, dotProduct, omZ, toL_apply, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma zvalZ_zt (z : Fin n → ℝ) (v : Fin n →₀ ℕ) (t : ℝ) (c : Fin n → ℤ) :
    zvalZ (zt z (zfun B v) t) c = zvalZ z c + t * (omZ B c v : ℝ) := by
  rw [zt, zvalZ_add_smul, zvalZ_realZ_zfun]

lemma GenZ.par {z : Fin n → ℝ} {w : Fin n →₀ ℕ} (hz : GenZ z w) {a : Fin n →₀ ℕ} (ha : zval z a = 0) :
    Par w a := by
  obtain ⟨k, m, hk, he⟩ := hz (toL a) (by rw [zvalZ_toL]; exact ha)
  intro i j
  have hi := congrFun he i
  have hj := congrFun he j
  simp only [Pi.smul_apply, smul_eq_mul, toL_apply] at hi hj
  have : k * ((a i : ℤ) * w j) = k * ((a j : ℤ) * w i) := by
    calc k * ((a i : ℤ) * w j) = (k * a i) * w j := by ring
      _ = m * w i * w j := by rw [hi]
      _ = (k * a j) * w i := by rw [hj]; ring
      _ = k * ((a j : ℤ) * w i) := by ring
  exact mul_left_cancel₀ hk this

include hB in
/-- Integer version of `par_of_zero`. -/
lemma inRay_of_zeroZ {z : Fin n → ℝ} {v : Fin n →₀ ℕ} (hz : GenZ z v) {t : ℝ} {c : Fin n → ℤ}
    {w : Fin n →₀ ℕ} (hc : zvalZ (zt z (zfun B v) t) c = 0) (hw : zval (zt z (zfun B v) t) w = 0)
    (hwv : om B w v ≠ 0) (hcw : omZ B c w = 0) : ∃ k m : ℤ, k ≠ 0 ∧ k • c = m • toL w := by
  obtain ⟨k, m, hk, he⟩ := hz (om B w v • c - omZ B c v • toL w) (by
    rw [zvalZ_sub_smul, zvalZ_toL]
    rw [zvalZ_zt] at hc
    rw [zval_zt, zval_zfun] at hw
    have h1 : zvalZ z c = -(t * (omZ B c v : ℝ)) := by linarith
    have h2 : zval z w = -(t * (om B w v : ℝ)) := by linarith
    rw [h1, h2]; ring)
  have h1 := congrArg (fun c' => omZ B c' w) he
  simp only [omZ_smul, omZ_sub_smul, omZ_toL, hcw, om_self B hB w, mul_zero, sub_zero, zero_sub] at h1
  rw [om_swap B hB w v] at h1
  have hm : m = 0 := by
    have : m * om B w v = 0 := by linarith [h1]
    exact (mul_eq_zero.1 this).resolve_right hwv
  subst hm
  rw [zero_smul] at he
  have he2 := (smul_eq_zero.1 he).resolve_left hk
  exact ⟨om B w v, omZ B c v, hwv, sub_eq_zero.1 he2⟩

/-- A real number in `(0, ε₀)` avoiding a countable set. -/
lemma exists_avoid {s : Set ℝ} (hs : s.Countable) {ε₀ : ℝ} (h0 : 0 < ε₀) : ∃ ε, 0 < ε ∧ ε < ε₀ ∧ ε ∉ s := by
  obtain ⟨ε, hε, hεI⟩ := (hs.dense_compl ℝ).exists_between h0
  exact ⟨ε, hεI.1, hεI.2, hε⟩


lemma sgn_add_small {x y : ℝ} (h : |y| < |x|) : SgnEq (x + y) x := by
  have hx : x ≠ 0 := by rintro rfl; simp at h; linarith [abs_nonneg y]
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [abs_of_neg hlt] at h
    have := (abs_lt.1 h)
    exact ⟨⟨fun h' => by linarith, fun h' => by linarith⟩, ⟨fun h' => by linarith, fun h' => absurd h' hx⟩⟩
  · rw [abs_of_pos hgt] at h
    have := (abs_lt.1 h)
    exact ⟨⟨fun _ => hgt, fun _ => by linarith⟩, ⟨fun h' => by linarith, fun h' => absurd h' hx⟩⟩

include hB in
/-- **A5**: positivity at generic real points transfers to the lexicographic incoming point of a joint. -/
theorem incoming_posMod {g : (OpFam n)ˣ} (hg : g ∈ G B (Sall n) AddClosed.sall) {v : Fin n →₀ ℕ}
    {z : Fin n → ℝ} (hz : GenZ z v) (hgen : ∀ a ∈ Sall n, zval z a = 0 → Par v a) {t : ℝ}
    {w : Fin n →₀ ℕ} (hw0 : w ≠ 0) (hwz : zval (zt z (zfun B v) t) w = 0) (hwv : ¬ Par v w) (d : ℕ)
    (hQ : ∀ z' : Fin n → ℝ, GenZ z' w → zval z' w = 0 →
      PosMod hB d w (zeroPart B (Sall n) AddClosed.sall z' g)) :
    PosMod hB d w (zeroPart B (Sall n) AddClosed.sall (lexZ (zt z (zfun B v) t) (zfun B w)) g) := by
  classical
  set zc := zt z (zfun B v) t with hzc
  have hW := om_ne_of_zero hB hgen hw0 hwz hwv
  set A := (lowExps n d).filter (fun a => zval zc a ≠ 0 ∧ om B a w ≠ 0) with hA
  set φ : (Fin n →₀ ℕ) → ℝ := fun a => |zval zc a| / |(om B a w : ℝ)| with hφ
  have hφpos : ∀ a ∈ A, 0 < φ a := by
    intro a ha
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ha).2
    exact div_pos (abs_pos.2 h1) (abs_pos.2 (by exact_mod_cast h2))
  set ε₀ : ℝ := if h : A.Nonempty then A.inf' h φ else 1 with hε₀def
  have hε₀ : 0 < ε₀ := by
    rw [hε₀def]; split_ifs with h
    · exact (Finset.lt_inf'_iff h).2 hφpos
    · exact one_pos
  have hε₀le : ∀ a ∈ A, ε₀ ≤ φ a := by
    intro a ha
    have h : A.Nonempty := ⟨a, ha⟩
    rw [hε₀def, dif_pos h]
    exact Finset.inf'_le _ ha
  set f : (Fin n → ℤ) → ℝ := fun c => -(zvalZ zc c) / (omZ B c w : ℝ) with hf
  obtain ⟨ε, hε, hεlt, hεf⟩ := exists_avoid (Set.countable_range f) hε₀
  set z' := zc + ε • realZ (zfun B w) with hz'
  have hgen' : GenZ z' w := by
    intro c hc
    rw [hz', zvalZ_add_smul, zvalZ_realZ_zfun] at hc
    by_cases hcw : omZ B c w = 0
    · rw [hcw, Int.cast_zero, mul_zero, add_zero] at hc
      exact inRay_of_zeroZ hB hz hc hwz hW hcw
    · exfalso
      apply hεf
      refine ⟨c, ?_⟩
      have hcw' : (omZ B c w : ℝ) ≠ 0 := by exact_mod_cast hcw
      simp only [hf]
      field_simp
      linarith
  have hz'w : zval z' w = 0 := by
    rw [hz', zval_add_smul, zval_realZ, hwz, zval_zfun, om_self B hB w]; simp
  have hpat : SamePat d z' (lexZ zc (zfun B w)) := by
    intro a _ hd
    rw [hz', zval_add_smul, zval_realZ, zval_zfun, zval_lexZ, zval_zfun]
    by_cases hza : zval zc a = 0
    · rw [hza, zero_add]
      exact (sgn_mul_pos hε rfl).trans ((sgn_int_real _).symm.trans (sgn_lex_of_eq _ rfl).symm)
    · refine SgnEq.trans ?_ (sgn_lex_of_ne _ hza).symm
      by_cases haw : om B a w = 0
      · rw [haw, Int.cast_zero, mul_zero, add_zero]; exact SgnEq.rfl' _
      · apply sgn_add_small
        have ha : a ∈ A := Finset.mem_filter.2 ⟨mem_lowExps.2 hd, hza, haw⟩
        have h1 := lt_of_lt_of_le hεlt (hε₀le a ha)
        have hawR : (0 : ℝ) < |(om B a w : ℝ)| := abs_pos.2 (by exact_mod_cast haw)
        rw [hφ, lt_div_iff₀ hawR] at h1
        rw [abs_mul, abs_of_pos hε]
        exact h1
  exact posMod_samePat hB hg hpat (hQ z' hgen' hz'w)

end QuiverMutation.Positivity
