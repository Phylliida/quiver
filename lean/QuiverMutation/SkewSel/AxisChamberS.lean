import QuiverMutation.SkewSel.ChamberS
import QuiverMutation.SkewSel.TransjectiveS

/-! # Chambers on the Perron axis of a skew-symmetrizable matrix -/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- The functional at axis value `u`. -/
noncomputable def phiUS (d : Fin n → ℤ) (sd : SpectralData B) (u : ℝ) : Fin n → ℝ :=
  u • qFS d sd - pFS d sd

lemma ev_phiUS (sd : SpectralData B) (u : ℝ) (v : Vec n) :
    ev (phiUS d sd u) v = u * ev (qFS d sd) v - ev (pFS d sd) v := by
  simp only [ev_eq_dotProduct, phiUS, sub_dotProduct, smul_dotProduct, smul_eq_mul]

lemma ev_phiUS_tclassS (h : IsSymz d B) (hup : UpperLabelled B) (sd : SpectralData B)
    (u : ℝ) (m : ℤ) (a : Fin n) : ev (phiUS d sd u) (tclassS B m a) =
      ev (qFS d sd) (tclassS B m a) * (u - tuS d sd (m, a)) := by
  rw [ev_phiUS, tuS]
  field_simp [(qFS_tclassS_pos h hup sd m a).ne']

lemma finite_tu_IccS (h : IsSymz d B) (hup : UpperLabelled B) (sd : SpectralData B) {a b : ℝ}
    (ha : 0 < a) : {x : ℤ × Fin n | a ≤ tuS d sd x ∧ tuS d sd x ≤ b}.Finite := by
  obtain ⟨lo, hlo⟩ := tlevel_ltS h hup sd ha
  obtain ⟨hi, hhi⟩ := tlevel_gtS h hup sd b
  refine ((Set.finite_Icc lo hi).prod Set.finite_univ).subset ?_
  rintro x ⟨h₁, h₂⟩
  simp only [Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true]
  exact ⟨le_of_not_gt (fun he => (not_lt_of_ge h₁) (hlo x he.le)),
    le_of_not_gt (fun he => (not_lt_of_ge h₂) (hhi x he.le))⟩

theorem exists_generic_betweenS (h : IsSymz d B) (hup : UpperLabelled B) (sd : SpectralData B)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ u, a < u ∧ u < b ∧ ∀ x, tuS d sd x ≠ u := by
  have hfin := finite_tu_IccS h hup sd (a := a) (b := b) ha
  obtain ⟨u, hu, hnot⟩ := (Set.Ioo_infinite hab).exists_notMem_finset ((hfin.image (tuS d sd)).toFinset)
  refine ⟨u, hu.1, hu.2, fun x hx => hnot ?_⟩
  rw [Set.Finite.mem_toFinset]
  exact ⟨x, ⟨by rw [hx]; exact hu.1.le, by rw [hx]; exact hu.2.le⟩, hx⟩

lemma ev_phiUS_regular (sd : SpectralData B) (hF : AxisFactsS d sd) {u : ℝ} (hu : 0 < u)
    {v : Vec n} (hv : PosRoot B v) (hp : ∀ m a, v ≠ tclassS B m a) (hn : ∀ m a, v ≠ -tclassS B m a) :
    0 < ev (phiUS d sd u) v := by
  have hs := hF.perron hv hp hn
  rw [ev_phiUS]
  exact sub_pos.2 (hs.1.trans (mul_pos hu hs.2))

lemma generic_phiUS (h : IsSymz d B) (hup : UpperLabelled B) (sd : SpectralData B)
    (hF : AxisFactsS d sd) {u : ℝ} (hu : 0 < u) (hgen : ∀ x, tuS d sd x ≠ u) : Generic B (phiUS d sd u) := by
  intro v hv
  have htc (m : ℤ) (a : Fin n) : ev (phiUS d sd u) (tclassS B m a) ≠ 0 := by
    rw [ev_phiUS_tclassS h hup]
    exact mul_ne_zero (qFS_tclassS_pos h hup sd m a).ne' (sub_ne_zero.2 (hgen (m, a)).symm)
  by_cases hp : ∃ m a, v = tclassS B m a
  · obtain ⟨m, a, rfl⟩ := hp
    exact htc m a
  by_cases hn : ∃ m a, v = -tclassS B m a
  · obtain ⟨m, a, rfl⟩ := hn
    rw [ev_neg]
    exact neg_ne_zero.2 (htc m a)
  push Not at hp hn
  rcases realRootS_sign h hv with hpos | hneg
  · exact (ev_phiUS_regular sd hF hu ⟨hv, hpos⟩ hp hn).ne'
  · have hreg := ev_phiUS_regular sd hF hu
      ⟨Skew.realRoot_neg h hv, nonneg_neg_iff_nonpos.2 hneg⟩
      (fun m a he => hn m a (by simpa only [neg_neg] using congrArg Neg.neg he))
      (fun m a he => hp m a (neg_inj.mp he))
    rw [ev_neg] at hreg
    exact neg_ne_zero.1 (ne_of_gt hreg)

lemma finite_invSet_phiUS (h : IsSymz d B) (hup : UpperLabelled B) (sd : SpectralData B)
    (hF : AxisFactsS d sd) {u : ℝ} (hu : 0 < u) : (InvSet B (phiUS d sd u)).Finite := by
  obtain ⟨lo, hlo⟩ := tlevel_ltS h hup sd hu
  obtain ⟨hi, hhi⟩ := tlevel_gtS h hup sd u
  let T : Set (ℤ × Fin n) := Set.Icc (min lo 0) (max hi 0) ×ˢ Set.univ
  have hT : T.Finite := (Set.finite_Icc _ _).prod Set.finite_univ
  refine ((hT.image (fun x => tclassS B x.1 x.2)).union
    (hT.image (fun x => -tclassS B x.1 x.2))).subset ?_
  rintro v ⟨hv, hinv⟩
  by_cases hp : ∃ m a, v = tclassS B m a
  · obtain ⟨m, a, rfl⟩ := hp
    have hm : m ≤ 0 := by
      by_contra hgt
      exact Skew.realRoot_ne_zero h hv.1
        (vec_eq_zero_of_nonneg_nonpos hv.2 (tclassS_nonpos h hup (tclassSepS h hup sd) (by omega) a))
    have ht : u < tuS d sd (m, a) := by
      rw [ev_phiUS_tclassS h hup] at hinv
      linarith [neg_of_mul_neg_right hinv (qFS_tclassS_pos h hup sd m a).le]
    have hml : lo < m := lt_of_not_ge (fun hm => (not_lt_of_gt ht) (hlo (m, a) hm))
    exact Or.inl ⟨(m, a), ⟨⟨le_trans (min_le_left _ _) hml.le, hm.trans (le_max_right _ _)⟩, trivial⟩, rfl⟩
  by_cases hn : ∃ m a, v = -tclassS B m a
  · obtain ⟨m, a, rfl⟩ := hn
    have hm : 1 ≤ m := by
      by_contra hlt
      have hs := tclassS_nonneg h hup (tclassSepS h hup sd) (m := m) (by omega) a
      exact Skew.realRoot_ne_zero h hv.1 (vec_eq_zero_of_nonneg_nonpos hv.2 (nonpos_neg_iff_nonneg.2 hs))
    have ht : tuS d sd (m, a) < u := by
      rw [ev_neg, ev_phiUS_tclassS h hup, neg_lt_zero] at hinv
      linarith [pos_of_mul_pos_right hinv (qFS_tclassS_pos h hup sd m a).le]
    have hmh : m < hi := lt_of_not_ge (fun hm => (not_lt_of_gt ht) (hhi (m, a) hm))
    exact Or.inr ⟨(m, a), ⟨⟨(min_le_right _ _).trans (by omega), hmh.le.trans (le_max_left _ _)⟩, trivial⟩, rfl⟩
  push Not at hp hn
  exact (not_lt_of_gt (ev_phiUS_regular sd hF hu hv hp hn) hinv).elim

/-- Every positive axis value outside the transjective walls lies in a Weyl chamber. -/
theorem axis_chamberS (h : IsSymz d B) (hup : UpperLabelled B) (hc : IsConnected B) (hw : IsWild B)
    (sd : SpectralData B) {u : ℝ} (hu : 0 < u) (hgen : ∀ x, tuS d sd x ≠ u) :
    ∃ w, IsW (cartan B) w ∧ (∀ i, 0 < ev (phiUS d sd u) (w *ᵥ simple i)) ∧
      PosSys B (phiUS d sd u) = WPos B w := by
  have hF := axisFactsS h hup hc hw sd
  exact titsS h _ _ (generic_phiUS h hup sd hF hu hgen) (finite_invSet_phiUS h hup sd hF hu) rfl

end QuiverMutation.SkewSel
