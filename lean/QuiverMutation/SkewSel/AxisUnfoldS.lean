import QuiverMutation.SkewP.SpectralS
import QuiverMutation.SkewSel.PerronS

/-! # Euler pairings and real-root projection in the unfolding -/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

lemma companion_Bt_entryS (a b : Fin (NL d)) :
    companion (Bt d B) a b = (if a = b then 1 else 0) +
      (if ob (d := d) a < ob b then cartan (Bt d B) a b else 0) := by
  by_cases hab : a = b
  · subst b
    simp [companion]
  · rcases lt_trichotomy (ob (d := d) a) (ob b) with hl | he | hg
    · have hlt : a < b := by
        rcases lt_trichotomy a b with h | h | h
        · exact h
        · exact (hab h).elim
        · exact (not_lt_of_ge (ob_mono h) hl).elim
      simp [companion, hab, hlt, Bt, hl, cartan_Bt]
    · by_cases hl : a < b <;> simp [companion, hab, hl, Bt, he]
    · have hlt : ¬ a < b := fun hlt => (not_lt_of_ge (ob_mono hlt) hg)
      simp [companion, hab, hlt, not_lt_of_gt hg]

lemma rowSum_cartanBtS (h : IsSymz d B) (a : Fin (NL d)) (j : Fin n) :
    ∑ b ∈ Finset.univ.filter (fun b => ob (d := d) b = j), cartan (Bt d B) a b = cartan B (ob a) j := by
  simp only [cartan_Bt]
  rw [sum_ob_eq (Atil d B (eL d a)) j, rowSum_Atil h]
  rfl

lemma rowSum_companionBtS (h : IsSymz d B) (hup : UpperLabelled B) (a : Fin (NL d)) (j : Fin n) :
    ∑ b ∈ Finset.univ.filter (fun b => ob (d := d) b = j), companion (Bt d B) a b = companion B (ob a) j := by
  have hh : ∀ b ∈ Finset.univ.filter (fun b => ob (d := d) b = j),
      companion (Bt d B) a b = (if a = b then 1 else 0) +
        (if ob (d := d) a < j then cartan (Bt d B) a b else 0) := by
    intro b hb
    rw [companion_Bt_entryS, (Finset.mem_filter.1 hb).2]
  rw [Finset.sum_congr rfl hh, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hj : ob (d := d) a < j
  · rw [if_neg hj.ne]
    simp only [if_pos hj, zero_add]
    rw [rowSum_cartanBtS h, cartan_eq_companion_dualS h hup, add_apply, transpose_apply,
      (companion_isUnitri (dualExchangeS B)).lower j (ob a) hj, add_zero]
  · simp only [if_neg hj, Finset.sum_const_zero, add_zero]
    by_cases he : ob (d := d) a = j <;> simp [companion, he, hj]

lemma colSum_companionBtS (h : IsSymz d B) (hup : UpperLabelled B) (b : Fin (NL d)) (i : Fin n) :
    ∑ a ∈ Finset.univ.filter (fun a => ob (d := d) a = i), companion (Bt d B) a b =
      companion (dualExchangeS B) i (ob b) := by
  have hh : ∀ a ∈ Finset.univ.filter (fun a => ob (d := d) a = i),
      companion (Bt d B) a b = (if a = b then 1 else 0) +
        (if i < ob (d := d) b then cartan (Bt d B) a b else 0) := by
    intro a ha
    rw [companion_Bt_entryS, (Finset.mem_filter.1 ha).2]
  rw [Finset.sum_congr rfl hh, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i < ob (d := d) b
  · rw [if_neg hi.ne.symm]
    simp only [if_pos hi, zero_add]
    rw [colSum_cartanBt h, cartan_eq_companion_dualS h hup, add_apply, transpose_apply,
      (companion_isUnitri B).lower (ob b) i hi, zero_add]
  · simp only [if_neg hi, Finset.sum_const_zero, add_zero]
    by_cases he : i = ob (d := d) b <;> simp [companion, he, eq_comm, hi]

lemma companionBt_mul_PmS (h : IsSymz d B) (hup : UpperLabelled B) :
    companion (Bt d B) * Pm d = Pm d * companion B := by
  ext a j
  simp only [mul_apply, Pm, of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.sum_filter, rowSum_companionBtS h hup]

lemma Sm_mul_companionBtS (h : IsSymz d B) (hup : UpperLabelled B) :
    Sm d * companion (Bt d B) = companion (dualExchangeS B) * Sm d := by
  ext i b
  simp only [mul_apply, Sm, of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.sum_filter, colSum_companionBtS h hup]

lemma transpose_Pm_eq_SmS (d : Fin n → ℤ) : (Pm d)ᵀ = Sm d := rfl

lemma Sv_simpleS (a : Fin (NL d)) : Sv (simple a) = simple (ob (d := d) a) := by
  ext i
  by_cases hi : ob (d := d) a = i <;> simp [Sv, simple, Pi.single_apply, hi, eq_comm, Ne.symm]

/-- Each real root is the weighted projection of a real root in the unfolding. -/
theorem exists_unfolded_realRootS (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) :
    ∃ (i : Fin n) (z : Vec (NL d)), IsRealRoot (cartan (Bt d B)) z ∧
      diagonal d *ᵥ v = d i • Sv z := by
  induction hv with
  | simple i =>
    let a := (eL d).symm ⟨i, ⟨0, dn_pos h i⟩⟩
    have ha : ob (d := d) a = i := by simp [a, ob]
    refine ⟨i, simple a, .simple a, ?_⟩
    rw [Sv_simpleS, ha]
    ext j
    by_cases hj : j = i <;> simp [mulVec_diagonal, simple, hj]
  | @reflect j v hv ih =>
    obtain ⟨i, z, hz, hproj⟩ := ih
    let z' := Kac.prod (cartan (Bt d B)) (blk d j) *ᵥ z
    refine ⟨i, z', Skew.realRoot_prod _ hz, ?_⟩
    change diagonal d *ᵥ (rS B j *ᵥ v) = d i • Sv z'
    change _ = d i • Sv (Kac.prod (cartan (Bt d B)) (blk d j) *ᵥ z)
    rw [orbProd_Sv h, ← mulVec_smul, ← hproj]
    have hdiag (x : Vec n) : diagonal d *ᵥ x = fun i => d i * x i := by
      ext i
      simp [mulVec_diagonal]
    rw [hdiag, hdiag]
    exact (rT_diag h j v).symm

end QuiverMutation.SkewSel
