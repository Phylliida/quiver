import QuiverMutation.SelectSigns
import QuiverMutation.SignCohSym.Sym

/-! # Order computations on the arrow signs of a skew-symmetrizable matrix -/

namespace QuiverMutation.SkewSel

open QuiverMutation.SignCohSym

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- The skew sign matrix used by the winding and linear-extension algorithms. -/
def signMatrixS (B : Mat n) : Mat n := fun i j =>
  if 0 < B i j then 1 else if B i j < 0 then -1 else 0

@[simp] lemma signMatrixS_pos_iff (B : Mat n) (i j : Fin n) : 0 < signMatrixS B i j ↔ 0 < B i j := by
  unfold signMatrixS
  split_ifs <;> omega

@[simp] lemma signMatrixS_neg_iff (B : Mat n) (i j : Fin n) : signMatrixS B i j < 0 ↔ B i j < 0 := by
  unfold signMatrixS
  split_ifs <;> omega

@[simp] lemma signMatrixS_zero_iff (B : Mat n) (i j : Fin n) : signMatrixS B i j = 0 ↔ B i j = 0 := by
  unfold signMatrixS
  split_ifs <;> norm_num <;> omega

lemma signMatrixS_skew (h : IsSymz d B) : IsSkew (signMatrixS B) := by
  have cross (i j : Fin n) : 0 < B i j ↔ B j i < 0 := by
    calc
      0 < B i j ↔ 0 < d i * B i j := (mul_pos_iff_of_pos_left (h.pos i)).symm
      _ ↔ 0 < d j * (-B j i) := by rw [h.2 i j, mul_neg]
      _ ↔ B j i < 0 := by rw [mul_pos_iff_of_pos_left (h.pos j), neg_pos]
  intro i j
  unfold signMatrixS
  simp only [← cross i j, ← cross j i]
  by_cases hi : 0 < B i j <;> by_cases hj : 0 < B j i
  · exact ((not_lt_of_ge hj.le) ((cross i j).1 hi)).elim
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

lemma chordlessCycle_signMatrixS_iff {ℓ : ℕ} (w : Fin ℓ → Fin n) :
    IsChordlessCycle (signMatrixS B) w ↔ IsChordlessCycle B w := by
  constructor <;> intro h <;>
    exact ⟨h.three, h.inj, fun i => by simpa only [ne_eq, signMatrixS_zero_iff] using h.adj i,
      fun i j hne h1 h2 => by simpa only [signMatrixS_zero_iff] using h.chordless i j hne h1 h2⟩

lemma wind_signMatrixS (o : Equiv.Perm (Fin n)) {ℓ : ℕ} (w : Fin ℓ → Fin n) :
    wind (signMatrixS B) o w = wind B o w := by
  simp only [wind, signMatrixS_pos_iff, signMatrixS_neg_iff]

lemma inLambda_signMatrixS_iff (o : Equiv.Perm (Fin n)) : InLambda (signMatrixS B) o ↔ InLambda B o := by
  have hf {ℓ : ℕ} (w : Fin ℓ → Fin n) : IsFwd (signMatrixS B) w ↔ IsFwd B w := by
    simp only [IsFwd, signMatrixS_pos_iff]
  have hb {ℓ : ℕ} (w : Fin ℓ → Fin n) : IsBwd (signMatrixS B) w ↔ IsBwd B w := by
    simp only [IsBwd, signMatrixS_neg_iff]
  simp only [InLambda, chordlessCycle_signMatrixS_iff, wind_signMatrixS, hf, hb]

/-- Equal winding numbers give order moves that carry vertex labels throughout the sequence. -/
theorem fn_wiggleS {m : ℕ} {B : Mat (m + 1)} {d : Fin (m + 1) → ℤ} (h : IsSymz d B)
    (o o' : Equiv.Perm (Fin (m + 1)))
    (heq : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B w → wind B o w = wind B o' w) :
    Relation.ReflTransGen (OMove B) o o' := by
  let C := signMatrixS B
  have hC : IsSkew C := signMatrixS_skew h
  obtain ⟨g, hg⟩ := exists_potential hC (f := fun v w => eta C o' v w - eta C o v w)
    (fun v w => by
      show eta C o' w v - eta C o w v = -(eta C o' v w - eta C o v w)
      rw [eta_anti hC o' v w, eta_anti hC o v w]
      ring)
    (fun ℓ w hw => by
      have hwind := heq ℓ w ((chordlessCycle_signMatrixS_iff w).1 hw)
      rw [← wind_signMatrixS o w, ← wind_signMatrixS o' w, wind_eq_sum_eta, wind_eq_sum_eta] at hwind
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hwind.symm)
  obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ g ⟨0, Finset.mem_univ _⟩
  let gN : Fin (m + 1) → ℕ := fun u => (g u - g v).toNat
  have hgN (u : Fin (m + 1)) : (gN u : ℤ) = g u - g v :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hv u (Finset.mem_univ _)))
  have hmoves := moves_of_pot hC _ o o' gN rfl (fun v w hvw => by
    rw [hgN, hgN, hg v w hvw]
    ring)
  refine Relation.ReflTransGen.mono (fun o1 o2 hm => ?_) hmoves
  change OMove C o1 o2 at hm
  rcases hm with hr | ⟨a, b, hab, h0, he⟩
  · exact Or.inl hr
  · exact Or.inr ⟨a, b, hab, (signMatrixS_zero_iff B (o1 a) (o1 b)).1 h0, he⟩

/-- The computed winding order. -/
def lambdaOrderS (B : Mat n) (r : Fin n) : Equiv.Perm (Fin n) := Sel.lambdaOrder (signMatrixS B) r

theorem lambdaOrderS_inLambda (h : IsSymz d B) (hconn : IsConnected B) (hΛ : ∃ o, InLambda B o)
    (r : Fin n) : InLambda B (lambdaOrderS B r) := by
  have hc : IsConnected (signMatrixS B) := fun v w => (hconn v w).mono fun a b hab => by
    simpa only [Adj, ne_eq, signMatrixS_zero_iff] using hab
  have hΛ' : ∃ o, InLambda (signMatrixS B) o := by
    simpa only [inLambda_signMatrixS_iff] using hΛ
  exact (inLambda_signMatrixS_iff _).1 (Sel.lambdaOrder_inLambda (signMatrixS_skew h) hc hΛ' r)

/-- The computed linear extension of the Perron-rule orientation. -/
def perronExtS (B : Mat n) (o : Equiv.Perm (Fin n)) (s : Fin n → SignType) : Equiv.Perm (Fin n) :=
  Sel.perronExt (signMatrixS B) o s

theorem perronExtS_sameOr (h : IsSymz d B) (o0 : Equiv.Perm (Fin n)) (s : Fin n → SignType)
    {o : Equiv.Perm (Fin n)} (ho : ∀ v w, B v w ≠ 0 → (opos o v < opos o w ↔ Sel.before o0 s v w)) :
    SameOr B o (perronExtS B o0 s) := by
  have ho' : ∀ v w, signMatrixS B v w ≠ 0 → (opos o v < opos o w ↔ Sel.before o0 s v w) := by
    simpa only [ne_eq, signMatrixS_zero_iff] using ho
  simpa only [SameOr, ne_eq, signMatrixS_zero_iff, perronExtS] using
    Sel.perronExt_sameOr (signMatrixS_skew h) o0 s ho'

end QuiverMutation.SkewSel
