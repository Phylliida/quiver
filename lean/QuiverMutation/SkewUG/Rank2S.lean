import QuiverMutation.SkewUG.NoStuckS
import QuiverMutation.SkewUG.RootsG
import QuiverMutation.SkewUG.WeylG

/-!
# The rank-2 macro of the symmetrizable ACCEL-R (SKEWAFF3, new math)

The skew-symmetric macro `y ↦ ±(y - αx)` and its bound `f2_bound` fail for symmetrizable pairs (see the journal
`SKEWUG.md`, SKEWAFF3: in rank 2 with Cartan matrix `[[2,-5],[-1,2]]` the move can raise `h(y)`). The thick macro
of the symmetrizable ACCEL-R is instead the **rank-2 descent** of the pair: descent steps on the indices `{i, j}`
(`PairStep`, `R2`) until the pair is obtuse.

* `exists_r2`: from every valid state the rank-2 descent of a pair ends at an obtuse pair (by `nostuckS` and the
  finiteness of the roots of `P_φ` below a height).
* `r2_track`: the start pair consists of real roots of the `2×2` Gram GCM `C₂` of the end pair `(β₁, β₂)`
  (coordinates in the basis `β₁, β₂`), hence (`IsRR.sign`) of **nonnegative integer combinations** of `β₁, β₂`.
* `r2_shape`: if the macro is not thick (`h(β₁)h(β₂) > h(x)h(y)/2`) then `{x, y} = {β, kβ + β'}` with `k ≥ 1`,
  `k h(β) < h(β')`, `(β, β') ≤ 0`. Hence (`f3S`) `h(x) ≤ h(y)` forces `2h(x) < h(y)`, and (`f2S`) `h(σ) ≤ h(y)`
  forces `⟨σ^∨, y⟩ h(σ) < h(y)`; these replace (F2), (F3) with the same factor `2`.
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-! ### Rank-2 descent steps -/

/-- A descent step replacing `γ_i` by `±s_{γ_j}(γ_i)`. -/
def OneStep (d : Fin n → ℤ) (B : Mat n) (φ : Fin n → ℝ) (i j : Fin n) (Γ Γ' : Fin n → Vec n) : Prop :=
  0 < bil (symz d B) (Γ i) (Γ j) ∧ |ev φ (Γ i) - cpS d B (Γ j) (Γ i) * ev φ (Γ j)| < ev φ (Γ i) ∧
    Γ' = Function.update Γ i (normPos φ (reflMatS d B (Γ j) *ᵥ Γ i))

/-- A descent step on the pair `{i, j}`. -/
def PairStep (d : Fin n → ℤ) (B : Mat n) (φ : Fin n → ℝ) (i j : Fin n) (Γ Γ' : Fin n → Vec n) : Prop :=
  OneStep d B φ i j Γ Γ' ∨ OneStep d B φ j i Γ Γ'

/-- The rank-2 descent of the pair `{i, j}`. -/
def R2 (d : Fin n → ℤ) (B : Mat n) (φ : Fin n → ℝ) (i j : Fin n) : (Fin n → Vec n) → (Fin n → Vec n) → Prop :=
  Relation.ReflTransGen (PairStep d B φ i j)

lemma pairStep_comm {φ : Fin n → ℝ} {i j : Fin n} {Γ Γ' : Fin n → Vec n} :
    PairStep d B φ i j Γ Γ' ↔ PairStep d B φ j i Γ Γ' := Or.comm

lemma r2_comm {φ : Fin n → ℝ} {i j : Fin n} {Γ Γ' : Fin n → Vec n} (hR : R2 d B φ i j Γ Γ') :
    R2 d B φ j i Γ Γ' := Relation.ReflTransGen.mono (fun _ _ h => pairStep_comm.1 h) hR

lemma OneStep.dstep (h : IsSymz d B) {φ : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j) {Γ Γ' : Fin n → Vec n}
    (hinv : DInvS d B φ Γ) (hs : OneStep d B φ i j Γ Γ') : DStepS d B φ Γ Γ' := by
  obtain ⟨hp, hdec, rfl⟩ := hs
  rw [refl_eq h (hinv.pos j).1]
  exact .step Γ i j hij hp hdec

lemma PairStep.dstep (h : IsSymz d B) {φ : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j) {Γ Γ' : Fin n → Vec n}
    (hinv : DInvS d B φ Γ) (hs : PairStep d B φ i j Γ Γ') : DStepS d B φ Γ Γ' := by
  rcases hs with hs | hs
  · exact hs.dstep h hij hinv
  · exact hs.dstep h (Ne.symm hij) hinv

/-- Rank-2 descents keep the invariant, fix the other indices and do not raise heights. -/
lemma R2.props (h : IsSymz d B) {φ : Fin n → ℝ} (hgen : Generic B φ) {i j : Fin n} (hij : i ≠ j)
    {Γ Γ' : Fin n → Vec n} (hR : R2 d B φ i j Γ Γ') (hinv : DInvS d B φ Γ) :
    DInvS d B φ Γ' ∧ (∀ k, k ≠ i → k ≠ j → Γ' k = Γ k) ∧ ∀ k, ev φ (Γ' k) ≤ ev φ (Γ k) := by
  induction hR with
  | refl => exact ⟨hinv, fun _ _ _ => rfl, fun _ => le_rfl⟩
  | @tail Γ1 Γ2 _ hs ih =>
    obtain ⟨hi1, hf1, hl1⟩ := ih
    have hd := hs.dstep h hij hi1
    refine ⟨hd.inv h hgen hi1, fun k hki hkj => ?_, fun k => (hd.ev_le k).trans (hl1 k)⟩
    rw [← hf1 k hki hkj]
    rcases hs with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact Function.update_of_ne hki _ _
    · exact Function.update_of_ne hkj _ _

/-- Columns of a unimodular matrix are linearly independent. -/
lemma li_of_unimod {Γ : Fin n → Vec n} (hdet : IsUnit (colMat Γ).det) {i j : Fin n} (hij : i ≠ j)
    (α β : ℤ) (h0 : α • Γ i + β • Γ j = 0) : α = 0 ∧ β = 0 := by
  set v : Vec n := α • simple i + β • simple j
  have hPv : colMat Γ *ᵥ v = 0 := by
    simp only [v, mulVec_add, mulVec_smul, colMat_mulVec_simple]; exact h0
  have hv : v = 0 := by
    have := congrArg ((colMat Γ)⁻¹ *ᵥ ·) hPv
    simpa only [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_zero] using this
  have hi := congrFun hv i
  have hj := congrFun hv j
  simp [v, simple, Pi.single_apply, hij, Ne.symm hij] at hi hj
  exact ⟨hi, hj⟩

/-! ### Existence of the obtuse end -/

section Exists

variable (h : IsSymz d B) {φ : Fin n → ℝ} (hgen : Generic B φ) {w0 : Mat n}
  (hw0 : IsW (cartan B) w0) (hP : PosSys B φ = WPos B w0)
include h hgen hw0 hP

omit h hgen in
lemma finite_belowS (t : ℝ) : {v | v ∈ PosSys B φ ∧ ev φ v ≤ t}.Finite := by
  refine finite_posSys_le (w := w0) (fun k => ?_) hP t
  have : w0 *ᵥ simple k ∈ PosSys B φ := by
    rw [hP]; exact ⟨simple k, ⟨.simple k, fun l => by simp [simple, Pi.single_apply]; split_ifs <;> omega⟩, rfl⟩
  exact this.2

/-- **The rank-2 descent of a positive pair ends at an obtuse pair.** -/
theorem exists_r2 {i j : Fin n} (hij : i ≠ j) :
    ∀ Γ : Fin n → Vec n, DInvS d B φ Γ → ∃ Γ', R2 d B φ i j Γ Γ' ∧ bil (symz d B) (Γ' i) (Γ' j) ≤ 0 := by
  classical
  set cnt : ℝ → ℕ := fun t => {v | v ∈ PosSys B φ ∧ ev φ v ≤ t}.ncard with hcnt
  have cnt_lt : ∀ {x x' : Vec n}, x ∈ PosSys B φ → ev φ x' < ev φ x → cnt (ev φ x') < cnt (ev φ x) := by
    intro x x' hx hlt
    refine Set.ncard_lt_ncard ⟨fun v hv => ⟨hv.1, hv.2.trans hlt.le⟩, fun hsub => ?_⟩
      (finite_belowS hw0 hP _)
    have := (hsub ⟨hx, le_rfl⟩).2; linarith
  suffices H : ∀ N Γ, cnt (ev φ (Γ i)) + cnt (ev φ (Γ j)) = N → DInvS d B φ Γ →
      ∃ Γ', R2 d B φ i j Γ Γ' ∧ bil (symz d B) (Γ' i) (Γ' j) ≤ 0 from fun Γ hinv => H _ Γ rfl hinv
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro Γ hN hinv
  by_cases hpos : 0 < bil (symz d B) (Γ i) (Γ j)
  swap
  · exact ⟨Γ, .refl, not_lt.1 hpos⟩
  have hli : ∀ α β : ℤ, α • Γ i + β • Γ j = 0 → β = 0 := fun α β h0 =>
    (li_of_unimod hinv.unimod hij α β h0).2
  rcases nostuckS h hw0 hP (hinv.pos i) (hinv.pos j) hli hpos with hd | hd
  · set Γ1 := Function.update Γ i (normPos φ (reflMatS d B (Γ j) *ᵥ Γ i))
    have hs : PairStep d B φ i j Γ Γ1 := Or.inl ⟨hpos, hd, rfl⟩
    have hd' := hs.dstep h hij hinv
    obtain ⟨hi1, -, hl1⟩ := R2.props h hgen hij (.single hs) hinv
    have hlt : ev φ (Γ1 i) < ev φ (Γ i) := by
      simp only [Γ1, Function.update_self, ev_normPos]
      rw [refl_eq h (hinv.pos j).1, ev_sub_smul']; exact hd
    have hj1 : Γ1 j = Γ j := Function.update_of_ne (Ne.symm hij) _ _
    obtain ⟨Γ', hR, hob⟩ := ih _ (by rw [← hN, hj1]; have := cnt_lt (hinv.pos i) hlt; omega) Γ1 rfl hi1
    exact ⟨Γ', .head hs hR, hob⟩
  · set Γ1 := Function.update Γ j (normPos φ (reflMatS d B (Γ i) *ᵥ Γ j))
    have hpos' : 0 < bil (symz d B) (Γ j) (Γ i) := by rw [bil_symz_comm h]; exact hpos
    have hs : PairStep d B φ i j Γ Γ1 := Or.inr ⟨hpos', hd, rfl⟩
    obtain ⟨hi1, -, hl1⟩ := R2.props h hgen hij (.single hs) hinv
    have hlt : ev φ (Γ1 j) < ev φ (Γ j) := by
      simp only [Γ1, Function.update_self, ev_normPos]
      rw [refl_eq h (hinv.pos i).1, ev_sub_smul']; exact hd
    have hi1' : Γ1 i = Γ i := Function.update_of_ne hij _ _
    obtain ⟨Γ', hR, hob⟩ := ih _ (by rw [← hN, hi1']; have := cnt_lt (hinv.pos j) hlt; omega) Γ1 rfl hi1
    exact ⟨Γ', .head hs hR, hob⟩

end Exists

/-! ### Coordinates in the end pair -/

/-- The `2×2` Gram GCM (coroot pairings) of a pair. -/
def C2 (d : Fin n → ℤ) (B : Mat n) (b1 b2 : Vec n) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![2, cpS d B b1 b2; cpS d B b2 b1, 2]

/-- Its symmetrizer (the lengths). -/
def e2 (d : Fin n → ℤ) (B : Mat n) (b1 b2 : Vec n) : Fin 2 → ℤ := ![rootLen d B b1, rootLen d B b2]

/-- The vector with coordinates `z` in the pair. -/
def iota (b1 b2 : Vec n) (z : Fin 2 → ℤ) : Vec n := z 0 • b1 + z 1 • b2

lemma bil_add_smul_left (S : Mat n) (a b : ℤ) (x y w : Vec n) :
    bil S (a • x + b • y) w = a * bil S x w + b * bil S y w := by
  simp only [bil, add_dotProduct, smul_dotProduct, smul_eq_mul]

lemma bil_add_smul_right (S : Mat n) (a b : ℤ) (x y w : Vec n) :
    bil S w (a • x + b • y) = a * bil S w x + b * bil S w y := by
  simp only [bil, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]

lemma iota_sub_smul (b1 b2 : Vec n) (z z' : Fin 2 → ℤ) (c : ℤ) :
    iota b1 b2 (z - c • z') = iota b1 b2 z - c • iota b1 b2 z' := by
  ext k; simp [iota]; ring

lemma iota_smul (b1 b2 : Vec n) (z : Fin 2 → ℤ) (c : ℤ) : iota b1 b2 (c • z) = c • iota b1 b2 z := by
  ext k; simp [iota]; ring

lemma iota_e0 (b1 b2 : Vec n) : iota b1 b2 (UGFinite.e 0) = b1 := by
  ext k; simp [iota, UGFinite.e]

lemma iota_e1 (b1 b2 : Vec n) : iota b1 b2 (UGFinite.e 1) = b2 := by
  ext k; simp [iota, UGFinite.e]

lemma ev_iota (φ : Fin n → ℝ) (b1 b2 : Vec n) (z : Fin 2 → ℤ) :
    ev φ (iota b1 b2 z) = z 0 * ev φ b1 + z 1 * ev φ b2 := by
  simp only [iota, ev_add, ev_smul]

section Coord

variable (h : IsSymz d B) {b1 b2 : Vec n} (hb1 : IsRealRoot (cartan B) b1) (hb2 : IsRealRoot (cartan B) b2)
include h hb1 hb2

lemma sgcm_C2 (hob : bil (symz d B) b1 b2 ≤ 0) : SGCM (C2 d B b1 b2) (e2 d B b1 b2) where
  diag i := by fin_cases i <;> simp [C2]
  off i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [C2] using (cpS_nonpos_iff h hb1 _).2 hob
    · simpa [C2] using (cpS_nonpos_iff h hb2 _).2 (by rw [bil_symz_comm h]; exact hob)
    · exact absurd rfl hij
  pos i := by
    fin_cases i
    · simpa [e2] using realRoot_rootLen_pos h hb1
    · simpa [e2] using realRoot_rootLen_pos h hb2
  sym i j := by
    fin_cases i <;> fin_cases j
    · rfl
    · simp only [C2, e2]; simp
      rw [cpS_mul h hb1, cpS_mul h hb2, bil_symz_comm h]
    · simp only [C2, e2]; simp
      rw [cpS_mul h hb1, cpS_mul h hb2, bil_symz_comm h]
    · rfl

/-- The Gram form of `C₂` is the restriction of `(·,·)` to the span of the pair. -/
lemma Q_C2 (z z' : Fin 2 → ℤ) : UGFinite.Q (DA (C2 d B b1 b2) (e2 d B b1 b2)) z z' =
    bil (symz d B) (iota b1 b2 z) (iota b1 b2 z') := by
  have e11 := realRoot_bil_self h hb1
  have e22 := realRoot_bil_self h hb2
  have e12 := cpS_mul h hb1 b2
  have e21 := cpS_mul h hb2 b1
  rw [iota, iota, bil_add_smul_left, bil_add_smul_right, bil_add_smul_right]
  simp only [UGFinite.Q, DA, Fin.sum_univ_two, C2, e2]
  simp
  linear_combination (z 0 * z' 1) * e12 + (z 1 * z' 0) * e21 - (z 0 * z' 0) * e11 - (z 1 * z' 1) * e22

lemma cop_C2 (zv z : Fin 2 → ℤ) :
    cop (C2 d B b1 b2) (e2 d B b1 b2) zv z = cpS d B (iota b1 b2 zv) (iota b1 b2 z) := by
  unfold cop cpS rootLen
  rw [Q_C2 h hb1 hb2, Q_C2 h hb1 hb2]

/-- A reflected coordinate vector. -/
lemma coord_step (hob : bil (symz d B) b1 b2 ≤ 0) {x y : Vec n} {zx zy : Fin 2 → ℤ}
    (hzx : IsRR (C2 d B b1 b2) zx) (hzy : IsRR (C2 d B b1 b2) zy) (hx : x = iota b1 b2 zx)
    (hy : y = iota b1 b2 zy) (hyr : IsRealRoot (cartan B) y) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ z, IsRR (C2 d B b1 b2) z ∧ ε • (reflMatS d B y *ᵥ x) = iota b1 b2 z := by
  have hS := sgcm_C2 h hb1 hb2 hob
  refine ⟨ε • sv (C2 d B b1 b2) (e2 d B b1 b2) zy zx, ?_, ?_⟩
  · have hr := IsRR.refl_root hS hzy hzx
    rcases hε with rfl | rfl
    · simpa using hr
    · simpa using hr.neg hS
  · rw [iota_smul, sv, iota_sub_smul, cop_C2 h hb1 hb2, ← hx, ← hy, refl_eq h hyr]

end Coord

/-- Undoing one descent step. -/
lemma back_step (h : IsSymz d B) {φ : Fin n → ℝ} {a b : Fin n} (hab : a ≠ b) {Γ Γ1 : Fin n → Vec n}
    (hinv : DInvS d B φ Γ) (hs : OneStep d B φ a b Γ Γ1) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ Γ a = ε • (reflMatS d B (Γ1 b) *ᵥ Γ1 a) ∧ Γ b = Γ1 b := by
  obtain ⟨-, -, rfl⟩ := hs
  have hb : Function.update Γ a (normPos φ (reflMatS d B (Γ b) *ᵥ Γ a)) b = Γ b :=
    Function.update_of_ne (Ne.symm hab) _ _
  obtain ⟨ε, hε, hn⟩ := normPos_eq φ (reflMatS d B (Γ b) *ᵥ Γ a)
  refine ⟨ε, hε, ?_, hb.symm⟩
  rw [hb, Function.update_self, hn, mulVec_smul, reflMatS_invol h (hinv.pos b).1, smul_smul]
  rcases hε with rfl | rfl <;> simp

/-- **Coordinates.** The start pair of a rank-2 descent consists of real roots of the Gram GCM of the end
pair, written in its basis. -/
theorem r2_track (h : IsSymz d B) {φ : Fin n → ℝ} (hgen : Generic B φ) {i j : Fin n} (hij : i ≠ j)
    {Γ Γ' : Fin n → Vec n} (hR : R2 d B φ i j Γ Γ') (hinv : DInvS d B φ Γ)
    (hob : bil (symz d B) (Γ' i) (Γ' j) ≤ 0) :
    ∃ zi zj, IsRR (C2 d B (Γ' i) (Γ' j)) zi ∧ IsRR (C2 d B (Γ' i) (Γ' j)) zj ∧
      Γ i = iota (Γ' i) (Γ' j) zi ∧ Γ j = iota (Γ' i) (Γ' j) zj := by
  have hfin := (R2.props h hgen hij hR hinv).1
  have hb1 := (hfin.pos i).1
  have hb2 := (hfin.pos j).1
  induction hR using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨UGFinite.e 0, UGFinite.e 1, .simple 0, .simple 1, (iota_e0 _ _).symm, (iota_e1 _ _).symm⟩
  | @head Γ0 Γ1 hs hR1 ih =>
    have hinv1 := (hs.dstep h hij hinv).inv h hgen hinv
    obtain ⟨zi, zj, hzi, hzj, hi, hj⟩ := ih hinv1
    rcases hs with hs | hs
    · obtain ⟨ε, hε, ha, hb⟩ := back_step h hij hinv hs
      obtain ⟨z, hz, hze⟩ := coord_step h hb1 hb2 hob hzi hzj hi hj (hinv1.pos j).1 hε
      exact ⟨z, zj, hz, hzj, ha.trans hze, hb.trans hj⟩
    · obtain ⟨ε, hε, ha, hb⟩ := back_step h (Ne.symm hij) hinv hs
      obtain ⟨z, hz, hze⟩ := coord_step h hb1 hb2 hob hzj hzi hj hi (hinv1.pos i).1 hε
      exact ⟨zi, z, hzi, hz, hb.trans hi, ha.trans hze⟩

/-- Coordinates of a positive root in the end pair are nonnegative. -/
lemma coord_nonneg (h : IsSymz d B) {φ : Fin n → ℝ} {b1 b2 : Vec n} (hob : bil (symz d B) b1 b2 ≤ 0)
    (hb1 : b1 ∈ PosSys B φ) (hb2 : b2 ∈ PosSys B φ) {z : Fin 2 → ℤ} (hz : IsRR (C2 d B b1 b2) z)
    (hpos : 0 < ev φ (iota b1 b2 z)) : 0 ≤ z 0 ∧ 0 ≤ z 1 := by
  rcases hz.sign (sgcm_C2 h hb1.1 hb2.1 hob) with hn | hn
  · exact ⟨hn 0, hn 1⟩
  · exfalso
    rw [ev_iota] at hpos
    have h0 : (z 0 : ℝ) ≤ 0 := by exact_mod_cast hn 0
    have h1 : (z 1 : ℝ) ≤ 0 := by exact_mod_cast hn 1
    have := hb1.2; have := hb2.2
    nlinarith

lemma cpS_add_smul (h : IsSymz d B) {β : Vec n} (hβ : IsRealRoot (cartan B) β) (β' : Vec n) (k : ℤ) :
    cpS d B β (k • β + β') = 2 * k + cpS d B β β' := by
  have hl := realRoot_rootLen_pos h hβ
  refine mul_left_cancel₀ hl.ne' ?_
  rw [cpS_mul h hβ, bil_symz_comm h, show k • β + β' = k • β + (1 : ℤ) • β' by simp,
    bil_add_smul_left, bil_symz_comm h β' β, realRoot_bil_self h hβ, ← cpS_mul h hβ β']
  ring

/-- **The shape of a pair whose rank-2 macro is not thick.** -/
theorem r2_shape (h : IsSymz d B) {φ : Fin n → ℝ} (hgen : Generic B φ) {i j : Fin n} (hij : i ≠ j)
    {Γ Γ' : Fin n → Vec n} (hR : R2 d B φ i j Γ Γ') (hinv : DInvS d B φ Γ)
    (hob : bil (symz d B) (Γ' i) (Γ' j) ≤ 0) (hpos : 0 < bil (symz d B) (Γ i) (Γ j))
    (hnt : ev φ (Γ i) * ev φ (Γ j) / 2 < ev φ (Γ' i) * ev φ (Γ' j)) :
    ∃ (β β' : Vec n) (k : ℤ), 1 ≤ k ∧ k * ev φ β < ev φ β' ∧ bil (symz d B) β β' ≤ 0 ∧
      IsRealRoot (cartan B) β ∧ 0 < ev φ β ∧
      ((Γ i = β ∧ Γ j = k • β + β') ∨ (Γ j = β ∧ Γ i = k • β + β')) := by
  have hfin := (R2.props h hgen hij hR hinv).1
  set b1 := Γ' i with hb1d
  set b2 := Γ' j with hb2d
  have hb1 := hfin.pos i
  have hb2 := hfin.pos j
  obtain ⟨zi, zj, hzi, hzj, hx, hy⟩ := r2_track h hgen hij hR hinv hob
  obtain ⟨p0n, p1n⟩ := coord_nonneg h hob hb1 hb2 hzi (hx ▸ (hinv.pos i).2)
  obtain ⟨q0n, q1n⟩ := coord_nonneg h hob hb1 hb2 hzj (hy ▸ (hinv.pos j).2)
  set p0 := zi 0; set p1 := zi 1; set q0 := zj 0; set q1 := zj 1
  have h1 := hb1.2; have h2 := hb2.2
  set H1 := ev φ b1; set H2 := ev φ b2
  have ehx : ev φ (Γ i) = p0 * H1 + p1 * H2 := by rw [hx, ev_iota]
  have ehy : ev φ (Γ j) = q0 * H1 + q1 * H2 := by rw [hy, ev_iota]
  rw [ehx, ehy] at hnt
  have hp0 : (0 : ℝ) ≤ p0 := by exact_mod_cast p0n
  have hp1 : (0 : ℝ) ≤ p1 := by exact_mod_cast p1n
  have hq0 : (0 : ℝ) ≤ q0 := by exact_mod_cast q0n
  have hq1 : (0 : ℝ) ≤ q1 := by exact_mod_cast q1n
  -- the cross term is at most `1`
  have hcross : p0 * q1 + p1 * q0 ≤ 1 := by
    by_contra hc
    have hc2 : (2 : ℝ) ≤ p0 * q1 + p1 * q0 := by exact_mod_cast (show (2 : ℤ) ≤ p0 * q1 + p1 * q0 by omega)
    have : (p0 * H1 + p1 * H2) * (q0 * H1 + q1 * H2) ≥ (p0 * q1 + p1 * q0) * (H1 * H2) := by
      nlinarith [mul_nonneg (mul_nonneg hp0 hq0) (mul_nonneg h1.le h1.le),
        mul_nonneg (mul_nonneg hp1 hq1) (mul_nonneg h2.le h2.le)]
    nlinarith [mul_pos h1 h2]
  -- the coordinates of `x` and `y` are not proportional
  have hli := li_of_unimod hinv.unimod hij
  have hx0 : Γ i ≠ 0 := Skew.realRoot_ne_zero h (hinv.pos i).1
  have hy0 : Γ j ≠ 0 := Skew.realRoot_ne_zero h (hinv.pos j).1
  have hxv : Γ i = p0 • b1 + p1 • b2 := hx
  have hyv : Γ j = q0 • b1 + q1 • b2 := hy
  have hnot1 : ¬ (p0 = 0 ∧ q0 = 0) := by
    rintro ⟨e1, e2⟩
    have : q1 • Γ i + (-p1) • Γ j = 0 := by
      rw [hxv, hyv, e1, e2]; ext k; simp; ring
    have hp1z := (hli _ _ this).2
    exact hx0 (by rw [hxv, e1, show p1 = 0 by omega]; simp)
  have hnot2 : ¬ (p1 = 0 ∧ q1 = 0) := by
    rintro ⟨e1, e2⟩
    have : q0 • Γ i + (-p0) • Γ j = 0 := by
      rw [hxv, hyv, e1, e2]; ext k; simp; ring
    have hp0z := (hli _ _ this).2
    exact hx0 (by rw [hxv, e1, show p0 = 0 by omega]; simp)
  have hnot3 : ¬ (p0 = 0 ∧ p1 = 0) := fun ⟨e1, e2⟩ => hx0 (by rw [hxv, e1, e2]; simp)
  have hnot4 : ¬ (q0 = 0 ∧ q1 = 0) := fun ⟨e1, e2⟩ => hy0 (by rw [hyv, e1, e2]; simp)
  -- the pairing
  have hb11 := realRoot_bil_self h hb1.1
  have hb22 := realRoot_bil_self h hb2.1
  have hl1 := realRoot_rootLen_pos h hb1.1
  have hl2 := realRoot_rootLen_pos h hb2.1
  have hpair : bil (symz d B) (Γ i) (Γ j) = p0 * q0 * bil (symz d B) b1 b1 +
      (p0 * q1 + p1 * q0) * bil (symz d B) b1 b2 + p1 * q1 * bil (symz d B) b2 b2 := by
    rw [hxv, hyv, bil_add_smul_left, bil_add_smul_right, bil_add_smul_right, bil_symz_comm h b2 b1]
    ring
  rw [hpair] at hpos
  have hob' : bil (symz d B) b2 b1 ≤ 0 := by rw [bil_symz_comm h]; exact hob
  have hprod : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → a * b ≤ 1 → (a * b = 0 ∨ (a = 1 ∧ b = 1)) := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le (mul_nonneg ha hb) with h0 | h0
    · exact Or.inl h0.symm
    · right
      have : a * b = 1 := by omega
      exact ⟨Int.eq_one_of_mul_eq_one_right ha this, Int.eq_one_of_mul_eq_one_left hb this⟩
  have hA := hprod p0 q1 p0n q1n (by nlinarith [mul_nonneg p1n q0n])
  have hB := hprod p1 q0 p1n q0n (by nlinarith [mul_nonneg p0n q1n])
  rcases hA with hA | ⟨ea, eb⟩
  · rcases hB with hB | ⟨ec, ed⟩
    · exfalso
      rcases mul_eq_zero.1 hA with e1 | e1 <;> rcases mul_eq_zero.1 hB with e2 | e2
      · exact hnot3 ⟨e1, e2⟩
      · exact hnot1 ⟨e1, e2⟩
      · exact hnot2 ⟨e2, e1⟩
      · exact hnot4 ⟨e2, e1⟩
    · -- `p1 = q0 = 1`, `p0 q1 = 0`
      simp only [ec, ed] at hpos hnt hxv hyv
      rcases mul_eq_zero.1 hA with e1 | e1
      · -- `x = b2`, `y = b1 + q1 b2`
        rw [e1] at hpos hnt hxv
        have hq1pos : 1 ≤ q1 := by
          by_contra hc
          have : q1 = 0 := by omega
          rw [this] at hpos; simp at hpos; linarith
        refine ⟨b2, b1, q1, hq1pos, ?_, hob', hb2.1, h2, Or.inl ⟨?_, ?_⟩⟩
        · push_cast at hnt; nlinarith
        · rw [hxv]; simp
        · rw [hyv]; simp; abel
      · -- `y = b1`, `x = p0 b1 + b2`
        rw [e1] at hpos hnt hyv
        have hp0pos : 1 ≤ p0 := by
          by_contra hc
          have : p0 = 0 := by omega
          rw [this] at hpos; simp at hpos; linarith
        refine ⟨b1, b2, p0, hp0pos, ?_, hob, hb1.1, h1, Or.inr ⟨?_, ?_⟩⟩
        · push_cast at hnt; nlinarith
        · rw [hyv]; simp
        · rw [hxv]; simp
  · -- `p0 = q1 = 1`, `p1 q0 = 0`
    simp only [ea, eb] at hpos hnt hxv hyv
    rcases hB with hB | ⟨e1, e2⟩
    · rcases mul_eq_zero.1 hB with e1 | e1
      · -- `x = b1`, `y = q0 b1 + b2`
        rw [e1] at hpos hnt hxv
        have hq0pos : 1 ≤ q0 := by
          by_contra hc
          have : q0 = 0 := by omega
          rw [this] at hpos; simp at hpos; linarith
        refine ⟨b1, b2, q0, hq0pos, ?_, hob, hb1.1, h1, Or.inl ⟨?_, ?_⟩⟩
        · push_cast at hnt; nlinarith
        · rw [hxv]; simp
        · rw [hyv]; simp
      · -- `y = b2`, `x = b1 + p1 b2`
        rw [e1] at hpos hnt hyv
        have hp1pos : 1 ≤ p1 := by
          by_contra hc
          have : p1 = 0 := by omega
          rw [this] at hpos; simp at hpos; linarith
        refine ⟨b2, b1, p1, hp1pos, ?_, hob', hb2.1, h2, Or.inr ⟨?_, ?_⟩⟩
        · push_cast at hnt; nlinarith
        · rw [hyv]; simp
        · rw [hxv]; simp; abel
    · exfalso; rw [ea, eb, e1, e2] at hcross; omega

/-- **(F3') for the rank-2 macro**: a positive pair whose macro is not thick and with `h(x) ≤ h(y)` has
`2 h(x) < h(y)`. -/
theorem f3S (h : IsSymz d B) {φ : Fin n → ℝ} (hgen : Generic B φ) {i j : Fin n} (hij : i ≠ j)
    {Γ Γ' : Fin n → Vec n} (hR : R2 d B φ i j Γ Γ') (hinv : DInvS d B φ Γ)
    (hob : bil (symz d B) (Γ' i) (Γ' j) ≤ 0) (hpos : 0 < bil (symz d B) (Γ i) (Γ j))
    (hnt : ev φ (Γ i) * ev φ (Γ j) / 2 < ev φ (Γ' i) * ev φ (Γ' j)) (hle : ev φ (Γ i) ≤ ev φ (Γ j)) :
    2 * ev φ (Γ i) < ev φ (Γ j) := by
  obtain ⟨β, β', k, hk, hkh, -, -, hβ, hcase⟩ := r2_shape h hgen hij hR hinv hob hpos hnt
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]; simp only [ev_add, ev_smul]; nlinarith
  · exfalso; rw [e1, e2] at hle; simp only [ev_add, ev_smul] at hle; nlinarith

/-- **(F2') for the rank-2 macro**: if the macro of a positive pair is not thick and `h(σ) ≤ h(y)`, then the
firing `y ↦ y - ⟨σ^∨, y⟩ σ` keeps a positive height. -/
theorem f2S (h : IsSymz d B) {φ : Fin n → ℝ} (hgen : Generic B φ) {i j : Fin n} (hij : i ≠ j)
    {Γ Γ' : Fin n → Vec n} (hR : R2 d B φ i j Γ Γ') (hinv : DInvS d B φ Γ)
    (hob : bil (symz d B) (Γ' i) (Γ' j) ≤ 0) (hpos : 0 < bil (symz d B) (Γ i) (Γ j))
    (hnt : ev φ (Γ i) * ev φ (Γ j) / 2 < ev φ (Γ' i) * ev φ (Γ' j)) (hle : ev φ (Γ i) ≤ ev φ (Γ j)) :
    (cpS d B (Γ i) (Γ j) : ℝ) * ev φ (Γ i) < ev φ (Γ j) := by
  obtain ⟨β, β', k, hk, hkh, hββ, hβ, hβ0, hcase⟩ := r2_shape h hgen hij hR hinv hob hpos hnt
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2, cpS_add_smul h hβ]
    have hc : cpS d B β β' ≤ 0 := (cpS_nonpos_iff h hβ _).2 hββ
    have hc' : (cpS d B β β' : ℝ) ≤ 0 := by exact_mod_cast hc
    simp only [ev_add, ev_smul]; push_cast; nlinarith
  · exfalso; rw [e1, e2] at hle; simp only [ev_add, ev_smul] at hle; nlinarith

end QuiverMutation.SkewUG.AccS
