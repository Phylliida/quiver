import QuiverMutation.Tang.InstanceSC2E
import QuiverMutation.Tang.Stage3.Freeze3
import QuiverMutation.Tang.Stage3.Frame2

/-!
# Stage 3: the stage-2 quiver with two data rows (`N = 4m + 2`)

`docs/size-reduction/SELF-CANCEL.md`, stage 3. As `Tang/InstanceSC2E.lean`, but with two data rows `f(Y₀), f(Y₁)`,
where `Y₀ = e₀₀` and `Y₁ = e₀₀ + e₁₀` span the isotropic plane `L₀`. There is no frozen–frozen block.
- The scales `p₀ = 2m² + 5` and `p₁ = p₀ + 2` don't divide each other (`p3_div`).
- If some normal is the identity, both source data rows have an entry `±1`, which pins the gcds (`gMutEquiv_self_iff3`).
- (⟹) uses `rowOrbit_pm_of_mutEquivFixG`, then `frame2_iff`. The `−L` case is excluded mod 4 (`neg_not_agree`).

* `F3`, `p3`, `Y3`, `quiverOfSC3E E d : Mat (NSC3of m)` (computable), `NSC3of_eq : NSC3of m = 4 m + 2`;
* **`refl2_iff_mutEquivSC3E`**: some product of the reflections agrees with `L` on `L₀` iff the two quivers are
  mutation equivalent.
-/

namespace Tang

open QuiverMutation Matrix Frame FrameG

section Data3

variable {m : ℕ}

/-- No frozen–frozen block. -/
def F3 : Matrix (Empty ⊕ Fin 2) (Empty ⊕ Fin 2) ℤ := 0

lemma F3_skew (f g : Empty ⊕ Fin 2) : F3 g f = -F3 f g := by simp [F3]

/-- The odd frozen scales `2m² + 5 + 2c`. -/
def p3 (m : ℕ) : Empty ⊕ Fin 2 → ℕ
  | Sum.inl e => e.elim
  | Sum.inr c => 2 * (m * m) + 5 + 2 * c.val

lemma p3_pos (f : Empty ⊕ Fin 2) : 0 < p3 m f := by
  rcases f with e | c
  · exact e.elim
  simp only [p3]; omega

lemma p3_big (f : Empty ⊕ Fin 2) : KstQ m < 4 * p3 m f := by
  rcases f with e | c
  · exact e.elim
  simp only [p3, KstQ]; omega

lemma p3_div (f f' : Empty ⊕ Fin 2) (h : (p3 m f' : ℤ) ∣ p3 m f) : f' = f := by
  rcases f with e | c
  · exact e.elim
  rcases f' with e | c'
  · exact e.elim
  have hP : (5 : ℤ) ≤ 2 * ((m : ℤ) * m) + 5 := by nlinarith
  obtain ⟨k, hk⟩ := h
  fin_cases c <;> fin_cases c'
  · rfl
  · exfalso
    simp [p3] at hk
    rcases lt_trichotomy k 1 with hk1 | rfl | hk1
    · have : k ≤ 0 := by omega
      nlinarith
    · linarith
    · nlinarith
  · exfalso
    simp [p3] at hk
    rcases lt_trichotomy k 1 with hk1 | rfl | hk1
    · have : k ≤ 0 := by omega
      nlinarith
    · linarith
    · nlinarith
  · rfl

/-- The data matrices `Y₀ = e₀₀`, `Y₁ = e₀₀ + e₁₀`. -/
def Y3 : Fin 2 → V4 → ℤ := ![Xd 0, Xd 0 + Xd 1]

lemma bil_Y3_one (c : Fin 2) : bil (Y3 c) (vec2 1) = 1 := by
  fin_cases c <;> simp [Y3, Xd, bil, vec2, Pi.single_apply]

lemma mulVec_Xd (M : Matrix V4 V4 ℤ) (c : Fin 2) (q : V4) : (M *ᵥ Xd c) q = M q (c, 0) := by
  simp [Xd, mulVec, dotProduct, Pi.single_apply]

/-- `−L` never agrees with a reflection product on `L₀` (mod 4). -/
lemma neg_not_agree {v : Fin m → V4 → ℤ} (hv4 : ∀ i q, ((v i q : ℤ) : ZMod 4) = ((vec2 1 q : ℤ) : ZMod 4))
    {L : Matrix V4 V4 ℤ} (hL4 : red4 L = 1) (l : List (Fin m)) :
    ¬ ∀ c, (l.map fun i => refl (v i)).prod *ᵥ Xd c = (-L) *ᵥ Xd c := by
  intro h
  have e := congrFun (h 0) (0, 0)
  rw [mulVec_Xd, mulVec_Xd, neg_apply] at e
  have e4 := congrArg (fun z : ℤ => (z : ZMod 4)) e
  simp only [Int.cast_neg] at e4
  have hL := congrFun (congrFun hL4 (0, 0)) (0, 0)
  rw [red4_apply, one_apply_eq] at hL
  rw [hL] at e4
  rcases prod_refl_mod4 hv4 l with h1 | h1
  · have := congrFun (congrFun h1 (0, 0)) (0, 0)
    rw [red4_apply, one_apply_eq] at this
    rw [this] at e4
    exact absurd e4 (by decide)
  · have := congrFun (congrFun h1 (0, 0)) (0, 0)
    rw [red4_apply, red4_apply] at this
    have hS : Smat (0, 0) (0, 0) = 0 := by simp [Smat, refl, jvec, vec2]
    rw [hS] at this
    rw [this] at e4
    exact absurd e4 (by decide)

end Data3

/-! ### Row facts -/

section RowsE3

variable {m : ℕ} {v : Fin m → V4 → ℤ} {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ}

theorem rowHypS3_MSCE (hv : FrameHyp m v) (hE : AdmE v E) (d : Fin 2 → Fin m × Bool → ℤ) :
    RowHypS3 (MSC E (noMark m) d F3) (KstQ m) where
  skew := MSC_skew hE.skew _ d F3_skew
  even x y := by
    have hE := (hE.ehyp hv).even
    rcases x with a | (e | c)
    · rcases y with b | (e | c)
      · exact (hE a.1 b.1).mul_left _
      · exact e.elim
      · simp only [MSC_mf, frSC_inr, even_neg]; exact ⟨d c a.1, by ring⟩
    · exact e.elim
    · rcases y with b | (e | c')
      · simp only [MSC_fm, frSC_inr]; exact ⟨d c b.1, by ring⟩
      · exact e.elim
      · exact ⟨0, by simp [F3]⟩
  act x := by
    obtain ⟨t, ht0, ht⟩ := hE.small hv x.1
    refine ⟨(t, false), ?_, ?_⟩
    · simp only [MSC_mm]
      rw [← abs_ne_zero, abs_B0]; exact abs_ne_zero.2 ht0
    · simp only [MSC_mm]; rw [abs_B0]; simp only [KstQ]; push_cast; exact ht

theorem sum_MSC3E {d : Fin 2 → Fin m × Bool → ℤ} (hd : ∀ c i, d c (i, true) = -d c (i, false))
    (x : ISC (Fin m × Bool) Empty (Fin 2)) :
    ∑ a, MSC E (noMark m) d F3 x (Sum.inl a) = 0 := by
  rcases x with a | (e | c)
  · exact sum_B0_row _ a
  · exact e.elim
  · rw [Fintype.sum_prod_type]
    simp only [MSC_fm, frSC_inr, Fintype.sum_bool]
    rw [sum_finBool]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hd c i]; ring

theorem inc_MSC3E (hv : FrameHyp m v) (hE : AdmE v E) (d : Fin 2 → Fin m × Bool → ℤ) (a : Kp (Fin m × Bool)) :
    2 ≤ ∑ b, pos (MSC E (noMark m) d F3 (Sum.inl a) (Sum.inl b)) := by
  simp only [MSC_mm]
  rw [sum_pos_B0_row]
  have := (hE.ehyp hv).budget a.1
  omega

/-- Mate-constant frozen rows annihilate the main block. -/
theorem QP_MSC3E (d : Fin 2 → Fin m × Bool → ℤ) (f : Empty ⊕ Fin 2) (b : Kp (Fin m × Bool)) :
    ∑ a, MSC E (noMark m) d F3 (Sum.inr f) (Sum.inl a) *
      MSC E (noMark m) d F3 (Sum.inl a) (Sum.inl b) = 0 := by
  rcases f with e | c
  · exact e.elim
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Fintype.sum_bool]
  simp only [MSC_fm, frSC_inr, MSC_mm, B0_true_left]
  ring



end RowsE3

/-! ### The instance -/

section GenericE3

variable {m : ℕ} {v : Fin m → V4 → ℤ} (E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ)

/-- The index type: main component and two data rows. -/
abbrev ISC3 (m : ℕ) := ISC (Fin m × Bool) Empty (Fin 2)

instance instDecidableEqISC3 (m : ℕ) : DecidableEq (ISC3 m) := instDecidableEqSum

/-- The size (the literal arithmetic expression of `eSC3g`'s type). -/
def NSC3of (m : ℕ) : ℕ := m * 2 * 2 + (0 + 2)

/-- **The size**: `4 m + 2`. -/
theorem NSC3of_eq (m : ℕ) : NSC3of m = 4 * m + 2 := by unfold NSC3of; ring

/-- The numbering `ISC3 m ≃ Fin (NSC3of m)` (computable). -/
def eSC3g (m : ℕ) : ISC3 m ≃ Fin (NSC3of m) :=
  (Equiv.sumCongr (eKpTm m)
    ((Equiv.sumCongr (Equiv.equivOfIsEmpty Empty (Fin 0)) (Equiv.refl (Fin 2))).trans finSumFinEquiv)).trans
    finSumFinEquiv

/-- The two-row quiver (computable). -/
def quiverOfSC3E (d : Fin 2 → Fin m × Bool → ℤ) : Mat (NSC3of m) :=
  Matrix.reindex (eSC3g m) (eSC3g m) (scale (lamG (p3 m)) (MSC E (noMark m) d F3))

theorem quiverOfSC3E_skew (hv : FrameHyp m v) (hE : AdmE v E) (d : Fin 2 → Fin m × Bool → ℤ) :
    IsSkew (quiverOfSC3E E d) := by
  intro i j
  have h := (rowHypS3_MSCE hv hE d).skew
  simp only [quiverOfSC3E, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact scale_skew h (p3 m) _ _

lemma ind_MSC3E (hv : FrameHyp m v) {L L' : Matrix V4 V4 ℤ} (h2 : L' * L = 1) (w : Empty ⊕ Fin 2 → ℤ)
    (hw : ∀ a, ∑ f, w f * MSC E (noMark m) (fun c => fRow v (L *ᵥ Y3 c)) F3 (Sum.inr f) (Sum.inl a) = 0) :
    w = 0 := by
  set z : V4 → ℤ := ∑ c, w (Sum.inr c) • Y3 c with hz
  have hrow : fRow v (L *ᵥ z) = 0 := by
    funext t
    have := hw (t, false)
    rw [Fintype.sum_sum_type] at this
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, MSC_fm, frSC_inr] at this
    rw [hz, mulVec_sum, fRow_sum]
    simp only [mulVec_smul, fRow_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have e : ∀ c, w (Sum.inr c) * (2 * fRow v (L *ᵥ Y3 c) t) =
        2 * (w (Sum.inr c) * fRow v (L *ᵥ Y3 c) t) := fun c => by ring
    simp only [e, ← Finset.mul_sum] at this
    linarith
  have hLz : L *ᵥ z = 0 := Frame.fRow_injective hv (by rw [hrow, fRow_zero])
  have hz0 : z = 0 := by
    have : L' *ᵥ (L *ᵥ z) = z := by rw [mulVec_mulVec, h2, one_mulVec]
    rw [← this, hLz, mulVec_zero]
  have a0 := congrFun hz0 (0, 0)
  have a1 := congrFun hz0 (1, 0)
  simp [hz, Y3, Xd, Fin.sum_univ_two, Pi.single_apply] at a0 a1
  funext f
  rcases f with e | c
  · exact e.elim
  fin_cases c
  · simp only [Fin.zero_eta, Pi.zero_apply]; linarith
  · simpa using a1

/-- Rows `f(Y_c)` carried to `f(L' Y_c)` give the rows `f(X_c)` carried to `f(L' X_c)`. -/
lemma rowOrbit_Y3_Xd {D : Matrix (Fin m × Bool) (Fin m × Bool) ℤ} {L : Matrix V4 V4 ℤ} {ks : List (Fin m × Bool)}
    (h : ∀ c, rowAct D ks (fRow v (Y3 c)) = fRow v (L *ᵥ Y3 c)) :
    RowOrbit D (fun c : Fin 2 => fRow v (Xd c)) (fun c => fRow v (L *ᵥ Xd c)) := by
  have r0 : rowAct D ks (fRow v (Xd 0)) = fRow v (L *ᵥ Xd 0) := h 0
  have r1 : rowAct D ks (fRow v (Xd 0 + Xd 1)) = fRow v (L *ᵥ (Xd 0 + Xd 1)) := h 1
  rw [fRow_add, rowAct_add, r0, mulVec_add, fRow_add] at r1
  refine ⟨ks, fun c => ?_⟩
  fin_cases c
  · exact r0
  · exact add_left_cancel r1

variable {E} in
/-- **Two-row membership in the reflection monoid as mutation equivalence of the `4m + 2`-vertex quivers.** -/
theorem refl2_iff_mutEquivSC3E (hv : FrameHyp m v) (hE : AdmE v E) (hinj : ∀ z, E *ᵥ z = 0 → z = 0)
    (hm3 : 3 ≤ m) (hv4 : ∀ i q, ((v i q : ℤ) : ZMod 4) = ((vec2 1 q : ℤ) : ZMod 4))
    (hI : ∃ i₀, v i₀ = vec2 1) (L L' : Matrix V4 V4 ℤ) (h1 : L * L' = 1) (h2 : L' * L = 1)
    (hL4 : red4 L = 1) (hiso : ∀ x y, bil (L *ᵥ x) (L *ᵥ y) = bil x y) :
    (∃ l : List (Fin m), ∀ c, (l.map fun i => refl (v i)).prod *ᵥ Xd c = L *ᵥ Xd c) ↔
      MutEquiv (quiverOfSC3E E fun c => fRow v (Y3 c))
        (quiverOfSC3E E fun c => fRow v (L *ᵥ Y3 c)) := by
  set X : Fin 2 → Fin m × Bool → ℤ := fun c => fRow v (Y3 c) with hX
  set Y : Fin 2 → Fin m × Bool → ℤ := fun c => fRow v (L *ᵥ Y3 c) with hY
  have hEh := hE.ehyp hv
  have hD : Dof E = DmatQ v := hE.dof.trans (DmatQ_eq_Dof v hv).symm
  obtain ⟨i₀, hi₀⟩ := hI
  have hunit : ∀ f, ∃ a, |MSC E (noMark m) X F3 (Sum.inr f) (Sum.inl a)| = 2 := by
    intro f
    rcases f with e | c
    · exact e.elim
    refine ⟨((i₀, false), false), ?_⟩
    simp only [MSC_fm, frSC_inr, hX, fRow, sgn_false, one_mul, hi₀, bil_Y3_one]
    norm_num
  have hnz : ∀ f, ∃ a, MSC E (noMark m) X F3 (Sum.inr f) (Sum.inl a) ≠ 0 := by
    intro f
    obtain ⟨a, ha⟩ := hunit f
    exact ⟨a, fun h0 => by rw [h0] at ha; simp at ha⟩
  rw [quiverOfSC3E, quiverOfSC3E, mutEquiv_reindex_iff,
    gMutEquiv_self_iff3 (rowHypS3_MSCE hv hE X) (rowHypS3_MSCE hv hE Y) hunit
      (sum_MSC3E (fun c i => fRow_anti v _ i)) (inc_MSC3E hv hE X) hnz (QP_MSC3E Y)
      (ind_MSC3E E hv h2) p3_div p3_big p3_pos]
  constructor
  · rintro ⟨l, hl⟩
    have hlY : ∀ c, (l.map fun i => refl (v i)).prod *ᵥ Y3 c = L *ᵥ Y3 c := by
      intro c
      fin_cases c
      · exact hl 0
      · show (l.map fun i => refl (v i)).prod *ᵥ (Xd 0 + Xd 1) = L *ᵥ (Xd 0 + Xd 1)
        rw [mulVec_add, mulVec_add, hl 0, hl 1]
    refine mutEquivFixG_MSC_of_pairs hEh.skew hE.blk noMark_mateAnti (fun e => e.elim) F3_skew
      (fun l' c i => ?_) l.reverse (fun c => ?_)
    · rw [hD, FrameG.rowAct_flatMap_pairOf_fRowG (dhyp_DmatQ v hv)]
      exact fRow_anti v _ i
    · rw [hD, FrameG.rowAct_flatMap_pairOf_fRowG (dhyp_DmatQ v hv), List.reverse_reverse, hlY]
  · intro h
    rcases rowOrbit_pm_of_mutEquivFixG hm3 hEh hinj
      (fun s t hst => by rw [ne_eq, hE.eq_zero_iff]; exact EmatQ_ne_zero hv hst) hE.blk
      (fun i j hij b' => by rw [hE.abs_eq, hE.abs_eq]; exact abs_EmatQ_flip_left hv hij b')
      (fun i j hij b => by rw [hE.abs_eq, hE.abs_eq]; exact abs_EmatQ_flip_right hv hij b) smq
      (fun i j hij b b' => by rw [hE.abs_eq]; exact smq_le hv hij b b')
      (fun i j hij => by simp only [hE.abs_eq]; exact smq_attained hv hij)
      (fun i j k l h => smq_inj h) F3_skew (fun c i => fRow_anti v _ i) h with hro | hro
    · rw [hD] at hro
      obtain ⟨ks, hks⟩ := hro
      exact (frame2_iff hv (dhyp_DmatQ v hv) L L' h1 hiso).1 (rowOrbit_Y3_Xd hks)
    · exfalso
      rw [hD] at hro
      obtain ⟨ks, hks⟩ := hro
      have hks' : ∀ c, rowAct (DmatQ v) ks (fRow v (Y3 c)) = fRow v ((-L) *ᵥ Y3 c) := by
        intro c
        have := hks c
        simp only [hX, hY] at this
        rw [rowAct_neg] at this
        rw [neg_mulVec, fRow_neg', ← this, neg_neg]
      have hisoN : ∀ x y, bil ((-L) *ᵥ x) ((-L) *ᵥ y) = bil x y := by
        intro x y
        rw [neg_mulVec, neg_mulVec, ← hiso x y]
        simp only [bil, Pi.neg_apply]; ring
      obtain ⟨l, hl⟩ := (frame2_iff hv (dhyp_DmatQ v hv) (-L) (-L') (by rw [neg_mul_neg, h1]) hisoN).1
        (rowOrbit_Y3_Xd hks')
      exact neg_not_agree hv4 hL4 l hl

end GenericE3

end Tang
