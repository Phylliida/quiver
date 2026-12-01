import QuiverMutation.Tang.InstanceSC2

/-!
# The stage-2 instance with a signed pairing matrix (odd `m`)

`Tang/InstanceSC2.lean` uses the pairing matrix `EmatQ v`, whose blocks are oriented by the order on `Fin m`. Its
invertibility (`EmatQ_mulVec_inj`) needs `Even m`, and for odd `m` it genuinely fails: with block-constant signs
the kernel equations split into two `m × m` skew systems (mate-constant and mate-antisymmetric vectors), each
singular for odd `m`. That forced odd normal counts to be padded by a trivial normal (4 extra vertices).

The quiver side only ever uses `|E|` (through `Dof`), skewness and injectivity. So here `E` is any skew matrix with
`|E s t| = |EmatQ v s t|` (`AdmE`), e.g. `EmatS v σ` for a symmetric sign pattern `σ`, and injectivity is a
hypothesis. Random sign patterns make `E` invertible for every odd `m ≥ 5` tested.

* `AdmE`, `AdmE.ehyp`, `AdmE.dof`, `AdmE.small`; `EmatS`, `admE_EmatS`;
* `quiverOfSC2E E d : Mat (NSC2of m)` (computable), **`refl_iff_mutEquivSC2E`**: as `refl_iff_mutEquivSC2m`, with
  `Even m` replaced by `E *ᵥ z = 0 → z = 0`;
* **`mulVec_inj_of_modInv`**: an integer matrix with a left inverse modulo some `p ≥ 2` is injective, and
  `modInvCheck` / `modInvCheck_spec`, a `decide`-friendly form of the hypothesis.
-/

namespace Tang

open QuiverMutation Matrix

/-! ### Admissible pairing matrices -/

section Adm

variable {m : ℕ}

/-- A pairing matrix with the magnitudes of `EmatQ v`: skew, `|E s t| = |EmatQ v s t|`. -/
structure AdmE (v : Fin m → V4 → ℤ) (E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ) : Prop where
  skew : ∀ s t, E t s = -E s t
  abs_eq : ∀ s t, |E s t| = |EmatQ v s t|

variable {v : Fin m → V4 → ℤ} {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ}

lemma AdmE.eq_zero_iff (hE : AdmE v E) (s t : Fin m × Bool) : E s t = 0 ↔ EmatQ v s t = 0 := by
  rw [← abs_eq_zero, hE.abs_eq, abs_eq_zero]

lemma AdmE.ehyp (hv : FrameHyp m v) (hE : AdmE v E) : EHyp E where
  skew := hE.skew
  even s t := by rw [← even_abs, hE.abs_eq, even_abs]; exact (ehyp_EmatQ v hv).even s t
  budget s := by simpa only [hE.abs_eq] using (ehyp_EmatQ v hv).budget s
  conn s t := by
    have := (ehyp_EmatQ v hv).conn s t
    simp only [ne_eq, hE.eq_zero_iff] at this ⊢
    exact this
  card := (ehyp_EmatQ v hv).card

lemma AdmE.dof (hE : AdmE v E) : Dof E = Dof (EmatQ v) := by
  funext s t; simp only [Dof, hE.abs_eq]

lemma AdmE.small (hE : AdmE v E) (hv : FrameHyp m v) (s : Fin m × Bool) :
    ∃ t, E s t ≠ 0 ∧ |E s t| ≤ 4 + 2 * ((m : ℤ) * m) := by
  obtain ⟨t, h0, h1⟩ := EmatQ_small hv s
  exact ⟨t, by rwa [ne_eq, hE.eq_zero_iff], by rwa [hE.abs_eq]⟩

lemma AdmE.blk (hE : AdmE v E) (i : Fin m) (b b' : Bool) : E (i, b) (i, b') = 0 := by
  rw [hE.eq_zero_iff]; exact EmatQ_blk i b b'

variable (v) in
/-- `EmatQ v` with the entry signs changed by `σ`. -/
def EmatS (σ : Fin m × Bool → Fin m × Bool → ℤ) : Matrix (Fin m × Bool) (Fin m × Bool) ℤ :=
  fun s t => σ s t * EmatQ v s t

theorem admE_EmatS (hv : FrameHyp m v) {σ : Fin m × Bool → Fin m × Bool → ℤ}
    (hsym : ∀ s t, σ t s = σ s t) (hpm : ∀ s t, σ s t = 1 ∨ σ s t = -1) : AdmE v (EmatS v σ) where
  skew s t := by
    simp only [EmatS, hsym t s, (ehyp_EmatQ v hv).skew s t]; ring
  abs_eq s t := by
    simp only [EmatS, abs_mul]
    rcases hpm s t with h | h <;> rw [h] <;> simp

end Adm

/-! ### Injectivity from a left inverse modulo `p` -/

section ModInv

/-- **An integer matrix with a left inverse modulo `p ≥ 2` is injective** (infinite descent: a kernel vector is
divisible by `p`, and dividing by `p` gives a smaller kernel vector). -/
theorem mulVec_inj_of_modInv {ι : Type*} [Fintype ι] [DecidableEq ι] (E M : Matrix ι ι ℤ) (p : ℤ)
    (hp : 2 ≤ p) (hM : ∀ i j, p ∣ (M * E) i j - (1 : Matrix ι ι ℤ) i j) :
    ∀ z : ι → ℤ, E *ᵥ z = 0 → z = 0 := by
  set K : Matrix ι ι ℤ := fun i j => ((M * E) i j - (1 : Matrix ι ι ℤ) i j) / p with hKdef
  have hK : M * E = 1 + p • K := by
    ext i j
    simp only [hKdef, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Int.mul_ediv_cancel' (hM i j)]; ring
  suffices H : ∀ N : ℕ, ∀ z : ι → ℤ, ∑ i, (z i).natAbs ≤ N → E *ᵥ z = 0 → z = 0 from
    fun z hz => H _ z le_rfl hz
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro z hN hz
  have h0 : z + p • (K *ᵥ z) = 0 := by
    have := congrArg (M *ᵥ ·) hz
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero, hK, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec] at this
    exact this
  set w : ι → ℤ := -(K *ᵥ z) with hwdef
  have hzw : z = p • w := by
    funext i
    have := congrFun h0 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [hwdef, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    linarith
  have hw : E *ᵥ w = 0 := by
    have hpw : p • (E *ᵥ w) = 0 := by rw [← Matrix.mulVec_smul, ← hzw, hz]
    funext i
    have := congrFun hpw i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rcases mul_eq_zero.1 this with h | h
    · omega
    · exact h
  by_contra hne
  have hwne : w ≠ 0 := by
    intro h; apply hne; rw [hzw, h, smul_zero]
  have hlt : ∑ i, (w i).natAbs < ∑ i, (z i).natAbs := by
    obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hwne
    apply Finset.sum_lt_sum
    · intro i _
      rw [hzw]
      simp only [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul]
      have : 1 ≤ p.natAbs := by omega
      exact Nat.le_mul_of_pos_left _ (by omega)
    · refine ⟨i0, Finset.mem_univ _, ?_⟩
      rw [hzw]
      simp only [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul]
      have h2 : 2 ≤ p.natAbs := by omega
      have h3 : 0 < (w i0).natAbs := Int.natAbs_pos.2 hi0
      nlinarith
  exact hwne (ih _ (lt_of_lt_of_le hlt hN) w le_rfl hw)

/-- A `decide`-friendly check that `M` is a left inverse of `E` modulo `p`. -/
def modInvCheck {n : ℕ} (p : ℤ) (E M : Fin n → Fin n → ℤ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    (((List.finRange n).map fun k => M i k * E k j).sum - (if i = j then 1 else 0)) % p == 0

theorem modInvCheck_spec {n : ℕ} {p : ℤ} {E M : Matrix (Fin n) (Fin n) ℤ} (h : modInvCheck p E M = true)
    (i j : Fin n) : p ∣ (M * E) i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j := by
  simp only [modInvCheck, List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq] at h
  apply Int.dvd_of_emod_eq_zero
  rw [Matrix.mul_apply, Fin.sum_univ_def, Matrix.one_apply]
  exact h i j

end ModInv

/-! ### Row facts for admissible `E` -/

section RowsE

variable {m : ℕ} {v : Fin m → V4 → ℤ} {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ}

theorem rowHypS_MSCE (hv : FrameHyp m v) (hE : AdmE v E) (d : V4 → Fin m × Bool → ℤ) :
    RowHypS (MSC E (noMark m) d FSC2) (KstQ m) (p2 m) where
  skew := MSC_skew hE.skew _ d FSC2_skew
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
      · exact ⟨Int.sign (dIdx c' - dIdx c), by show 2 * _ = _; ring⟩
  act x := by
    obtain ⟨t, ht0, ht⟩ := hE.small hv x.1
    refine ⟨(t, false), ?_, ?_⟩
    · simp only [MSC_mm]
      rw [← abs_ne_zero, abs_B0]; exact abs_ne_zero.2 ht0
    · simp only [MSC_mm]; rw [abs_B0]; simp only [KstQ]; push_cast; exact ht
  fr f := by
    rcases f with e | c
    · exact e.elim
    obtain ⟨g, h, hg, hh, hgh⟩ := FSC2_partner c
    refine ⟨Sum.inr g, Sum.inr h, hg, hh, ?_, p2_odd _⟩
    simp only [p2]
    omega

theorem sum_MSC2E {d : V4 → Fin m × Bool → ℤ} (hd : ∀ c i, d c (i, true) = -d c (i, false))
    (x : ISC (Fin m × Bool) Empty V4) :
    ∑ a, MSC E (noMark m) d FSC2 x (Sum.inl a) = 0 := by
  rcases x with a | (e | c)
  · exact sum_B0_row _ a
  · exact e.elim
  · rw [Fintype.sum_prod_type]
    simp only [MSC_fm, frSC_inr, Fintype.sum_bool]
    rw [sum_finBool]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hd c i]; ring

theorem inc_MSC2E (hv : FrameHyp m v) (hE : AdmE v E) (d : V4 → Fin m × Bool → ℤ) (a : Kp (Fin m × Bool)) :
    2 ≤ ∑ b, pos (MSC E (noMark m) d FSC2 (Sum.inl a) (Sum.inl b)) := by
  simp only [MSC_mm]
  rw [sum_pos_B0_row]
  have := (hE.ehyp hv).budget a.1
  omega

/-- Mate-constant frozen rows annihilate the main block. -/
theorem QP_MSC2E (d : V4 → Fin m × Bool → ℤ) (f : Empty ⊕ V4) (b : Kp (Fin m × Bool)) :
    ∑ a, MSC E (noMark m) d FSC2 (Sum.inr f) (Sum.inl a) *
      MSC E (noMark m) d FSC2 (Sum.inl a) (Sum.inl b) = 0 := by
  rcases f with e | c
  · exact e.elim
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Fintype.sum_bool]
  simp only [MSC_fm, frSC_inr, MSC_mm, B0_true_left]
  ring


end RowsE

/-! ### The instance -/

section GenericE

variable {m : ℕ} {v : Fin m → V4 → ℤ} (E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ)

def quiverOfSC2E (d : V4 → Fin m × Bool → ℤ) : Mat (NSC2of m) :=
  Matrix.reindex (eSC2g m) (eSC2g m) (scale (lamG (p2 m)) (MSC E (noMark m) d FSC2))

theorem quiverOfSC2E_skew (hv : FrameHyp m v) (hE : AdmE v E) (d : V4 → Fin m × Bool → ℤ) :
    IsSkew (quiverOfSC2E E d) := by
  intro i j
  have h := (rowHypS_MSCE hv hE d).skew
  simp only [quiverOfSC2E, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact scale_skew h (p2 m) _ _

lemma ind_MSC2E (hv : FrameHyp m v) {L L' : Matrix V4 V4 ℤ} (h2 : L' * L = 1)
    (w : Empty ⊕ V4 → ℤ)
    (hw : ∀ a, ∑ f, w f * MSC E (noMark m) (fun c => fRow v (L *ᵥ Pi.single c 1)) FSC2
      (Sum.inr f) (Sum.inl a) = 0) : w = 0 := by
  set z : V4 → ℤ := ∑ c, w (Sum.inr c) • (Pi.single c 1 : V4 → ℤ) with hz
  have hrow : fRow v (L *ᵥ z) = 0 := by
    funext t
    have := hw (t, false)
    rw [Fintype.sum_sum_type] at this
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, MSC_fm, frSC_inr] at this
    rw [hz, mulVec_sum, fRow_sum]
    simp only [mulVec_smul, fRow_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have e : ∀ c, w (Sum.inr c) * (2 * fRow v (L *ᵥ Pi.single c 1) t) =
        2 * (w (Sum.inr c) * fRow v (L *ᵥ Pi.single c 1) t) := fun c => by ring
    simp only [e, ← Finset.mul_sum] at this
    linarith
  have hLz : L *ᵥ z = 0 := Frame.fRow_injective hv (by rw [hrow, fRow_zero])
  have hz0 : z = 0 := by
    have : L' *ᵥ (L *ᵥ z) = z := by rw [mulVec_mulVec, h2, one_mulVec]
    rw [← this, hLz, mulVec_zero]
  funext f
  rcases f with e | c
  · exact e.elim
  have := congrFun hz0 c
  simpa [hz, Pi.single_apply, Finset.sum_ite_eq] using this

theorem refl_iff_mutEquivSC2E (hv : FrameHyp m v) (hE : AdmE v E) (hinj : ∀ z, E *ᵥ z = 0 → z = 0)
    (hm3 : 3 ≤ m) (hv4 : ∀ i q, ((v i q : ℤ) : ZMod 4) = ((vec2 1 q : ℤ) : ZMod 4)) (L L' : Matrix V4 V4 ℤ)
    (h1 : L * L' = 1) (h2 : L' * L = 1) (hL4 : red4 L = 1) :
    (∃ l : List (Fin m), (l.map fun i => refl (v i)).prod = L) ↔
      MutEquiv (quiverOfSC2E E fun a => fRow v (Pi.single a 1))
        (quiverOfSC2E E fun a => fRow v (L *ᵥ Pi.single a 1)) := by
  set X : V4 → Fin m × Bool → ℤ := fun a => fRow v (Pi.single a 1) with hX
  set Y : V4 → Fin m × Bool → ℤ := fun a => fRow v (L *ᵥ Pi.single a 1) with hY
  have hEh := hE.ehyp hv
  have hD : Dof E = DmatQ v := hE.dof.trans (DmatQ_eq_Dof v hv).symm
  have hnz : ∀ f, ∃ a, MSC E (noMark m) X FSC2 (Sum.inr f) (Sum.inl a) ≠ 0 := by
    intro f
    rcases f with e | c
    · exact e.elim
    have hne : X c ≠ 0 := by
      intro h0
      have : (Pi.single c 1 : V4 → ℤ) = 0 := by
        apply Frame.fRow_injective hv
        rw [fRow_zero]; exact h0
      have := congrFun this c
      simp at this
    obtain ⟨t, ht⟩ := Function.ne_iff.1 hne
    refine ⟨(t, false), ?_⟩
    simp only [MSC_fm, frSC_inr]
    exact mul_ne_zero (by norm_num) ht
  rw [quiverOfSC2E, quiverOfSC2E, mutEquiv_reindex_iff,
    gMutEquiv_self_iff (rowHypS_MSCE hv hE X) (rowHypS_MSCE hv hE Y)
      (sum_MSC2E (fun c i => fRow_anti v _ i)) (inc_MSC2E hv hE X) hnz (QP_MSC2E Y)
      (ind_MSC2E E hv h2) p2_injective p2_big p2_odd]
  constructor
  · rintro ⟨l, hl⟩
    refine mutEquivFixG_MSC_of_pairs hEh.skew hE.blk noMark_mateAnti (fun e => e.elim) FSC2_skew
      (fun l' c i => ?_) l.reverse (fun c => ?_)
    · rw [hD, FrameG.rowAct_flatMap_pairOf_fRowG (dhyp_DmatQ v hv)]
      exact fRow_anti v _ i
    · rw [hD, FrameG.rowAct_flatMap_pairOf_fRowG (dhyp_DmatQ v hv), List.reverse_reverse, hl]
  · intro h
    rcases rowOrbit_pm_of_mutEquivFixG hm3 hEh hinj
      (fun s t hst => by rw [ne_eq, hE.eq_zero_iff]; exact EmatQ_ne_zero hv hst) hE.blk
      (fun i j hij b' => by rw [hE.abs_eq, hE.abs_eq]; exact abs_EmatQ_flip_left hv hij b')
      (fun i j hij b => by rw [hE.abs_eq, hE.abs_eq]; exact abs_EmatQ_flip_right hv hij b) smq
      (fun i j hij b b' => by rw [hE.abs_eq]; exact smq_le hv hij b b')
      (fun i j hij => by simp only [hE.abs_eq]; exact smq_attained hv hij)
      (fun i j k l h => smq_inj h) FSC2_skew (fun c i => fRow_anti v _ i) h with hro | hro
    · rw [hE.dof] at hro
      exact (frame_iffQ' hv L L' h1 h2).1 hro
    · exfalso
      rw [hE.dof] at hro
      obtain ⟨ks, hks⟩ := hro
      have hro' : RowOrbit (Dof (EmatQ v)) X (fun a => fRow v ((-L) *ᵥ Pi.single a 1)) := by
        refine ⟨ks, fun c => ?_⟩
        show rowAct (Dof (EmatQ v)) ks (X c) = fRow v ((-L) *ᵥ Pi.single c 1)
        have := hks c
        rw [rowAct_neg] at this
        have e2 : fRow v ((-L) *ᵥ Pi.single c 1) = -(Y c) := by rw [neg_mulVec, fRow_neg']
        rw [e2, ← this, neg_neg]
      have hmem := (frame_iffQ' hv (-L) (-L') (by rw [neg_mul_neg, h1])
        (by rw [neg_mul_neg, h2])).1 hro'
      exact neg_not_prod_refl hv4 hL4 hmem

end GenericE

end Tang
