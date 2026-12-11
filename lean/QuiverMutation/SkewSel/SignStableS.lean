import QuiverMutation.SkewSel.RerootS
import QuiverMutation.SkewSel.PerronLimitS
import QuiverMutation.SkewSel.TransportS

/-!
# Sign-stable seeds and Theorem `select` (existence), for skew-symmetrizable `B⁰`

`IsSymz d B⁰`, `B⁰` upper labelled, connected and wild, `Φ = coxeter B⁰`, `ℓ⁺ = ellPS d sd`.

* `stable_seqS`: a sequence with `x_{m+1} = Φ x_m`, except steps `-[P_i] ↦ [P_i]`, has `Φ^{-m} x_m` eventually
  constant. After an exceptional step the sequence is `Φ^k [P_i]`, which is never `-[P_j]` (`TclassSepS`).
* `stable_dvecS_plus`, `stable_CS_plus`: `Φ^{-m} d(srcRep' m ++ ks)` and `Φ^{-m} C(srcRep' m ++ ks)` are
  eventually constant (TS+, `dvecS_srcRound`; the dual basis determines `C`).
* `signstable_plus_clsS`: a seed with the same exchange matrix whose `c`-vectors have the signs of `ℓ⁺`.
* `select_exists_lambda_clsS`: transport data at an order in `Λ(B')` passing the `λ₊` test.
-/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B0 : Mat n}

lemma ev_negS (φ : Fin n → ℝ) (v : Vec n) : ev (-φ) v = -ev φ v := by
  simp [ev, Finset.sum_neg_distrib]

lemma coxPowS_neg_mul (B : Mat n) (m : ℤ) : coxPowS B (-m) * coxPowS B m = 1 := by
  rw [← coxPowS_add, neg_add_cancel, coxPowS_zero]

lemma coxPowS_mul_neg (B : Mat n) (m : ℤ) : coxPowS B m * coxPowS B (-m) = 1 := by
  rw [← coxPowS_add, add_neg_cancel, coxPowS_zero]

lemma coxeter_mulVec_tclassS (h : IsSymz d B0) (hup : UpperLabelled B0) (k : ℤ) (i : Fin n) :
    coxeter B0 *ᵥ tclassS B0 k i = tclassS B0 (k + 1) i := by
  rw [tclassS, tclassS, ← coxPowS_one_eq h hup, mulVec_mulVec, ← coxPowS_add, add_comm]

/-! ### Stabilization -/

/-- **Stabilization of one column.** -/
theorem stable_seqS (h : IsSymz d B0) (hup : UpperLabelled B0) (hT : TclassSepS B0) (x : ℕ → Vec n)
    (hx : ∀ m, x (m + 1) = coxeter B0 *ᵥ x m ∨
      ∃ i, x m = -projClassS B0 i ∧ x (m + 1) = projClassS B0 i) :
    ∃ (M : ℕ) (w : Vec n), ∀ m, M ≤ m → coxPowS B0 (-(m : ℤ)) *ᵥ x m = w := by
  by_cases hex : ∃ m0 i, x m0 = -projClassS B0 i ∧ x (m0 + 1) = projClassS B0 i
  · obtain ⟨m0, i, -, h1⟩ := hex
    have hk : ∀ k : ℕ, x (m0 + 1 + k) = tclassS B0 k i := by
      intro k
      induction k with
      | zero => simpa [tclassS_zero] using h1
      | succ k ih =>
        rcases hx (m0 + 1 + k) with e | ⟨j, hj, -⟩
        · rw [show m0 + 1 + (k + 1) = m0 + 1 + k + 1 by omega, e, ih,
            coxeter_mulVec_tclassS h hup]
          push_cast; rfl
        · exfalso
          rw [ih, ← tclassS_zero] at hj
          exact hT k 0 i j hj
    refine ⟨m0 + 1, coxPowS B0 (-((m0 + 1 : ℕ) : ℤ)) *ᵥ projClassS B0 i, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [hk, tclassS, mulVec_mulVec, ← coxPowS_add]
    congr 2; push_cast; ring
  · push Not at hex
    have hall : ∀ m : ℕ, x m = coxPowS B0 m *ᵥ x 0 := by
      intro m
      induction m with
      | zero => simp [coxPowS_zero]
      | succ m ih =>
        rcases hx m with e | ⟨i, hi, hi'⟩
        · rw [e, ih, ← coxPowS_one_eq h hup, mulVec_mulVec, ← coxPowS_add]
          push_cast; rw [add_comm]
        · exact absurd hi' (hex m i hi)
    refine ⟨0, x 0, fun m _ => ?_⟩
    rw [hall, mulVec_mulVec, coxPowS_neg_mul, one_mulVec]

/-- `Φ^{-m} d(srcRep' m ++ ks)` is eventually constant. -/
theorem stable_dvecS_plus (h : IsSymz d B0) (hup : UpperLabelled B0) (hT : TclassSepS B0)
    (ks : List (Fin n)) : ∃ (M : ℕ) (w : Fin n → Vec n), ∀ m, M ≤ m → ∀ a,
      coxPowS B0 (-(m : ℤ)) *ᵥ dvecS B0 (srcRep' n m ++ ks) a = w a := by
  have hcol : ∀ a, ∃ (M : ℕ) (w : Vec n), ∀ m, M ≤ m →
      coxPowS B0 (-(m : ℤ)) *ᵥ dvecS B0 (srcRep' n m ++ ks) a = w := by
    intro a
    apply stable_seqS h hup hT
    intro m
    have e : srcRep' n (m + 1) ++ ks = srcRound n ++ (srcRep' n m ++ ks) := by
      rw [srcRep'_succ, List.append_assoc]
    rw [e]
    exact dvecS_srcRound h hup (srcRep' n m ++ ks) a
  choose M w hw using hcol
  exact ⟨Finset.univ.sup M, w, fun m hm a =>
    hw a m (le_trans (Finset.le_sup (f := M) (Finset.mem_univ a)) hm)⟩

/-- `Φ^{-m} C(srcRep' m ++ ks)` is eventually constant. -/
theorem stable_CS_plus (h : IsSymz d B0) (hup : UpperLabelled B0) (hT : TclassSepS B0)
    (ks : List (Fin n)) : ∃ M : ℕ, ∀ m, M ≤ m →
      coxPowS B0 (-(m : ℤ)) * (seedOf B0 (srcRep' n m ++ ks)).C =
        coxPowS B0 (-(M : ℤ)) * (seedOf B0 (srcRep' n M ++ ks)).C := by
  obtain ⟨M, w, hw⟩ := stable_dvecS_plus h hup hT ks
  set U := companionS d B0
  have hY : ∀ m, M ≤ m →
      coxPowS B0 (-(m : ℤ)) * dualBasisS B0 (srcRep' n m ++ ks) = colMat w := by
    intro m hm
    ext r a
    have := congrFun (hw m hm a) r
    rw [show colMat w r a = w a r from rfl, ← this]
    simp [dvecS, mulVec, dotProduct, mul_apply, simple, Pi.single_apply]
  have hkey : ∀ m, M ≤ m → (colMat w)ᵀ * U *
      (coxPowS B0 (-(m : ℤ)) * (seedOf B0 (srcRep' n m ++ ks)).C) = diagonal d := by
    intro m hm
    rw [← hY m hm, transpose_mul]
    calc (dualBasisS B0 (srcRep' n m ++ ks))ᵀ * (coxPowS B0 (-(m : ℤ)))ᵀ * U *
          (coxPowS B0 (-(m : ℤ)) * (seedOf B0 (srcRep' n m ++ ks)).C)
        = (dualBasisS B0 (srcRep' n m ++ ks))ᵀ *
          ((coxPowS B0 (-(m : ℤ)))ᵀ * U * coxPowS B0 (-(m : ℤ))) *
            (seedOf B0 (srcRep' n m ++ ks)).C := by simp only [Matrix.mul_assoc]
      _ = diagonal d := by rw [coxPowS_preserves h, dualBasis_specS h]
  have hdet : ((colMat w)ᵀ * U).det ≠ 0 := by
    intro h0
    have := congrArg det (hkey M le_rfl)
    rw [det_mul, h0, zero_mul, det_diagonal] at this
    exact (Finset.prod_ne_zero_iff.2 fun i _ => (h.1 i).ne') this.symm
  exact ⟨M, fun m hm => eq_of_det_mul_eqS hdet ((hkey m hm).trans (hkey M le_rfl).symm)⟩

/-! ### Sign-stable seeds -/

lemma cvec_isRealRootS (h : IsSymz d B0) (hup : UpperLabelled B0) (ks : List (Fin n)) (a : Fin n) :
    IsRealRoot (cartan B0) ((seedOf B0 ks).cvec a) := by
  obtain ⟨σ, -, -, -, -, hr⟩ := seedOrderS h hup ks
  simpa using hr (σ.symm a)

lemma mulVec_simple_eq_col (M : Mat n) (a : Fin n) : M *ᵥ simple a = fun i => M i a := by
  ext i; simp [mulVec, dotProduct, simple, Pi.single_apply]

/-- **`λ₊`-sign-stable seeds**: some seed with the same exchange matrix has `c`-vectors whose signs are
those of `ℓ⁺`. -/
theorem signstable_plus_clsS (h : IsSymz d B0) (hup : UpperLabelled B0) (hconn : IsConnected B0)
    (hwild : IsWild B0) (sd : SpectralData B0) (ks : List (Fin n)) :
    ∃ ks' : List (Fin n), (seedOf B0 ks').B = (seedOf B0 ks).B ∧
      ∀ a, ev (ellPS d sd) ((seedOf B0 ks').cvec a) ≠ 0 ∧
        (Nonneg ((seedOf B0 ks').cvec a) ↔ 0 < ev (ellPS d sd) ((seedOf B0 ks').cvec a)) := by
  have hT := tclassSepS h hup sd
  have hF := axisFactsS h hup hconn hwild sd
  have hn := pos_of_spectralData sd
  obtain ⟨M, hM⟩ := stable_CS_plus h hup hT ks
  set W := coxPowS B0 (-(M : ℤ)) * (seedOf B0 (srcRep' n M ++ ks)).C with hWdef
  set w : Fin n → Vec n := fun a => W *ᵥ simple a with hwdef
  have hroot : ∀ a, IsRealRoot (cartan B0) (w a) := by
    intro a
    have hc := cvec_isRealRootS h hup (srcRep' n M ++ ks) a
    have : w a = coxPowS B0 (-(M : ℤ)) *ᵥ (seedOf B0 (srcRep' n M ++ ks)).cvec a := by
      simp only [w, W, ← mulVec_mulVec, mulVec_simple_eq_col]; rfl
    rw [this]; exact (isW_coxPowS h hup _).isRealRoot hc
  have hℓ : ∀ a, ev (ellPS d sd) (w a) ≠ 0 := fun a => by
    have := (hF.pq_ne (hroot a)).1
    rwa [pFS, ev_negS, neg_ne_zero] at this
  obtain ⟨K, hK⟩ := eventual_signS h hup hconn hwild sd ⟨0, hn⟩ w hℓ
  set m := M + K
  have hCm : (seedOf B0 (srcRep' n m ++ ks)).C = coxeter B0 ^ m * W := by
    rw [← coxPowS_natCast_eq h hup, ← hM m (by omega), ← Matrix.mul_assoc,
      coxPowS_mul_neg, Matrix.one_mul]
  have hcv : ∀ a, (seedOf B0 (srcRep' n m ++ ks)).cvec a = coxeter B0 ^ m *ᵥ w a := by
    intro a
    rw [show (seedOf B0 (srcRep' n m ++ ks)).cvec a = (seedOf B0 (srcRep' n m ++ ks)).C *ᵥ simple a by
      rw [mulVec_simple_eq_col]; rfl, hCm, ← mulVec_mulVec]
  refine ⟨srcRep' n m ++ ks, ?_, fun a => ?_⟩
  · rw [seedOf_B, seedOf_B, mutateSeq_append, mutateSeq_srcRep'S h hup]
  · have hev : ev (ellPS d sd) (coxeter B0 ^ m *ᵥ w a) = sd.ρ ^ m * ev (ellPS d sd) (w a) := by
      have := ev_pFS_coxPowS h hup sd m (w a)
      rw [coxPowS_natCast_eq h hup, pFS, ev_negS, ev_negS] at this
      rw [zpow_natCast] at this
      linarith
    rw [hcv, hev]
    have hρm : 0 < sd.ρ ^ m := by have := sd.one_lt; positivity
    refine ⟨mul_ne_zero hρm.ne' (hℓ a), ?_⟩
    rw [hK m (by omega) a]
    constructor
    · intro h'; exact mul_pos hρm h'
    · intro h'; exact pos_of_mul_pos_right h' hρm.le

/-! ### Theorem `select`, existence -/

lemma isSymz_of_mutateSeq {B' : Mat n} (hB' : IsSymz d B') {ks : List (Fin n)}
    {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B') : IsSymz (d ∘ π) B0 := by
  have h1 := isSymz_relabel hB' π
  rw [← hks] at h1
  have := h1.mutateSeq ks.reverse
  rwa [← mutateSeq_append, FK.mutateSeq_append_reverse] at this

lemma companionAtS_relabel (d : Fin n → ℤ) (B' : Mat n) (π σ : Equiv.Perm (Fin n)) :
    companionAtS (d ∘ π) (relabel π B') σ = companionAtS d B' (σ.trans π) := by
  simp only [companionAtS, relabel_relabel]; rfl

lemma isWgenS_of_list {B : Mat n} (gs : Fin n → Vec n) (L : List (Fin n)) :
    IsWgenS d B gs ((L.map fun a => reflMatS d B (gs a)).prod) := by
  induction L with
  | nil => exact .one
  | cons a L ih => rw [List.map_cons, List.prod_cons]; exact .mul a ih

/-- **Theorem `select`**, existence, with the passing order in `Λ(B')` (Theorem P): if
`μ_ks B⁰ = relabel π B'` with `IsSymz d B'`, some order `o ∈ Λ(B')` has transport data `L` from `B⁰`
(symmetrizer `d ∘ π`) and passes the `λ₊` test with `λ₊ = ℓ⁺ ∘ L`. -/
theorem select_exists_lambda_clsS {B' : Mat n} (hB' : IsSymz d B') (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) {ks : List (Fin n)}
    {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B') :
    ∃ (o : Equiv.Perm (Fin n)) (L : Mat n), InLambda B' o ∧
      IsTransportS (d ∘ π) B0 (companionAtS d B' o) L ∧
      (∀ a, ev (ellPS (d ∘ π) sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAtS d B' o)
        (fun a => if 0 < ev (ellPS (d ∘ π) sd) (L *ᵥ simple a) then 1 else -1) := by
  have h0 := isSymz_of_mutateSeq hB' hks
  obtain ⟨ks', hB'', hsgn⟩ := signstable_plus_clsS h0 hup hconn hwild sd ks
  obtain ⟨σ0, hgram0, hst0, hgen0, -, hroot0⟩ := seedOrderS h0 hup ks'
  have htB : (seedOf B0 ks').B = relabel π B' := by rw [hB'', seedOf_B, hks]
  have hU : companionAtS (d ∘ π) (seedOf B0 ks').B σ0 = companionAtS d B' (σ0.trans π) := by
    rw [htB, companionAtS_relabel]
  have hΛ : InLambda B' (σ0.trans π) := by
    have hh := thmPS h0 hup ks' hgram0
    rw [htB] at hh
    exact hh.of_relabel
  set L := colMat fun a => (seedOf B0 ks').cvec (σ0 a)
  have hLe : ∀ a, L *ᵥ simple a = (seedOf B0 ks').cvec (σ0 a) := fun a => colMat_mulVec_simple _ a
  have hfun : (fun a => L *ᵥ simple a) = fun a => (seedOf B0 ks').cvec (σ0 a) := funext hLe
  refine ⟨σ0.trans π, L, hΛ, ⟨?_, fun a => ?_, fun k => ?_⟩, fun a => ?_, ?_⟩
  · ext a b; rw [transpose_colMat_mul_mul_apply, ← hU]; exact hgram0 a b
  · rw [hLe]; exact hroot0 a
  · obtain ⟨l, hl⟩ := hgen0 k
    rw [hl, hfun]
    exact isWgenS_of_list (fun a => (seedOf B0 ks').cvec (σ0 a)) l
  · rw [hLe]; exact (hsgn (σ0 a)).1
  · rw [← hU]
    intro a b hab
    have := hst0 a b hab
    simp only [hLe, ← (hsgn (σ0 a)).2, ← (hsgn (σ0 b)).2]
    exact this

end QuiverMutation.SkewSel
