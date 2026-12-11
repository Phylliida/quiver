import QuiverMutation.SkewSel.SignStableS
import QuiverMutation.SkewSel.FrameS
import QuiverMutation.SkewSel.ConjugacyS

/-!
# Theorem `select`: passing implies one-signed, for skew-symmetrizable `B⁰`

`IsSymz d₀ B⁰`, `B⁰` upper labelled, connected and wild; `p = pFS d₀ sd`, `ℓ⁺ = ellPS d₀ sd`.

* `tclassS_inj`, `exists_tclass_depthS`: transjective classes are distinct, so finitely many vectors avoid
  `±Φ^a [P_i]` for `|a|` large.
* `pF_dvec_pos_orS` (class-level Lemma D): an Euler-dual vector of a seed is `-Φ^a [P_i]` with `a ≤ 0`, or has
  `p > 0` (from `dvec_signS`, the signs of transjective classes, and `AxisFactsS.perron`).
* `select_pass_clsS`: if a frame passes the `λ₊` test with sign `g`, its Perron vector `z` has `g z > 0`.
* `isPerronVec_of_chiS`, `perron_lineS`: the vector `z` is a Perron vector of the order, and these form a line.
-/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B0 : Mat n}

/-! ### Transjective classes -/

lemma projClassS_self (B : Mat n) (i : Fin n) : projClassS B i i = 1 := by
  simp [projClassS, mulVec, dotProduct, transpose_apply, simple, Pi.single_apply, companionInv_diag]

lemma projClassS_injective (h : IsSymz d B0) : Function.Injective (projClassS B0) := by
  intro i j e
  have h1 := companionS_transpose_mulVec_projClassS h i
  rw [e, companionS_transpose_mulVec_projClassS h j] at h1
  have := congrFun h1 i
  by_contra hij
  simp [simple, Pi.single_apply, hij] at this
  exact (h.1 i).ne' this.symm

section Tclass

variable (h : IsSymz d B0) (hup : UpperLabelled B0) (hT : TclassSepS B0)
include h hup hT

/-- Distinct transjective vertices have distinct classes. -/
theorem tclassS_inj {a b : ℤ} {i j : Fin n} (e : tclassS B0 a i = tclassS B0 b j) : a = b ∧ i = j := by
  have key : ∀ (a b : ℤ) (i j : Fin n), a < b → tclassS B0 a i ≠ tclassS B0 b j := by
    intro a b i j hab e
    have e' := congrArg (fun v => coxPowS B0 (-a) *ᵥ v) e
    simp only [coxPowS_mulVec_tclassS B0, neg_add_cancel, tclassS_zero] at e'
    have h1 := tclassS_nonpos h hup hT (m := -a + b) (by omega) j i
    rw [← e', projClassS_self] at h1
    omega
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact absurd e (key a b i j hab)
  · refine ⟨rfl, ?_⟩
    have e' := congrArg (fun v => coxPowS B0 (-a) *ᵥ v) e
    simp only [coxPowS_mulVec_tclassS B0, neg_add_cancel, tclassS_zero] at e'
    exact projClassS_injective h e'
  · exact absurd e.symm (key b a j i hab)

/-- **Depth**: finitely many vectors are not `±Φ^{y₁}[P_{y₂}]` once `|y₁| ≥ M`. -/
theorem exists_tclass_depthS {ι : Type*} [Fintype ι] (v : ι → Vec n) :
    ∃ M : ℕ, ∀ a (y : ℤ × Fin n), (y.1 ≤ -(M : ℤ) ∨ (M : ℤ) ≤ y.1) →
      v a ≠ tclassS B0 y.1 y.2 ∧ v a ≠ -tclassS B0 y.1 y.2 := by
  have hfin : ∀ x : Vec n, ∃ b : ℕ, ∀ y : ℤ × Fin n, tclassS B0 y.1 y.2 = x →
      -(b : ℤ) < y.1 ∧ y.1 < b := by
    intro x
    by_cases hx : ∃ y : ℤ × Fin n, tclassS B0 y.1 y.2 = x
    · obtain ⟨y0, hy0⟩ := hx
      refine ⟨y0.1.toNat + (-y0.1).toNat + 1, fun y hy => ?_⟩
      have := (tclassS_inj h hup hT (hy.trans hy0.symm)).1
      omega
    · push Not at hx
      exact ⟨0, fun y hy => absurd hy (hx y)⟩
  choose bnd hbnd using hfin
  set M := Finset.univ.sup fun a => bnd (v a) ⊔ bnd (-v a)
  have hM1 : ∀ a, bnd (v a) ≤ M := fun a =>
    le_trans le_sup_left (Finset.le_sup (f := fun a => bnd (v a) ⊔ bnd (-v a)) (Finset.mem_univ a))
  have hM2 : ∀ a, bnd (-v a) ≤ M := fun a =>
    le_trans le_sup_right (Finset.le_sup (f := fun a => bnd (v a) ⊔ bnd (-v a)) (Finset.mem_univ a))
  refine ⟨M, fun a y hy => ⟨fun e => ?_, fun e => ?_⟩⟩
  · have h1 := hbnd (v a) y e.symm
    have h2 := hM1 a
    omega
  · have h1 := hbnd (-v a) y (by rw [e, neg_neg])
    have h2 := hM2 a
    omega

end Tclass

/-! ### The sign of `p` on Euler-dual vectors -/

lemma vec_eq_zero_of_nonneg_nonposS {v : Vec n} (h1 : Nonneg v) (h2 : Nonpos v) : v = 0 :=
  funext fun i => le_antisymm (h2 i) (h1 i)

/-- **Lemma D, class level**: an Euler-dual vector is minus a preprojective class, or `p > 0` on it. -/
theorem pF_dvec_pos_orS (h : IsSymz d B0) (hup : UpperLabelled B0) (hconn : IsConnected B0)
    (hwild : IsWild B0) (sd : SpectralData B0) (ks : List (Fin n)) (k : Fin n) :
    (∃ (a : ℤ) (i : Fin n), a ≤ 0 ∧ dvecS B0 ks k = -tclassS B0 a i) ∨
      0 < ev (pFS d sd) (dvecS B0 ks k) := by
  have hT := tclassSepS h hup sd
  have hF := axisFactsS h hup hconn hwild sd
  have hroot := dvec_isRealRootS h hup ks k
  have hnz : dvecS B0 ks k ≠ 0 := Skew.realRoot_ne_zero h hroot
  rcases dvec_signS h hup ks k with hn | ⟨i, hi⟩
  · by_cases hex : ∃ (a : ℤ) (i : Fin n),
        dvecS B0 ks k = tclassS B0 a i ∨ dvecS B0 ks k = -tclassS B0 a i
    · obtain ⟨a, i, e | e⟩ := hex
      · by_cases ha : a ≤ 0
        · exact absurd (vec_eq_zero_of_nonneg_nonposS (e ▸ tclassS_nonneg h hup hT ha i) hn) hnz
        · right; rw [e]; exact pFS_tclassS_pos h hup sd a i
      · by_cases ha : a ≤ 0
        · exact Or.inl ⟨a, i, ha, e⟩
        · exfalso
          have hnn : Nonneg (dvecS B0 ks k) := by
            rw [e]; intro x; have := tclassS_nonpos h hup hT (m := a) (by omega) i x
            simp only [Pi.neg_apply]; omega
          exact hnz (vec_eq_zero_of_nonneg_nonposS hnn hn)
    · push Not at hex
      right
      have hpos : PosRoot B0 (-dvecS B0 ks k) :=
        ⟨Skew.realRoot_neg h hroot, fun x => by have := hn x; simp; omega⟩
      have := (hF.perron hpos (fun j a e => (hex j a).2 (by rw [← neg_neg (dvecS B0 ks k), e]))
        (fun j a e => (hex j a).1 (neg_inj.1 e))).1
      rw [ev_neg] at this
      linarith
  · right; rw [hi, ← tclassS_zero]; exact pFS_tclassS_pos h hup sd 0 i

/-! ### Sign bookkeeping -/

/-- The sign `±1` of a real number (`-1` at `0`). -/
noncomputable def sgR (x : ℝ) : ℤ := if 0 < x then 1 else -1

lemma sgR_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : sgR (x * y) = sgR x * sgR y := by
  unfold sgR
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
  · rw [if_pos (mul_pos_of_neg_of_neg hx' hy'), if_neg (not_lt.2 hx'.le), if_neg (not_lt.2 hy'.le)]
    norm_num
  · rw [if_neg (not_lt.2 (mul_neg_of_neg_of_pos hx' hy').le), if_neg (not_lt.2 hx'.le), if_pos hy']
    norm_num
  · rw [if_neg (not_lt.2 (mul_neg_of_pos_of_neg hx' hy').le), if_pos hx', if_neg (not_lt.2 hy'.le)]
    norm_num
  · rw [if_pos (mul_pos hx' hy'), if_pos hx', if_pos hy']; norm_num

lemma sgR_sq {x : ℝ} : sgR x * sgR x = 1 := by unfold sgR; split_ifs <;> norm_num

/-- The sign of `c v` for a real root `v` whose sign is that of `x`. -/
lemma sign_smul_root (h : IsSymz d B0) {v : Vec n} (hv : IsRealRoot (cartan B0) v) {x : ℝ}
    (hvx : Nonneg v ↔ 0 < x) {c : ℤ} (hc : c = 1 ∨ c = -1) :
    (if Nonneg (c • v) then (1 : ℤ) else -1) = c * sgR x := by
  have hnz : v ≠ 0 := Skew.realRoot_ne_zero h hv
  have hsc := realRootS_sign h hv
  have hnotboth : ¬ (Nonneg v ∧ Nonpos v) := fun ⟨h1, h2⟩ => hnz (vec_eq_zero_of_nonneg_nonposS h1 h2)
  have hneg : ∀ y : Vec n, Nonneg (-y) ↔ Nonpos y := fun y =>
    ⟨fun h' i => by have := h' i; simp at this; linarith, fun h' i => by have := h' i; simp; linarith⟩
  unfold sgR
  by_cases hx : 0 < x
  · have hN : Nonneg v := hvx.2 hx
    rcases hc with rfl | rfl
    · simp [hN, hx]
    · rw [neg_one_smul, if_neg (fun h' => hnotboth ⟨hN, (hneg v).1 h'⟩), if_pos hx]; norm_num
  · have hN : ¬ Nonneg v := fun h' => hx (hvx.1 h')
    have hP : Nonpos v := hsc.resolve_left hN
    rcases hc with rfl | rfl
    · simp [hN, hx]
    · rw [neg_one_smul, if_pos ((hneg v).2 hP), if_neg hx]; norm_num

lemma bil_eq_transpose_mulVec (S L : Mat n) (x : Vec n) (b : Fin n) :
    bil S x (L *ᵥ simple b) = ((S * L)ᵀ *ᵥ x) b := by
  rw [transpose_mulVec_apply_eq_dot, bil, ← mulVec_mulVec]

lemma chiR_vR_mulVec (S L : Mat n) (x : Vec n) (z : Fin n → ℝ) :
    chiR S (vR x) (toReal L *ᵥ z) = ∑ b, (bil S x (L *ᵥ simple b) : ℝ) * z b := by
  simp only [chiR, bil_eq_transpose_mulVec, mulVec_mulVec, ← toReal_mul]
  rw [dotProduct_mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  simp [vecMul, mulVec, dotProduct, vR, toReal, transpose_apply, mul_comm]

lemma cvec_bil_selfS (h : IsSymz d B0) (hup : UpperLabelled B0) (ks : List (Fin n)) (k : Fin n) :
    bil (companionS d B0) ((seedOf B0 ks).cvec k) ((seedOf B0 ks).cvec k) = d k := by
  obtain ⟨σ, hgram, -⟩ := seedOrderS h hup ks
  have := hgram (σ.symm k) (σ.symm k)
  simp only [Equiv.apply_symm_apply] at this
  rw [this, companionAtS, companionS_diag]
  simp

/-! ### Theorem `select`: passing implies one-signed -/

/-- **Theorem `select`, passing implies one-signed** (class level). Let `L` be transport data from `B⁰` into
a frame with triangular Gram matrix `U` (positive diagonal). If the frame passes the `λ₊` test with sign `g`
(`λ₊ = κ ℓ⁺ ∘ L` has no zero entry and `StOk(U, g · sgn λ₊)`), then its Perron vector `z`
(`χ_U(z, -) = λ₊`) satisfies `g z_a > 0` for all `a`. For a deep `m` the frame `±Φ^m L` is the family of
`c`-vectors of a seed (`seed_of_frameS`); the Euler-dual basis of `L` is `±Φ^{-m}` of the Euler-dual vectors
of that seed, which have `p > 0` or are minus preprojective classes (`pF_dvec_pos_orS`, excluded by depth). -/
theorem select_pass_clsS (h : IsSymz d B0) (hup : UpperLabelled B0) (hconn : IsConnected B0)
    (hwild : IsWild B0) (sd : SpectralData B0) {U L : Mat n}
    (hUlow : ∀ a b, b < a → U a b = 0) (hUdiag : ∀ a, 0 < U a a)
    (hL : IsTransportS d B0 U L) {κ : ℝ} (hκ : κ ≠ 0) {lp : Fin n → ℝ}
    (hlp : ∀ v : Fin n → ℝ, lp ⬝ᵥ v = κ * (ellPS d sd ⬝ᵥ (toReal L *ᵥ v)))
    (hne : ∀ a, lp a ≠ 0) {g : ℤ} (hg : g = 1 ∨ g = -1)
    (hst : StOk U (fun a => g * (if 0 < lp a then 1 else -1)))
    {z : Fin n → ℝ} (hz : ∀ v : Fin n → ℝ, chiR U z v = lp ⬝ᵥ v) :
    ∀ a, 0 < (g : ℝ) * z a := by
  obtain ⟨hgramL, hrootsL, -⟩ := hL
  have hT := tclassSepS h hup sd
  have hn := pos_of_spectralData sd
  set U0 := companionS d B0 with hU0def
  set w : Fin n → Vec n := fun a => L *ᵥ simple a with hw
  -- (1) `λ₊(e_a) = κ ℓ⁺(w_a)`
  have hlpw : ∀ a, lp a = κ * ev (ellPS d sd) (w a) := by
    intro a
    have h1 := hlp (Pi.single a 1)
    have e1 : lp ⬝ᵥ Pi.single a 1 = lp a := by simp
    have e2 : (Pi.single a (1 : ℝ) : Fin n → ℝ) = vR (simple a) := by
      ext i; simp [vR, simple, Pi.single_apply]
    rw [e1, e2, toReal_mulVec, ← ev_eq_dotProduct] at h1
    exact h1
  have hℓne : ∀ a, ev (ellPS d sd) (w a) ≠ 0 := fun a h' => hne a (by rw [hlpw, h', mul_zero])
  -- determinants and uniqueness
  have hdetU : U.det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular (fun i j (hji : j < i) => hUlow i j hji)]
    exact Finset.prod_ne_zero_iff.2 fun a _ => (hUdiag a).ne'
  have hdetU0 : U0.det ≠ 0 := det_companionS_ne_zero h
  have hdetL : L.det ≠ 0 := by
    intro h0
    apply hdetU
    rw [← hgramL, det_mul, det_mul, h0, mul_zero]
  have hduniq : ∀ x y : Vec n, (∀ b, bil U0 x (w b) = bil U0 y (w b)) → x = y := by
    intro x y hxy
    apply mulVec_inj_of_det_ne (A := (U0 * L)ᵀ)
      (by rw [det_transpose, det_mul]; exact mul_ne_zero hdetU0 hdetL)
    funext b
    rw [← bil_eq_transpose_mulVec, ← bil_eq_transpose_mulVec]
    exact hxy b
  have hpres : ∀ (m : ℤ) (x y : Vec n),
      bil U0 (coxPowS B0 m *ᵥ x) (coxPowS B0 m *ᵥ y) = bil U0 x y := by
    intro m x y
    rw [bil_mulVec_mulVec, coxPowS_preserves h]
  -- (2) signs, from the Perron limit
  obtain ⟨K, hK⟩ := eventual_signS h hup hconn hwild sd ⟨0, hn⟩ w hℓne
  -- (3) the sign `g'`
  set sκ : ℤ := if 0 < κ then 1 else -1 with hsκ
  set g' : ℤ := g * sκ with hg'def
  have hg' : g' = 1 ∨ g' = -1 := by
    rcases hg with rfl | rfl <;> by_cases hk : 0 < κ <;> simp [hg'def, hsκ, hk]
  have hgg : g' * g' = 1 := by rcases hg' with e | e <;> rw [e] <;> norm_num
  -- (4) for `m ≥ K`, the frame `g' Φ^m w` is the family of `c`-vectors of a seed
  have hseed : ∀ m : ℕ, K ≤ m → ∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)),
      ∀ a, (seedOf B0 ks).cvec (ℓ a) = g' • (coxPowS B0 m *ᵥ w a) := by
    intro m hm
    obtain ⟨hVroots, hVgram, hVcox⟩ := frame_powS h hup hUlow hgramL hrootsL (m : ℤ) hg'
    have hstV : StOk U (fun a => if Nonneg (g' • (coxPowS B0 m *ᵥ (L *ᵥ simple a))) then 1 else -1) := by
      intro a b hab
      have hs : ∀ c, (if Nonneg (g' • (coxPowS B0 m *ᵥ (L *ᵥ simple c))) then (1 : ℤ) else -1) =
          g * (if 0 < lp c then 1 else -1) := by
        intro c
        have hroot : IsRealRoot (cartan B0) (coxPowS B0 m *ᵥ w c) :=
          (isW_coxPowS h hup m).isRealRoot (hrootsL c)
        have hsgn : Nonneg (coxPowS B0 m *ᵥ w c) ↔ 0 < ev (ellPS d sd) (w c) := by
          rw [coxPowS_natCast_eq h hup]; exact hK m hm c
        rw [sign_smul_root h hroot hsgn hg', show (if 0 < lp c then (1 : ℤ) else -1) = sgR (lp c) from rfl,
          hlpw c, sgR_mul hκ (hℓne c), hg'def]
        simp only [hsκ, sgR]
        ring
      have := hst a b hab
      simp only [hs]
      exact this
    obtain ⟨ks, ℓ, hℓ⟩ := seed_of_frameS h hup hUlow _ hVroots hVgram hVcox hstV
    exact ⟨ks, ℓ, hℓ⟩
  -- (5) the Euler-dual vectors of the frame, from a seed
  have hdual : ∀ (m : ℕ) (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)),
      (∀ a, (seedOf B0 ks).cvec (ℓ a) = g' • (coxPowS B0 m *ᵥ w a)) →
      ∀ a b, bil U0 (g' • (coxPowS B0 (-(m : ℤ)) *ᵥ dvecS B0 ks (ℓ a))) (w b) =
        if a = b then U a a else 0 := by
    intro m ks ℓ hℓ a b
    have e1 : bil U0 (g' • (coxPowS B0 (-(m : ℤ)) *ᵥ dvecS B0 ks (ℓ a))) (w b) =
        bil U0 (dvecS B0 ks (ℓ a)) ((seedOf B0 ks).cvec (ℓ b)) := by
      rw [hℓ b, bil_zsmul_left, bil_zsmul_right, ← hpres (m : ℤ),
        show coxPowS B0 (m : ℤ) *ᵥ (coxPowS B0 (-(m : ℤ)) *ᵥ dvecS B0 ks (ℓ a)) = dvecS B0 ks (ℓ a) from
          coxPowS_mulVec_cancel B0 _ _]
    rw [e1, bil_dvec_cvecS h ks, diagonal_apply]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, if_pos rfl, ← cvec_bil_selfS h hup ks (ℓ a), hℓ a, bil_zsmul_left,
        bil_zsmul_right, hpres, ← mul_assoc, hgg, one_mul, ← hgramL]
      simp only [w]
      rw [bil_mulVec_mulVec]
      simp [bil, simple, mulVec, dotProduct, Pi.single_apply]
    · rw [if_neg (fun e => hab (ℓ.injective e)), if_neg hab]
  -- (6) the dual basis `D` (from the seed at `K`), depth, and the seed at a deep `m`
  obtain ⟨ksK, ℓK, hℓK⟩ := hseed K le_rfl
  set D : Fin n → Vec n := fun a => g' • (coxPowS B0 (-(K : ℤ)) *ᵥ dvecS B0 ksK (ℓK a)) with hDdef
  have hD : ∀ a b, bil U0 (D a) (w b) = if a = b then U a a else 0 := hdual K ksK ℓK hℓK
  obtain ⟨M, hM⟩ := exists_tclass_depthS h hup hT D
  set m := K + M with hmdef
  obtain ⟨ks, ℓ, hℓ⟩ := hseed m (by omega)
  have hDm : ∀ a, D a = g' • (coxPowS B0 (-(m : ℤ)) *ᵥ dvecS B0 ks (ℓ a)) := by
    intro a
    apply hduniq
    intro b
    rw [hD, hdual m ks ℓ hℓ]
  -- (7) Lemma D and depth: `g' p(D_a) > 0`
  have hρ0 : 0 < sd.ρ := by linarith [sd.one_lt]
  have hpd : ∀ a, 0 < (g' : ℝ) * ev (pFS d sd) (D a) := by
    intro a
    have hgR : (g' : ℝ) * g' = 1 := by exact_mod_cast hgg
    have e1 : (g' : ℝ) * ev (pFS d sd) (D a) =
        sd.ρ ^ (-(m : ℤ)) * ev (pFS d sd) (dvecS B0 ks (ℓ a)) := by
      rw [hDm a, ev_zsmul, ← mul_assoc, hgR, one_mul, ev_pFS_coxPowS h hup sd]
    rcases pF_dvec_pos_orS h hup hconn hwild sd ks (ℓ a) with ⟨b, i, hb, hdb⟩ | hpos
    · exfalso
      have hda : D a = -(g' • tclassS B0 (-(m : ℤ) + b) i) := by
        rw [hDm a, hdb, mulVec_neg, coxPowS_mulVec_tclassS, smul_neg]
      obtain ⟨h1, h2⟩ := hM a (-(m : ℤ) + b, i) (Or.inl (by simp only; omega))
      rcases hg' with e | e <;> rw [e] at hda <;> simp only [one_smul, neg_smul, neg_neg] at hda
      · exact h2 hda
      · exact h1 hda
    · rw [e1]; exact mul_pos (zpow_pos hρ0 _) hpos
  -- (8) the Perron vector: `U_aa z_a = κ ρ p(D_a)`
  have hzL : ∀ y : Fin n → ℝ, chiR U0 (toReal L *ᵥ z) y = κ * (ellPS d sd ⬝ᵥ y) := by
    have hdetLR : IsUnit (toReal L).det := by
      rw [show (toReal L).det = ((L.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
      exact isUnit_iff_ne_zero.2 (by exact_mod_cast hdetL)
    have hUL : toReal U = (toReal L)ᵀ * toReal U0 * toReal L := by
      rw [← hgramL, toReal_mul, toReal_mul, toReal_transpose]
    intro y
    obtain ⟨v, rfl⟩ : ∃ v, toReal L *ᵥ v = y :=
      ⟨(toReal L)⁻¹ *ᵥ y, by rw [mulVec_mulVec, mul_nonsing_inv _ hdetLR, one_mulVec]⟩
    rw [← hlp, ← hz]
    simp only [chiR]
    rw [hUL, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec z, vecMul_transpose]
  have hzd : ∀ a, (U a a : ℝ) * z a = κ * sd.ρ * ev (pFS d sd) (D a) := by
    intro a
    have h1 : chiR U0 (vR (D a)) (toReal L *ᵥ z) = (U a a : ℝ) * z a := by
      rw [chiR_vR_mulVec, Finset.sum_eq_single a]
      · rw [show L *ᵥ simple a = w a from rfl, hD, if_pos rfl]
      · intro b _ hb
        rw [show L *ᵥ simple b = w b from rfl, hD, if_neg (Ne.symm hb)]; simp
      · simp
    rw [← h1, chiR_mulVec_coxeterS h hup, hzL, ellPS_coxeter h hup, ← ev_eq_dotProduct]
    simp only [pFS, ev_negS]; ring
  -- (9) conclusion
  intro a
  have h6 := hpd a
  have hUa : (0 : ℝ) < U a a := by exact_mod_cast hUdiag a
  have key : 0 < (U a a : ℝ) * ((g : ℝ) * z a) := by
    rw [mul_left_comm, hzd a]
    rcases lt_or_gt_of_ne hκ with hk | hk
    · have : (g' : ℝ) = -g := by simp [hg'def, hsκ, not_lt_of_gt hk]
      rw [this] at h6
      nlinarith [mul_pos (neg_pos.2 hk) hρ0]
    · have : (g' : ℝ) = g := by simp [hg'def, hsκ, hk]
      rw [this] at h6
      nlinarith [mul_pos hk hρ0]
  exact pos_of_mul_pos_right key hUa.le

end QuiverMutation.SkewSel
