import QuiverMutation.SmallWild
import QuiverMutation.SlopeRef

/-!
# Small certificates in the wild case, without representation theory

The certificate of `wild_small` is found in the frame of a slope reference `Q₁` of the mutation
class (`slopeRef_exists`, made representation-free by the arrow inequality), whose standard
chamber is an axis chamber (`axis_of_window`). The coordinate and sign bounds come from
`wild_coords`, which uses the standard chamber lemmas of `StdChamber.lean` (Theorem 2 at the
projective section, Corollary 2.3 and the heights of the simple roots, all without the derived
category).
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ} {B : Mat n}

/-- Slope references for any `n`. -/
theorem slopeRef_exists' {Q0 : Mat n} (hskew : IsSkew Q0) (hup : UpperLabelled Q0)
    (hconn : IsConnected Q0) (hwild : IsWild Q0) (sdQ : SpectralData Q0) :
    ∃ (B0 : Mat n) (sd0 : SpectralData B0), IsSkew B0 ∧ UpperLabelled B0 ∧
      IsConnected B0 ∧ IsWild B0 ∧ sd0.ρ = sdQ.ρ ∧ MutEquiv B0 Q0 ∧
      (∀ a b, ratY sd0 b < sd0.ρ ^ 2 * ratY sd0 a) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := pos_of_spectralData sdQ; omega⟩
  obtain ⟨B0, sd0, h1, h2, h3, h4, h5, h6, -, h8⟩ := slopeRef_exists hskew hup hconn hwild sdQ
  exact ⟨B0, sd0, h1, h2, h3, h4, h5, h6, h8⟩

/-- At a slope reference the standard chamber is an axis chamber: `u(τ^m P_i) < u₁ ⟺ m ≤ 0`
for a generic `u₁`. -/
lemma axis_of_window (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B)
    (hwin : ∀ a b, ratY sd b < sd.ρ ^ 2 * ratY sd a) :
    ∃ u1 : ℝ, 0 < u1 ∧ (∀ x, tu sd x ≠ u1) ∧ ∀ x, tu sd x < u1 ↔ x.1 ≤ 0 := by
  have hn : 0 < n := pos_of_spectralData sd
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => tu sd (0, i))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => tu sd (1, i))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hab : tu sd (0, i) < tu sd (1, j) := by
    rw [tu_zero hskew hup, tu_one hskew hup]
    have h := hwin j i
    simp only [ratY] at h
    have hρ2 : 0 < sd.ρ ^ 2 := by have := sd.one_lt; positivity
    rw [inv_mul_lt_iff₀ hρ2]; exact h
  have ha0 : 0 < tu sd (0, i) := tu_pos hskew hup sd _
  have hlo : ∀ m k, m ≤ 0 → tu sd (m, k) ≤ tu sd (0, i) := fun m k h =>
    (tu_mono hskew hup sd h k).trans (hi k (Finset.mem_univ _))
  have hhi : ∀ m k, 1 ≤ m → tu sd (1, j) ≤ tu sd (m, k) := fun m k h =>
    (hj k (Finset.mem_univ _)).trans (tu_mono hskew hup sd h k)
  refine ⟨(tu sd (0, i) + tu sd (1, j)) / 2, by linarith, ?_, ?_⟩
  · rintro ⟨m, k⟩ hx
    rcases le_or_gt m 0 with h | h
    · have := hlo m k h; linarith
    · have := hhi m k (by omega); linarith
  · rintro ⟨m, k⟩
    simp only
    constructor
    · intro hx; by_contra h; push Not at h
      have := hhi m k (by omega); linarith
    · intro h; have := hlo m k h; linarith

set_option maxHeartbeats 400000 in
/-- **Small certificates at a slope reference.** If `Q₁` is a slope reference (its standard chamber
is an axis chamber, `axis_of_window`) and `B'` is in its mutation class, `B'` has a small
certificate with acyclic quiver `Q₁` itself; no representation theory is used. -/
theorem wild_small_at {B' Q1 : Mat n} (hQskew : IsSkew Q1) (hQup : UpperLabelled Q1)
    (hQconn : IsConnected Q1) (hQwild : IsWild Q1) (sd1 : SpectralData Q1)
    (hwin : ∀ a b, ratY sd1 b < sd1.ρ ^ 2 * ratY sd1 a) (hmutQ : MutEquiv Q1 B')
    (hskew' : IsSkew B') {β : ℕ} (hβ : ∀ i j, |B' i j| ≤ β) :
    ∃ c : Certificate n, c.Valid B' ∧ c.B0 = Q1 ∧ (∀ i j, |c.B0 i j| ≤ (wT n β : ℤ)) ∧
      ∀ a i, (|c.r a i| : ℝ) ≤ wR n β := by
  obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, pos_of_spectralData sd1⟩⟩
  have hn : 0 < n := pos_of_spectralData sd1
  obtain ⟨u1, hu1, hu1gen, hu1std⟩ := axis_of_window hQskew hQup sd1 hwin
  -- `B'` is in the mutation class of `Q₁`
  obtain ⟨ks1, π1, hks1⟩ := hmutQ
  -- the seed order of a seed of `Q₁` with exchange matrix `B'`
  have htB : (seedOf Q1 ks1).B = relabel π1 B' := by rw [seedOf_B, hks1]
  obtain ⟨σ0, hgram0, hst0, hgen0, -, hroot0⟩ := seedOrder hQskew hQup ks1
  set σ := σ0.trans π1
  have hU : companionAt (seedOf Q1 ks1).B σ0 = companionAt B' σ := by
    rw [htB]; simp only [companionAt, relabel_relabel]; rfl
  set U := companionAt B' σ
  set wv : Fin n → Vec n := fun a => (seedOf Q1 ks1).cvec (σ0 a)
  set L := colMat wv
  have hUunit : IsUnitri U := companion_isUnitri _
  have hgram : Lᵀ * companion Q1 * L = U := by
    ext a b; rw [transpose_colMat_mul_mul_apply, ← hU]; exact hgram0 a b
  have hcox : coxeter Q1 * L = L * reflProd (U + Uᵀ) simple := by
    have := transport_coxeter hQskew hQup hgram0; rwa [hU] at this
  have hdetL := det_isUnit_of_gram (companion_isUnitri _) hUunit hgram
  have hcharp : (reflProd (U + Uᵀ) simple).charpoly = (coxeter Q1).charpoly :=
    (charpoly_eq_of_conj hdetL hcox).symm
  set B'' := relabel σ B'
  have hβ'' : ∀ i j, |B'' i j| ≤ β := fun i j => hβ _ _
  set c := reflProd (U + Uᵀ) simple with hcdef
  -- the weights of `Q1`
  have htr : trace c ≤ n * (1 + β) ^ n := by
    simp only [Matrix.trace, Matrix.diag]
    calc ∑ i, c i i ≤ ∑ i, |c i i| := Finset.sum_le_sum fun i _ => le_abs_self _
      _ ≤ ∑ _i : Fin n, ((1 + β) ^ n : ℤ) := Finset.sum_le_sum fun i _ => cox_abs_le hβ'' i i
      _ = n * (1 + β) ^ n := by simp
  have hsum := sum_sq_le_trace hQskew hQup
  rw [← trace_eq_of_charpoly_eq hcharp] at hsum
  have hT : ∀ i j, |Q1 i j| ≤ (wT n β : ℤ) :=
    weights_le hQskew (by unfold wT; push_cast; linarith)
  -- the `c`-vectors and their Perron values
  set x : Fin n → Vec n := wv
  have hx : ∀ a, IsRealRoot (cartan Q1) (x a) := hroot0
  have hLx : ∀ a, L *ᵥ simple a = x a := fun a => colMat_mulVec_simple wv a
  set pA : Fin n → ℝ := fun a => ev (ellP sd1) (x a)
  set mA : Fin n → ℝ := fun a => ev (ellM sd1) (x a)
  have hpA0 : ∀ a, pA a ≠ 0 := by
    intro a h
    have := (std_nonvanishing hQskew hQup hQconn hQwild sd1 hu1 hu1gen hu1std (hx a)).1
    rw [pF, ev_neg_fun] at this
    exact this (by rw [show ev (ellP sd1) (x a) = pA a from rfl, h, neg_zero])
  have hmA0 : ∀ a, mA a ≠ 0 := by
    intro a h
    have := (std_nonvanishing hQskew hQup hQconn hQwild sd1 hu1 hu1gen hu1std (hx a)).2
    rw [qF, ev_neg_fun] at this
    exact this (by rw [show ev (ellM sd1) (x a) = mA a from rfl, h, neg_zero])
  obtain ⟨as, -, has⟩ := Finset.exists_max_image Finset.univ (fun a => |pA a|)
    ⟨i0, Finset.mem_univ _⟩
  obtain ⟨bs, -, hbs⟩ := Finset.exists_max_image Finset.univ (fun a => |mA a|)
    ⟨i0, Finset.mem_univ _⟩
  set Mp := |pA as|
  set Mm := |mA bs|
  have hMp : 0 < Mp := abs_pos.2 (hpA0 as)
  have hMm : 0 < Mm := abs_pos.2 (hmA0 bs)
  -- eigen-data in the order frame
  have hdetLR : IsUnit (toReal L).det := by
    rw [toReal, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hdetL.map _
  set Li := (toReal L)⁻¹
  have hLLi : toReal L * Li = 1 := mul_nonsing_inv _ hdetLR
  have hLiL : Li * toReal L = 1 := nonsing_inv_mul _ hdetLR
  have hLc : toReal L * toReal c = toReal (coxeter Q1) * toReal L := by
    rw [← toReal_mul, ← toReal_mul, hcox]
  set ℓ := ellP sd1 ᵥ* toReal L
  set y := Li *ᵥ sd1.yp
  have hℓv : ∀ v, ℓ ⬝ᵥ v = ellP sd1 ⬝ᵥ (toReal L *ᵥ v) := fun v => (dotProduct_mulVec _ _ _).symm
  have hLy : toReal L *ᵥ y = sd1.yp := by rw [mulVec_mulVec, hLLi, one_mulVec]
  have hy : toReal c *ᵥ y = sd1.ρ • y := by
    have e : toReal c = Li * toReal (coxeter Q1) * toReal L := by
      calc toReal c = Li * (toReal L * toReal c) := by rw [← Matrix.mul_assoc, hLiL, Matrix.one_mul]
        _ = _ := by rw [hLc, Matrix.mul_assoc]
    rw [e, ← mulVec_mulVec, ← mulVec_mulVec, hLy, sd1.yp_eig, mulVec_smul]
  have hℓ : (toReal c)ᵀ *ᵥ ℓ = sd1.ρ • ℓ := by
    apply transpose_mulVec_eq_of_left
    intro v
    rw [hℓv, hℓv, mulVec_mulVec, hLc, ← mulVec_mulVec, ellP_coxeter hQskew hQup sd1]
  have hℓy : ℓ ⬝ᵥ y = ellP sd1 ⬝ᵥ sd1.yp := by rw [hℓv, hLy]
  have hℓy0 : ℓ ⬝ᵥ y ≠ 0 := by rw [hℓy]; exact ellP_yp_ne_zero hQskew hQup hQconn hQwild sd1
  have hy0 : y ≠ 0 := fun h => hℓy0 (by rw [h, dotProduct_zero])
  have hℓ0 : ℓ ≠ 0 := fun h => hℓy0 (by rw [h, zero_dotProduct])
  have hsimple : (toReal c).charpoly.rootMultiplicity sd1.ρ = 1 := by
    rw [show toReal c = c.map (Int.castRingHom ℝ) from rfl, Matrix.charpoly_map, hcharp,
      ← Matrix.charpoly_map]
    change (toReal (coxeter Q1)).charpoly.rootMultiplicity _ = 1
    rw [charpoly_toReal_coxeter]; exact sd1.simple
  have hvRs : ∀ a, vR (simple a : Vec n) = Pi.single a 1 := by
    intro a; ext i; simp [vR, simple, Pi.single_apply]
  have hℓa : ∀ a, ℓ a = pA a := by
    intro a
    have h1 : ℓ a = ℓ ⬝ᵥ Pi.single a 1 := by rw [dotProduct_single, mul_one]
    rw [h1, hℓv, ← hvRs, ← vR_mulVec, hLx]
    simp only [pA]; rw [ev_eq_dotProduct]
  have hyU : ∀ b, (y ᵥ* toReal U) b = mA b := by
    intro b
    have hUe : toReal U = (toReal L)ᵀ * toReal (companion Q1) * toReal L := by
      rw [← hgram, toReal_mul, toReal_mul, toReal_transpose]
    have h1 : (y ᵥ* toReal U) b = (y ᵥ* toReal U) ⬝ᵥ Pi.single b 1 := by
      rw [dotProduct_single, mul_one]
    rw [h1, ← dotProduct_mulVec, hUe, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, hLy, ← hvRs, ← vR_mulVec, hLx, dotProduct_mulVec]
    simp only [mA]; rw [ev_eq_dotProduct]; rfl
  -- the scale bounds
  have hKle := K_le hβ'' hsimple hy hy0 hℓ hℓ0 hℓy0 as bs
  rw [show companion B'' = U from rfl, hℓa, hyU, hℓy, abs_mul] at hKle
  have hKge : ∀ a b, Kg n β ≤ |pA a| * |mA b| / |ellP sd1 ⬝ᵥ sd1.yp| := by
    intro a b
    have := K_ge hβ'' hsimple hy hy0 hℓ hℓ0 hℓy0 a b
      (by rw [show companion B'' = U from rfl, hℓa, hyU]; exact mul_ne_zero (hpA0 a) (hmA0 b))
    rwa [show companion B'' = U from rfl, hℓa, hyU, hℓy, abs_mul] at this
  set E := |ellP sd1 ⬝ᵥ sd1.yp|
  have hE : 0 < E := abs_pos.2 (ellP_yp_ne_zero hQskew hQup hQconn hQwild sd1)
  have hp : ∀ a, |pA a| ≤ Mp := fun a => has a (Finset.mem_univ _)
  have hm : ∀ a, |mA a| ≤ Mm := fun a => hbs a (Finset.mem_univ _)
  have hKc0 : 0 < Kc n β := lt_of_lt_of_le (div_pos (mul_pos hMp hMm) hE) hKle
  have hKg0 : 0 < Kg n β := Kg_pos n β hn
  set κ := Kg n β / Kc n β
  have hκ0 : 0 < κ := div_pos hKg0 hKc0
  have hκp : ∀ a, κ * Mp ≤ |pA a| := by
    intro a
    have h1 := hKge a bs
    rw [le_div_iff₀ hE] at h1
    rw [div_le_iff₀ hE] at hKle
    rw [show κ * Mp = Kg n β * Mp / Kc n β by simp only [κ]; ring, div_le_iff₀ hKc0]
    nlinarith [abs_nonneg (pA a)]
  have hκm : ∀ a, κ * Mm ≤ |mA a| := by
    intro a
    have h1 := hKge as a
    rw [le_div_iff₀ hE] at h1
    rw [div_le_iff₀ hE] at hKle
    rw [show κ * Mm = Kg n β * Mm / Kc n β by simp only [κ]; ring, div_le_iff₀ hKc0]
    nlinarith [abs_nonneg (mA a)]
  -- the shifted chamber
  obtain ⟨k, A, hA1, hA2, hcoord, hsign⟩ := wild_coords hQskew hQup hQconn hQwild sd1 hT
    hu1std x hx hMp hMm hp hm hKle
  -- `ρ` and the window
  have hρ1 := sd1.one_lt
  have hρle : sd1.ρ ≤ n * (1 + β) ^ n := by
    have hrow : ∀ i, ∑ j, (|c i j| : ℝ) ≤ n * (1 + β) ^ n := by
      intro i; have := cox_rowsum_le hβ'' i; exact_mod_cast this
    exact (le_abs_self _).trans (abs_eig_le hrow hy hy0)
  have hroot : (c.charpoly.map (algebraMap ℤ ℝ)).IsRoot sd1.ρ := by
    have hr : (toReal c).charpoly.IsRoot sd1.ρ := by
      by_contra h; rw [rootMultiplicity_eq_zero h] at hsimple; exact zero_ne_one hsimple
    rw [show toReal c = c.map (Int.castRingHom ℝ) from rfl, Matrix.charpoly_map] at hr
    rwa [algebraMap_int_eq]
  have hε := rho_sub_one_ge hβ'' hρ1 hroot
  set M0 := wM n β
  set Λ := (n * (1 + β) ^ n : ℝ)
  have hM0 : sd1.ρ ^ 2 < κ * sd1.ρ ^ (2 * M0) := by
    set X := Kc n β / Kg n β * (Λ + 1) ^ (n - 1)
    have hX : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have hM' : M0 = ⌈X⌉₊ + 1 := rfl
    have hpow : 1 + ((2 * ⌈X⌉₊ : ℕ) : ℝ) * (sd1.ρ - 1) ≤ sd1.ρ ^ (2 * ⌈X⌉₊) := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ sd1.ρ - 1 by linarith) (2 * ⌈X⌉₊)
      simpa using this
    have hXe : κ * (X * (sd1.ρ - 1)) ≥ 1 := by
      have : κ * X = (Λ + 1) ^ (n - 1) := by
        simp only [κ, X]; field_simp
      calc κ * (X * (sd1.ρ - 1)) = (sd1.ρ - 1) * (Λ + 1) ^ (n - 1) := by rw [← mul_assoc, this]; ring
        _ ≥ 1 := hε
    have hρm : 0 ≤ sd1.ρ - 1 := by linarith
    have h2 : 1 < κ * sd1.ρ ^ (2 * ⌈X⌉₊) := by
      push_cast at hpow
      have : κ * (2 * ⌈X⌉₊ * (sd1.ρ - 1)) ≥ 2 := by
        have h3 : X * (sd1.ρ - 1) ≤ ⌈X⌉₊ * (sd1.ρ - 1) := mul_le_mul_of_nonneg_right hX hρm
        nlinarith
      nlinarith
    rw [hM', show 2 * (⌈X⌉₊ + 1) = 2 * ⌈X⌉₊ + 2 by ring, pow_add]
    have hρ2 : 0 < sd1.ρ ^ 2 := by positivity
    nlinarith
  -- the least window
  have hκ1 : κ ≤ 1 := by
    have h1 := (hκp i0).trans (hp i0)
    exact le_of_mul_le_mul_right (by linarith : κ * Mp ≤ 1 * Mp) hMp
  obtain ⟨M, hM, hρM0⟩ := least_window hρ1 hκ0 hκ1 ⟨M0, hM0⟩
  have hwin : ∀ a, (∀ m : ℤ, (M : ℤ) ≤ m →
      (0 < sd1.ρ ^ (2 * m) * pA a - A * mA a ↔ 0 < pA a)) ∧
      (∀ m : ℤ, m ≤ -(M : ℤ) → (0 < sd1.ρ ^ (2 * m) * pA a - A * mA a ↔ mA a < 0)) :=
    fun a => window_real hρ1 hκ0 hMp hMm (hp a) (hκp a) (hm a) (hκm a) hA1 hA2 hM
  -- the exponent
  set m : ℤ := if |k| ≤ M then k else if 0 < k then (M : ℤ) else -(M : ℤ)
  have hmM : |m| ≤ M := by
    simp only [m]; split_ifs with h1 h2
    · exact h1
    · simp
    · simp
  have hpat : ∀ a, Nonneg (coxPow (companion_isUnitri Q1) (m - k) *ᵥ x a) ↔ Nonneg (x a) := by
    intro a
    have hk0 : Nonneg (x a) ↔ Nonneg (coxPow (companion_isUnitri Q1) (k - k) *ᵥ x a) := by
      rw [sub_self]; simp [coxPow]
    rw [hk0, hsign a m, hsign a k]
    simp only [m]; split_ifs with h1 h2
    · exact Iff.rfl
    · have hkM : (M : ℤ) ≤ k := by
        rw [abs_of_pos h2] at h1; push Not at h1; exact h1.le
      rw [(hwin a).1 _ le_rfl, (hwin a).1 k hkM]
    · have hkM : k ≤ -(M : ℤ) := by
        push Not at h2
        rw [abs_of_nonpos h2] at h1; push Not at h1; omega
      rw [(hwin a).2 _ le_rfl, (hwin a).2 k hkM]
  -- the certificate
  have hV := companion_isUnitri Q1
  have hLi_int : L * L⁻¹ = 1 := mul_nonsing_inv L hdetL
  have hLi_int' : L⁻¹ * L = 1 := nonsing_inv_mul L hdetL
  set P := L⁻¹ * coxPow hV k with hPdef
  set γ : Fin n → Vec n := fun a => P *ᵥ simple a
  have hcolP : colMat (γ ∘ (Equiv.refl (Fin n))) = P := colMat_cols P
  have hGram : Pᵀ * U * P = companion Q1 := by
    have h1 : (L⁻¹)ᵀ * U * L⁻¹ = companion Q1 := by
      rw [← hgram]
      calc (L⁻¹)ᵀ * (Lᵀ * companion Q1 * L) * L⁻¹ = (L * L⁻¹)ᵀ * companion Q1 * (L * L⁻¹) := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = companion Q1 := by rw [hLi_int]; simp
    calc Pᵀ * U * P = (coxPow hV k)ᵀ * ((L⁻¹)ᵀ * U * L⁻¹) * coxPow hV k := by
          simp only [P, transpose_mul, Matrix.mul_assoc]
      _ = companion Q1 := by rw [h1, coxPow_preserves]
  have hGram' : (colMat (γ ∘ (Equiv.refl (Fin n))))ᵀ * companionAt B' σ *
      colMat (γ ∘ (Equiv.refl (Fin n))) = companion Q1 := by rw [hcolP]; exact hGram
  have hQ0 : quiverOfGram ((colMat (γ ∘ (Equiv.refl (Fin n))))ᵀ * companionAt B' σ *
      colMat (γ ∘ (Equiv.refl (Fin n)))) = Q1 := by rw [hGram', quiverOfGram_companion hQskew]
  set r : Fin n → Vec n := fun a => coxPow hV (m - k) *ᵥ x a
  have hcart : cartan Q1 = companion Q1 + (companion Q1)ᵀ := cartan_eq_companion_add hQskew hQup
  have hrr : ∀ a, IsRealRoot (cartan Q1) (r a) := by
    intro a
    have := isW_coxPow hV (m - k)
    rw [← hcart] at this
    exact this.isRealRoot (hx a)
  have hconj := coxPow_conj (companion_isUnitri B'') hV (L := L) (by
    rw [coxPow_one', coxPow_one_eq hQskew hQup]; exact hcox.symm) m
  have hPe : P * (coxPow hV (m - k) * L) = coxPow (companion_isUnitri (relabel σ B')) m := by
    rw [hPdef, Matrix.mul_assoc, ← Matrix.mul_assoc (coxPow hV k), ← coxPow_add,
      show k + (m - k) = m by ring, ← hconj, ← Matrix.mul_assoc, hLi_int', Matrix.one_mul]
  have hr : ∀ a, colMat (γ ∘ (Equiv.refl (Fin n))) *ᵥ r a =
      (1 : ℤ) • (coxPow (companion_isUnitri (relabel σ B')) m *ᵥ simple a) := by
    intro a
    rw [hcolP, one_smul]
    show P *ᵥ (coxPow hV (m - k) *ᵥ x a) = _
    rw [← hLx, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hPe]
  have hst : StOk (companionAt B' σ) (fun a => if Nonneg (r a) then 1 else -1) := by
    have e : (fun a => if Nonneg (r a) then (1 : ℤ) else -1) =
        fun a => if Nonneg (wv a) then 1 else -1 := by
      funext a; simp only [r]; rw [if_congr (hpat a) rfl rfl]
    rw [e]; have := hst0; rw [hU] at this; exact this
  obtain ⟨τ, hvalid⟩ := theoremA_core hskew' σ (Equiv.refl (Fin n))
    (by rw [hGram']; exact hV) (by rw [hGram']; intro a b hab; simp only [companion, if_neg hab.ne, if_pos hab]; linarith [hQup a b hab]) m 1 (Or.inl rfl) r hr
    (fun a => realRoot_ne_zero hQskew (hrr a))
    (fun a => realRoot_nonneg_or_nonpos _ hQskew (hrr a)) hst (by rw [hQ0]; exact hrr)
  refine ⟨_, hvalid, hQ0, fun i j => ?_, fun a i => ?_⟩
  · show |quiverOfGram _ i j| ≤ _
    rw [hQ0]; exact hT i j
  · -- the rows
    show (|r (τ a) i| : ℝ) ≤ wR n β
    have hρ0 : 0 < sd1.ρ := by linarith
    have hmM' : m.natAbs ≤ M := by
      have := hmM; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
    have hpowM : sd1.ρ ^ m.natAbs ≤ sd1.ρ ^ M := pow_le_pow_right₀ hρ1.le hmM'
    have hρM : sd1.ρ ^ M ≤ Λ ^ 2 * Real.sqrt (Kc n β / Kg n β) := by
      rw [show Kc n β / Kg n β = 1 / κ from (one_div_div _ _).symm]
      exact hρM0.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ0.le hρle 2)
        (Real.sqrt_nonneg _))
    have hbase : (sd1.ρ + 1) / (etaW n (wT n β) / (2 * (1 + etaW n (wT n β)))) *
        Real.sqrt (Kc n β / nuLow n (wT n β)) ≤ wR1 n β := by
      unfold wR1
      have hd := etaW_delta_pos n (wT n β) hn
      have hs := Real.sqrt_nonneg (Kc n β / nuLow n (wT n β))
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith [hρle]) hd.le) hs
    have hb0 : 0 ≤ (sd1.ρ + 1) / (etaW n (wT n β) / (2 * (1 + etaW n (wT n β)))) *
        Real.sqrt (Kc n β / nuLow n (wT n β)) := by
      have hd := etaW_delta_pos n (wT n β) hn
      exact mul_nonneg (div_nonneg (by linarith) hd.le) (Real.sqrt_nonneg _)
    calc (|r (τ a) i| : ℝ) ≤ sd1.ρ ^ m.natAbs *
          ((sd1.ρ + 1) / (etaW n (wT n β) / (2 * (1 + etaW n (wT n β)))) *
            Real.sqrt (Kc n β / nuLow n (wT n β))) := hcoord (τ a) m i
      _ ≤ (Λ ^ 2 * Real.sqrt (Kc n β / Kg n β)) * wR1 n β :=
          mul_le_mul (hpowM.trans hρM) hbase hb0 (mul_nonneg (sq_nonneg Λ) (Real.sqrt_nonneg _))
      _ = wR n β := by unfold wR; rfl



/-- **Small certificates in the wild case.** The certificate is found in the frame of a slope
reference `Q₁` of the mutation class (`slopeRef_exists'`, `wild_small_at`). -/
theorem wild_small {B' : Mat n} (hskew0 : IsSkew B) (hup0 : UpperLabelled B)
    (hconn0 : IsConnected B) (hwild0 : IsWild B) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B = relabel π B') (sd0 : SpectralData B) (hskew' : IsSkew B') {β : ℕ}
    (hβ : ∀ i j, |B' i j| ≤ β) :
    ∃ c : Certificate n, c.Valid B' ∧ (∀ i j, |c.B0 i j| ≤ (wT n β : ℤ)) ∧
      ∀ a i, (|c.r a i| : ℝ) ≤ wR n β := by
  obtain ⟨Q1, sd1, hQskew, hQup, hQconn, hQwild, -, hmutQ, hwin⟩ :=
    slopeRef_exists' hskew0 hup0 hconn0 hwild0 sd0
  obtain ⟨c, hc, -, h1, h2⟩ := wild_small_at hQskew hQup hQconn hQwild sd1 hwin
    (hmutQ.trans (⟨ks, π, hks⟩ : MutEquiv B B')) hskew' hβ
  exact ⟨c, hc, h1, h2⟩

end QuiverMutation
