import QuiverMutation.Frames.Effective
import QuiverMutation.SelectExists

/-!
# The two-test criterion at one order

`docs/adjacent-descent/SIMPLE-POLY-PLAN.md` §2. For a skew `B` and an order `σ`, with `U = U(B, σ)`:

* **(i) sign test**: `λ₊ = ℓ⁺ ∘ L` has no zero entry and `StOk(U, η sgn λ₊)` for some `η = ±1`;
* **(ii) root frame**: `L` is a frame of `(U, Q)` for an upper labelled connected wild `Q`.

Results:
* `two_test_sound` (⇐): (i) + (ii) give `mutateSeq ks Q = relabel π B` (so `B` is mutation-acyclic,
  `two_test_mutationAcyclic`). Proof: at a good forward time `M` (`exists_goodPlus`) the rows have the signs of
  `ℓ⁺(L e_k)`, so the test of Theorem A passes at `(M, η)` (`rowsOK_of_goodPlus`), and Theorem A concludes
  (`orbitCertifies_seed`).
* `two_test_complete` (⇒): if `mutateSeq ks B₀ = relabel π B` with `B₀` upper labelled, connected and wild, the
  τ-shift / sign-stable seed lemma (`select_exists_lambda_cls`) gives an order `σ ∈ Λ(B)` and a frame of
  `(U(B, σ), B₀)` passing (i) with `η = 1`.
* `two_test_iff`: the two statements together.
* `sign_test_from_U`, `signTest_iff`: (i) can be checked from `U` alone, with ANY nonzero left `ρ`-eigenvector `λ` of
  `c_U`: `sgn(ℓ⁺ ∘ L) = s · sgn λ` for a global sign `s`, and the zero entries agree. `two_test_iff_U` is the
  criterion in this form.

The order in (⇒) lies in `Λ(B)` (Theorem P, `thmP`, inside `select_exists_lambda_cls`) and passes the `λ₊` sign test,
i.e. it is in the class `O⁺` of the Perron rule.
-/

namespace QuiverMutation.Frames

open Matrix

variable {n : ℕ}

/-- **Theorem A for a certifying frame, with the seed**: `mutateSeq ks Q = relabel π B`. -/
theorem orbitCertifies_seed {B Q L : Mat n} {σ : Equiv.Perm (Fin n)} (hB : IsSkew B) (hskew : IsSkew Q)
    (hup : UpperLabelled Q) (hL : IsFrame (companionAt B σ) Q L) (h : OrbitCertifies B σ Q L) :
    ∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)), mutateSeq ks Q = relabel π B := by
  obtain ⟨m, g, hg, hroots, hne, hsc, hst⟩ := h
  set γ : Fin n → Vec n := fun a => L⁻¹ *ᵥ simple a
  have hγ : colMat (γ ∘ (1 : Equiv.Perm (Fin n))) = L⁻¹ := colMat_cols L⁻¹
  have hG : (colMat (γ ∘ (1 : Equiv.Perm (Fin n))))ᵀ * companionAt B σ * colMat (γ ∘ (1 : Equiv.Perm (Fin n))) =
      companion Q := by rw [hγ]; exact hL.gram_inv
  have hr : ∀ k, colMat (γ ∘ (1 : Equiv.Perm (Fin n))) *ᵥ (g • frameRow B σ L m k) =
      g • (coxPow (companion_isUnitri (relabel σ B)) m *ᵥ simple k) := by
    intro k
    rw [hγ, mulVec_smul, frameRow, mulVec_mulVec, nonsing_inv_mul L hL.det, one_mulVec]
    rfl
  obtain ⟨τ, hv⟩ := theoremA_core hB σ (γ := γ) 1 (by rw [hG]; exact companion_isUnitri Q)
    (by rw [hG]; exact companion_obtuse hup) m g hg (fun k => g • frameRow B σ L m k) hr hne hsc hst
    (by rw [hG, quiverOfGram_companion hskew]; exact hroots)
  obtain ⟨ks, π, hks⟩ := hv.exists_seed
  simp only at hks
  rw [hG, quiverOfGram_companion hskew] at hks
  exact ⟨ks, π, hks⟩

/-- The sign pattern of a real root with a known sign. -/
lemma pattern_of_signed {Q : Mat n} (hskew : IsSkew Q) {x : Vec n} (hx : IsRealRoot (cartan Q) x) {s : ℝ}
    (hs : s ≠ 0) (hsg : SignedAs s x) {η : ℤ} (hη : η = 1 ∨ η = -1) :
    (if Nonneg (η • x) then (1 : ℤ) else -1) = η * sgnZ s := by
  have hx0 := realRoot_ne_zero hskew hx
  have hsc := ST.realRoot_nonneg_or_nonpos hskew hx
  unfold SignedAs at hsg
  unfold sgnZ
  by_cases h : 0 < s
  · rw [if_pos h] at hsg
    rcases hη with rfl | rfl
    · rw [one_smul, if_pos hsg, if_pos h]; ring
    · rw [neg_one_smul, if_neg (by rw [nonneg_neg_iff hx0 hsc]; exact not_not.2 hsg), if_pos h]; ring
  · rw [if_neg h] at hsg
    have hnn : ¬ Nonneg x := fun hn => hx0 (funext fun i => by
      have := hn i; have := hsg i; simp only [Pi.zero_apply]; omega)
    rcases hη with rfl | rfl
    · rw [one_smul, if_neg hnn, if_neg h]; ring
    · rw [neg_one_smul, if_pos ((nonneg_neg_iff hx0 hsc).2 hnn), if_neg h]; ring

section TwoTest

variable {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q) (hconn : IsConnected Q) (hwild : IsWild Q)
  (sd : SpectralData Q)

include hskew hup hconn hwild in
/-- At a good forward time the test of Theorem A passes with the sign pattern `η sgn(ℓ⁺ ∘ L)`. -/
lemma rowsOK_of_goodPlus {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L) {M : ℕ}
    (hM : GoodPlus sd B σ L M) {η : ℤ} (hη : η = 1 ∨ η = -1)
    (hst : StOk (companionAt B σ) (fun k => η * sgnZ (ev (ellP sd) (L *ᵥ simple k)))) :
    RowsOK B σ Q L M η := by
  have hroot : ∀ k, IsRealRoot (cartan Q) (frameRow B σ L M k) := fun k => by
    simpa using frameRow_isRealRoot hskew hup hL M 1 (Or.inl rfl) k
  have hne : ∀ k, ev (ellP sd) (L *ᵥ simple k) ≠ 0 := fun k => by
    have := lamP_ne_zero hskew hup hconn hwild sd hL k; rwa [lamP, vecMul_toReal_apply] at this
  refine ⟨hη, frameRow_isRealRoot hskew hup hL M η hη,
    fun k => realRoot_ne_zero hskew (frameRow_isRealRoot hskew hup hL M η hη k),
    fun k => ST.realRoot_nonneg_or_nonpos hskew (frameRow_isRealRoot hskew hup hL M η hη k), ?_⟩
  have e : (fun k => if Nonneg (η • frameRow B σ L M k) then (1 : ℤ) else -1) =
      fun k => η * sgnZ (ev (ellP sd) (L *ᵥ simple k)) :=
    funext fun k => pattern_of_signed hskew (hroot k) (hne k) (hM k) hη
  rw [e]; exact hst

include hskew hup hconn hwild in
/-- **The two-test criterion, (⇐).** If `L` is a frame of `(U(B, σ), Q)` with `Q` upper labelled, connected and wild,
and `StOk(U, η sgn(ℓ⁺ ∘ L))` for some `η = ±1` (the entries of `ℓ⁺ ∘ L` are never zero, `lamP_ne_zero`), then `B` is
mutation equivalent to `Q`: `mutateSeq ks Q = relabel π B`. -/
theorem two_test_sound {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hB : IsSkew B)
    (hL : IsFrame (companionAt B σ) Q L) {η : ℤ} (hη : η = 1 ∨ η = -1)
    (hst : StOk (companionAt B σ) (fun k => η * sgnZ (ev (ellP sd) (L *ᵥ simple k)))) :
    ∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)), mutateSeq ks Q = relabel π B := by
  obtain ⟨M, hM⟩ := exists_goodPlus hskew hup hconn hwild sd hL
  exact orbitCertifies_seed hB hskew hup hL
    ⟨M, η, rowsOK_of_goodPlus hskew hup hconn hwild sd hL hM hη hst⟩

include hskew hup hconn hwild in
theorem two_test_mutationAcyclic {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hB : IsSkew B)
    (hL : IsFrame (companionAt B σ) Q L) {η : ℤ} (hη : η = 1 ∨ η = -1)
    (hst : StOk (companionAt B σ) (fun k => η * sgnZ (ev (ellP sd) (L *ᵥ simple k)))) :
    MutationAcyclic B := by
  obtain ⟨ks, π, hks⟩ := two_test_sound hskew hup hconn hwild sd hB hL hη hst
  exact mutationAcyclic_of_mutateSeq hup.isAcyclic ks π hks

include hskew hup in
/-- **The sign test from `U` alone.** For any nonzero left `ρ`-eigenvector `λ` of `c_U` and any frame `L`, there is a
global sign `s = ±1` with `ℓ⁺(L e_k) = a λ_k`, `sgn ℓ⁺(L e_k) = s sgn λ_k`, and the zero entries agree. -/
theorem sign_test_from_U {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L)
    {lp : Fin n → ℝ} (hlp0 : lp ≠ 0)
    (hlp : ∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sd.ρ * (lp ⬝ᵥ x)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ k, (ev (ellP sd) (L *ᵥ simple k) ≠ 0 ↔ lp k ≠ 0) ∧
      (lp k ≠ 0 → sgnZ (ev (ellP sd) (L *ᵥ simple k)) = s * sgnZ (lp k)) := by
  obtain ⟨a, ha0, ha⟩ := lamP_line hskew hup sd hL hlp0 hlp
  have hk : ∀ k, ev (ellP sd) (L *ᵥ simple k) = a * lp k := fun k => by
    rw [← vecMul_toReal_apply, ← lamP, ha, Pi.smul_apply, smul_eq_mul]
  refine ⟨sgnZ a, sgnZ_pm a, fun k => ⟨?_, fun h => ?_⟩⟩
  · rw [hk]; exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h => mul_ne_zero ha0 h⟩
  · rw [hk, sgnZ_mul ha0 h]

include hskew hup in
/-- **The sign test (i) in the frame form and in the `U`-only form are equivalent**, for any nonzero left
`ρ`-eigenvector `λ` of `c_U`. -/
theorem signTest_iff {B L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L)
    {lp : Fin n → ℝ} (hlp0 : lp ≠ 0)
    (hlp : ∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sd.ρ * (lp ⬝ᵥ x)) :
    ((∀ k, ev (ellP sd) (L *ᵥ simple k) ≠ 0) ∧ ∃ η : ℤ, (η = 1 ∨ η = -1) ∧
        StOk (companionAt B σ) (fun k => η * sgnZ (ev (ellP sd) (L *ᵥ simple k)))) ↔
      ((∀ k, lp k ≠ 0) ∧ ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ StOk (companionAt B σ) (fun k => η * sgnZ (lp k))) := by
  obtain ⟨s, hs, hsk⟩ := sign_test_from_U hskew hup sd hL hlp0 hlp
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  constructor
  · rintro ⟨hne, η, hη, hst⟩
    have hne' : ∀ k, lp k ≠ 0 := fun k => (hsk k).1.1 (hne k)
    refine ⟨hne', η * s, by rcases hη with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num, ?_⟩
    convert hst using 2 with k
    rw [(hsk k).2 (hne' k), ← mul_assoc]
  · rintro ⟨hne, η, hη, hst⟩
    have hne' : ∀ k, ev (ellP sd) (L *ᵥ simple k) ≠ 0 := fun k => (hsk k).1.2 (hne k)
    refine ⟨hne', η * s, by rcases hη with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num, ?_⟩
    convert hst using 2 with k
    rw [(hsk k).2 (hne k), ← mul_assoc, mul_assoc η, hss, mul_one]

end TwoTest

/-- **The two-test criterion, (⇒).** If `mutateSeq ks B₀ = relabel π B` with `B₀` upper labelled, connected and wild,
there are an order `σ ∈ Λ(B)` and a frame `L` of `(U(B, σ), B₀)` with `ℓ⁺(L e_k) ≠ 0` and `StOk(U, sgn(ℓ⁺ ∘ L))`
(τ-shift / sign-stable seed lemma, `select_exists_lambda_cls`). -/
theorem two_test_complete {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0) (hconn0 : IsConnected B0)
    (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B)
    (sd : SpectralData B0) :
    ∃ (σ : Equiv.Perm (Fin n)) (L : Mat n), InLambda B σ ∧ IsFrame (companionAt B σ) B0 L ∧
      (∀ k, ev (ellP sd) (L *ᵥ simple k) ≠ 0) ∧
      StOk (companionAt B σ) (fun k => sgnZ (ev (ellP sd) (L *ᵥ simple k))) := by
  obtain ⟨o, L, ho, hL, hne, hst⟩ :=
    select_exists_lambda_cls hskew0 hup0 hconn0 hwild0 sd ⟨0, pos_of_spectralData sd⟩ hks
  exact ⟨o, L, ho, ⟨hL.1, hL.2.1⟩, hne, hst⟩

/-- **(⇒) with the sign test read from `U`**: the order `σ ∈ Λ(B)` of `two_test_complete` passes the `λ₊` sign test
for EVERY nonzero left `ρ`-eigenvector `λ` of `c_U` (e.g. Sage's `v₊`), so it lies in the class `O⁺` of the Perron
rule. -/
theorem two_test_complete_U {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B) (sd : SpectralData B0) :
    ∃ (σ : Equiv.Perm (Fin n)) (L : Mat n), InLambda B σ ∧ IsFrame (companionAt B σ) B0 L ∧
      ∀ lp : Fin n → ℝ, lp ≠ 0 →
        (∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
          sd.ρ * (lp ⬝ᵥ x)) →
        (∀ k, lp k ≠ 0) ∧ ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ StOk (companionAt B σ) (fun k => η * sgnZ (lp k)) := by
  obtain ⟨σ, L, hσ, hL, hne, hst⟩ := two_test_complete hskew0 hup0 hconn0 hwild0 hks sd
  refine ⟨σ, L, hσ, hL, fun lp hlp0 hlp => ?_⟩
  exact (signTest_iff hskew0 hup0 sd hL hlp0 hlp).1 ⟨hne, 1, Or.inl rfl, by simpa using hst⟩

/-- **The two-test criterion.** For skew `B`: `B` is mutation equivalent (up to relabelling) to an upper labelled
connected wild quiver iff at some order `σ` there are such a `Q` (with Perron data) and a frame `L` of `(U(B, σ), Q)`
passing the sign test (i). -/
theorem two_test_iff {B : Mat n} (hB : IsSkew B) :
    (∃ (B0 : Mat n) (ks : List (Fin n)) (π : Equiv.Perm (Fin n)), IsSkew B0 ∧ UpperLabelled B0 ∧
        IsConnected B0 ∧ IsWild B0 ∧ mutateSeq ks B0 = relabel π B) ↔
      ∃ (σ : Equiv.Perm (Fin n)) (Q L : Mat n) (sd : SpectralData Q), IsSkew Q ∧ UpperLabelled Q ∧
        IsConnected Q ∧ IsWild Q ∧ IsFrame (companionAt B σ) Q L ∧
        (∀ k, ev (ellP sd) (L *ᵥ simple k) ≠ 0) ∧ ∃ η : ℤ, (η = 1 ∨ η = -1) ∧
          StOk (companionAt B σ) (fun k => η * sgnZ (ev (ellP sd) (L *ᵥ simple k))) := by
  constructor
  · rintro ⟨B0, ks, π, hs, hu, hc, hw, hks⟩
    obtain ⟨sd⟩ := spectralData_nonempty hs hu hc hw
    obtain ⟨σ, L, -, hL, hne, hst⟩ := two_test_complete hs hu hc hw hks sd
    exact ⟨σ, B0, L, sd, hs, hu, hc, hw, hL, hne, 1, Or.inl rfl, by simpa using hst⟩
  · rintro ⟨σ, Q, L, sd, hs, hu, hc, hw, hL, -, η, hη, hst⟩
    obtain ⟨ks, π, hks⟩ := two_test_sound hs hu hc hw sd hB hL hη hst
    exact ⟨Q, ks, π, hs, hu, hc, hw, hks⟩

/-- **The two-test criterion with the sign test read from `U` alone**: (i) uses a nonzero left `ρ`-eigenvector `λ`
of `c_U` (no zero entry, `StOk(U, η sgn λ)`), (ii) a frame of `(U, Q)`. -/
theorem two_test_iff_U {B : Mat n} (hB : IsSkew B) :
    (∃ (B0 : Mat n) (ks : List (Fin n)) (π : Equiv.Perm (Fin n)), IsSkew B0 ∧ UpperLabelled B0 ∧
        IsConnected B0 ∧ IsWild B0 ∧ mutateSeq ks B0 = relabel π B) ↔
      ∃ (σ : Equiv.Perm (Fin n)) (Q L : Mat n) (sd : SpectralData Q) (lp : Fin n → ℝ), IsSkew Q ∧
        UpperLabelled Q ∧ IsConnected Q ∧ IsWild Q ∧ IsFrame (companionAt B σ) Q L ∧
        (∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
          sd.ρ * (lp ⬝ᵥ x)) ∧
        (∀ k, lp k ≠ 0) ∧ ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ StOk (companionAt B σ) (fun k => η * sgnZ (lp k)) := by
  rw [two_test_iff hB]
  constructor
  · rintro ⟨σ, Q, L, sd, hs, hu, hc, hw, hL, hne, hη⟩
    have hlpk : ∀ k, lamP sd L k ≠ 0 := lamP_ne_zero hs hu hc hw sd hL
    have hlp0 : lamP sd L ≠ 0 := by
      obtain ⟨k⟩ : Nonempty (Fin n) := ⟨⟨0, pos_of_spectralData sd⟩⟩
      exact fun h => hlpk k (by rw [h]; rfl)
    have hiff := signTest_iff hs hu sd hL hlp0 (lamP_eig hs hu sd hL)
    exact ⟨σ, Q, L, sd, lamP sd L, hs, hu, hc, hw, hL, lamP_eig hs hu sd hL, hiff.1 ⟨hne, hη⟩⟩
  · rintro ⟨σ, Q, L, sd, lp, hs, hu, hc, hw, hL, hlp, hne, hη⟩
    have hlp0 : lp ≠ 0 := by
      obtain ⟨k⟩ : Nonempty (Fin n) := ⟨⟨0, pos_of_spectralData sd⟩⟩
      exact fun h => hne k (by rw [h]; rfl)
    have hiff := signTest_iff hs hu sd hL hlp0 hlp
    exact ⟨σ, Q, L, sd, hs, hu, hc, hw, hL, (hiff.2 ⟨hne, hη⟩)⟩

end QuiverMutation.Frames
