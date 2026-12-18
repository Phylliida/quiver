import QuiverMutation.Paper.Order.Select
import QuiverMutation.SmallSeed
import QuiverMutation.ConnMut

/-!
# Paper Theorem 4.8 (thm:select): why a good order exists

Suppose the quiver `B` (on `n = m + 1` vertices) is connected and mutation-acyclic, and `S = M(1)`
is indefinite. Then
(a) the largest real root `ρ` of `f` is simple and greater than `1`;
(b) no entry of `z` vanishes (for every nonzero `z` with `M(ρ)z = 0`; such `z` exist), and the
relation defined by `U_*` is acyclic;
(c) every order extending this relation is compatible, passes the sign test, and has a frame
`(E, L)` with `E` connected and `G_E` indefinite.

The proof follows the paper's structure with the library's completeness theorem for the two-test
criterion (`Frames.two_test_complete`, the τ-shift / sign-stable seed lemma) in place of the explicit
sink-reflection rounds of the appendix; Proposition 4.7 (`prop_4_7`) then identifies the companion with
`U_*`.
-/

namespace QuiverMutation.Paper

open Matrix

variable {m : ℕ}

lemma quad_congr {k : ℕ} (P G : Mat k) (x : Fin k → ℝ) :
    x ⬝ᵥ (toReal (Pᵀ * G * P) *ᵥ x) = (toReal P *ᵥ x) ⬝ᵥ (toReal G *ᵥ (toReal P *ᵥ x)) := by
  rw [toReal_mul, toReal_mul, toReal_transpose, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x, vecMul_transpose]

/-- An order in `Λ(B)` with a frame, from a seed (as in `Frames.seed_frame`). -/
lemma seed_order_frame {B Q0 : Mat (m + 1)} (hQs : IsSkew Q0) (hQu : UpperLabelled Q0)
    {ks : List (Fin (m + 1))} {π : Equiv.Perm (Fin (m + 1))} (hks : mutateSeq ks Q0 = relabel π B) :
    ∃ (σ : Equiv.Perm (Fin (m + 1))) (L : Mat (m + 1)), InLambda B σ ∧
      Frames.IsFrame (companionAt B σ) Q0 L := by
  obtain ⟨σ0, hgram0, -, -, -, hroot0⟩ := seedOrder hQs hQu ks
  have htB : (seedOf Q0 ks).B = relabel π B := by rw [seedOf_B, hks]
  have hU : companionAt (seedOf Q0 ks).B σ0 = companionAt B (σ0.trans π) := by
    rw [htB]; simp only [companionAt, relabel_relabel]
  refine ⟨σ0.trans π, colMat fun a => (seedOf Q0 ks).cvec (σ0 a), ?_, ?_, fun a => ?_⟩
  · have hP := thmP hQs hQu ks hgram0
    rw [htB] at hP
    exact hP.of_relabel
  · ext a b; rw [transpose_colMat_mul_mul_apply, ← hU]; exact hgram0 a b
  · rw [colMat_mulVec_simple]; exact hroot0 a

/-- **Theorem 4.8 (thm:select).** For a connected mutation-acyclic quiver `B` on `n = m + 1` vertices
with `S` indefinite there is `ρ` such that:
* (a) `f` is the polynomial `F = f_U` (for any compatible order; here a specific one), `ρ` is its
  largest real root, `ρ` is simple and `ρ > 1`;
* (b) `M(ρ)` has a nonzero kernel vector, and for every nonzero `z` with `M(ρ)z = 0` no entry of `z`
  vanishes and the relation of `U_*` is acyclic (it has no cycle, and a linear order extends it);
* (c) every order extending the relation is compatible, passes the sign test, and has a frame
  `(E, L)` with `E` connected and `G_E` indefinite (`Standing Q`). -/
theorem thm_4_8 {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B) (hma : MutationAcyclic B)
    (hSind : Indefinite (Smat B)) :
    ∃ ρ : ℝ,
      (∃ F : Polynomial ℤ, (∀ t : ℝ, t ≠ 0 → fPen B t = (realP F).eval t) ∧
        IsLargestRealRoot F ρ ∧ 1 < ρ ∧ (realP F).rootMultiplicity ρ = 1) ∧
      (∃ z : Fin (m + 1) → ℝ, z ≠ 0 ∧ pencilM B (Plane.Laurent.coeff B) ρ *ᵥ z = 0) ∧
      ∀ z : Fin (m + 1) → ℝ, z ≠ 0 → pencilM B (Plane.Laurent.coeff B) ρ *ᵥ z = 0 →
        (∀ i, z i ≠ 0) ∧ (∀ i, ¬ Relation.TransGen (UstarRel B z) i i) ∧
        (∃ o : Equiv.Perm (Fin (m + 1)), ∀ i j, UstarRel B z i j → opos o i < opos o j) ∧
        ∀ o : Equiv.Perm (Fin (m + 1)), (∀ i j, UstarRel B z i j → opos o i < opos o j) →
          Compatible B o ∧ PassesSignTest (companionAt B o) ∧
          ∃ Q L : Mat (m + 1), Standing Q ∧ Frames.IsFrame (companionAt B o) Q L := by
  -- an acyclic seed
  obtain ⟨Q0, ks, π, hQs, hQu, hks, hmut⟩ := exists_acyclic_seed hB hma
  obtain ⟨ks', π', he'⟩ := hmut
  have hQc : IsConnected Q0 := isConnected_of_mutateSeq_eq hconn he'
  -- `G_E` is indefinite because `S` is
  obtain ⟨σ0, L0, hΛ0, hL0⟩ := seed_order_frame hQs hQu hks
  obtain ⟨⟨P, -, hSP⟩, hGU, -⟩ := text_4_congr hB hconn ((def_4_1 hB σ0).2 hΛ0) hL0
  have hStand : Standing Q0 := by
    refine ⟨hQs, hQu, hQc, ⟨?_, ⟨Pi.single 0 1, ?_⟩⟩⟩
    · obtain ⟨x, hx⟩ := hSind.1
      refine ⟨toReal L0 *ᵥ (toReal P *ᵥ x), ?_⟩
      rw [hSP, quad_congr, hGU, quad_congr] at hx
      exact hx
    · simp [toReal, dotProduct, mulVec, Pi.single_apply, companion]
  have hwild := hStand.wild
  obtain ⟨sd⟩ := spectralData_nonempty hQs hQu hQc hwild
  -- the order of the two-test criterion
  obtain ⟨σ, L, hσΛ, hL, hne, hst⟩ := Frames.two_test_complete hQs hQu hQc hwild hks sd
  have hσc : Compatible B σ := (def_4_1 hB σ).2 hσΛ
  set U := companionAt B σ
  have hfU : fU U = fU (companion Q0) := eq_3_1_frame (companionAt_isUnitri B σ) hL
  have hPR : PerronRoot U sd.ρ := by
    refine ⟨by rw [hfU]; exact isLargest_of_sd hQs hQu sd, sd.one_lt, ?_⟩
    rw [hfU, realP_fU_companion hQs hQu]; exact sd.simple
  -- a left eigenvector of `c_U` for `ρ`
  obtain ⟨lam, hlam0, hlam⟩ : ∃ v ≠ 0, v ᵥ* (scalar (Fin (m + 1)) sd.ρ - toReal (cU U)) = 0 := by
    rw [exists_vecMul_eq_zero_iff, ← eval_charpoly, ← realP_charpoly,
      ← eq_3_1_charpoly (companionAt_isUnitri B σ)]
    exact hPR.1.1
  have hlamE : lam ᵥ* toReal (cU U) = sd.ρ • lam := by
    rw [vecMul_sub, sub_eq_zero, scalar_apply] at hlam
    rw [← hlam]; funext i; rw [vecMul_diagonal]; simp [mul_comm]
  have hlp : ∀ x, lam ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = sd.ρ * (lam ⬝ᵥ x) := by
    intro x
    rw [← cU_eq_reflProd (companionAt_isUnitri B σ), dotProduct_mulVec, hlamE, smul_dotProduct,
      smul_eq_mul]
  obtain ⟨hnz, η, hη, hstl⟩ :=
    (Frames.signTest_iff hQs hQu sd hL hlam0 hlp).1 ⟨hne, 1, Or.inl rfl, by simpa using hst⟩
  have hpass : PassesSignTest U := ⟨sd.ρ, hPR, lam, hlam0, hlamE, hnz, η, hη, hstl⟩
  refine ⟨sd.ρ, ⟨fU U, fun t ht => text_4_f hB hconn hσc ht, hPR.1, hPR.2.1, hPR.2.2⟩, ?_, ?_⟩
  · -- a kernel vector exists
    have : (pencilM B (Plane.Laurent.coeff B) sd.ρ).det = 0 := by
      have := text_4_f hB hconn hσc (by linarith [sd.one_lt] : sd.ρ ≠ 0)
      rw [fPen] at this; rw [this]; exact hPR.1.1
    exact exists_mulVec_eq_zero_iff.2 this
  intro z hz0 hz
  obtain ⟨hzne, hUstar⟩ := prop_4_7 hB hconn hσc hpass hPR hz0 hz
  have hRσ : ∀ i j, UstarRel B z i j → opos σ i < opos σ j := by
    intro i j ⟨hij, h⟩
    rw [← hUstar, ulab_apply, if_neg hij] at h
    by_contra hc
    exact h (by rw [if_neg hc])
  have hacyc : ∀ i, ¬ Relation.TransGen (UstarRel B z) i i := by
    intro i h
    have key : ∀ a b, Relation.TransGen (UstarRel B z) a b → opos σ a < opos σ b := by
      intro a b hab
      induction hab with
      | single h => exact hRσ _ _ h
      | tail _ h ih => exact ih.trans (hRσ _ _ h)
    exact lt_irrefl _ (key i i h)
  refine ⟨hzne, hacyc, ⟨σ, hRσ⟩, fun o ho => ?_⟩
  obtain ⟨-, -, -, hsame, htrans⟩ := text_4_7 hB (z := z)
  have hso : SameOr B σ o := (hsame σ o hRσ ho).1
  obtain ⟨hfr, hcomp, hsign⟩ := htrans σ o hso
  exact ⟨hcomp.1 hσc, hsign.1 hpass, Q0, L * permP σ o, hStand, hfr Q0 L hL⟩

end QuiverMutation.Paper
