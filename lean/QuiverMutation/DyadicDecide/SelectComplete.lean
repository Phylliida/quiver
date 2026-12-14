import QuiverMutation.DyadicDecide.PosOrder
import QuiverMutation.DyadicDecide.Select
import QuiverMutation.SelectStage

/-!
# Completeness of `_select` (DYAD2)

`selectD_complete`: let `B` be skew and connected with `mutateSeq ks B₀ = relabel π B` for a connected wild acyclic
upper labelled `B₀`. If `winding_order(B)` returns an order of `Λ(B)` (`windingOrder_complete`, proved separately),
then `selectD B` returns some `(σ, e)` with `exactOrder B σ = some e`, `σ ∈ Λ(B)` and transport data from `B₀` at `σ`.

The proof is that of `select_stage` (`SelectStage.lean`) for Python's choices: the base order `o₀` is Python's winding
order; the signs `zSigns o₀ e₀` are `Sel.perronSign` (the same row and vector), exact and nonzero (`perronSign_spec`,
`perronNO_cls`); Python's Kahn extension induces the Perron-rule orientation (`linExt_sameOr`); both `ExactOrder`s have
type `'wild'` (`exactOrder_complete`); the `λ₊` sign test passes (`lamTest_of`: the computed row is a nonzero multiple
of `ℓ⁺ ∘ L`, `Caps.adj_rows`).
-/

namespace QuiverMutation.Dyadic

open Matrix

variable {n : ℕ}

/-- `Λ(B)` only depends on the orientation. -/
lemma inLambda_sameOr {B : Mat n} (hB : IsSkew B) {o σ : Equiv.Perm (Fin n)} (h : SameOr B o σ)
    (ho : InLambda B o) : InLambda B σ := by
  intro ℓ w hw
  rw [← ho ℓ w hw, wind_eq_sum_eta, wind_eq_sum_eta]
  exact Finset.sum_congr rfl fun i _ => (eta_congr_of_sameOr hB h _ _).symm

/-- The sign test on the signs of `a · x` passes if `StOk` holds for the sign pattern of `x`. -/
lemma lamTest_of {U : Mat n} {s : Fin n → SignType} {x : Fin n → ℝ} {ap : ℝ} (hap : ap ≠ 0)
    (hx : ∀ k, x k ≠ 0) (hs : ∀ k, s k = SignType.sign (ap * x k))
    (hst : StOk U (fun k => if 0 < x k then 1 else -1)) : E2E.A.lamTest U s = true := by
  simp only [E2E.A.lamTest, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  refine ⟨fun k => by rw [hs k]; exact sign_ne_zero.2 (mul_ne_zero hap (hx k)), ?_⟩
  rcases lt_or_gt_of_ne hap with ha | ha
  · right
    convert hst using 2 with k
    rw [hs k]
    rcases lt_or_gt_of_ne (hx k) with h | h
    · rw [sign_pos (mul_pos_of_neg_of_neg ha h)]; simp [E2E.A.sgnOf, not_lt.2 h.le]
    · rw [sign_neg (mul_neg_of_neg_of_pos ha h)]; simp [E2E.A.sgnOf, h]
  · left
    convert hst using 2 with k
    rw [hs k]
    rcases lt_or_gt_of_ne (hx k) with h | h
    · rw [sign_neg (mul_neg_of_pos_of_neg ha h)]; simp [E2E.A.sgnOf, not_lt.2 h.le]
    · rw [sign_pos (mul_pos ha h)]; simp [E2E.A.sgnOf, h]

/-- **Completeness of `_select`** (given that the winding order lies in `Λ(B)`). -/
theorem selectD_complete {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B) {B0 : Mat (m + 1)} (hskew : IsSkew B0)
    (hup : UpperLabelled B0) (hconn0 : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0)
    {ks : List (Fin (m + 1))} {π : Equiv.Perm (Fin (m + 1))} (hks : mutateSeq ks B0 = relabel π B)
    (hW : ∃ o0, Wind.windingOrder B = some o0 ∧ InLambda B o0) :
    ∃ σ e, selectD B = some (σ, e) ∧ exactOrder B σ = some e ∧ InLambda B σ ∧
      ∃ L, IsTransport B0 (companionAt B σ) L := by
  obtain ⟨o1, L1, hΛ1, hL1, -, -⟩ := select_exists_lambda_cls hskew hup hconn0 hwild sd 0 hks
  obtain ⟨o0, hwo, hΛ0⟩ := hW
  have hmoves := fn_wiggle B hB o1 o0 fun ℓ w hw => by rw [hΛ1 ℓ w hw, hΛ0 ℓ w hw]
  have hC : IsSkew (relabel o1 B) := fun i j => by simp only [relabel_apply]; exact hB _ _
  obtain ⟨L0, hL0⟩ := transport_of_moves hskew hup hC hL1 hmoves
  obtain ⟨e0, he0, hU0, hUi0, hrp0, -, -, -, -, -⟩ :=
    exactOrder_complete hskew hup hconn0 hwild sd hL0.1
  -- Python's signs are `Sel.perronSign`
  have hgood : Sel.goodRow (Sel.phiIn B o0) 0 = e0.rp := by
    unfold Sel.goodRow
    rw [hU0] at hrp0
    have : (List.finRange (m + 1)).find? (fun r => (List.finRange (m + 1)).any fun a =>
        Sel.sgnAt (Sel.phiIn B o0) (Sel.adjEntry (LinAlg.adjC (m + 1) (Sel.phiIn B o0)).val r a) != 0) =
        some e0.rp := hrp0
    rw [this]; rfl
  have hzs : zSigns o0 e0 = Sel.perronSign B o0 0 := by
    funext x
    simp only [zSigns, Sel.perronSign, hgood, hU0, hUi0]
    rfl
  obtain ⟨z, hz, hz0, hsz⟩ := Sel.perronSign_spec hskew hup hconn0 hwild sd hL0 0
  obtain ⟨hnz, o, L, hΛo, hL, hne, hst, hrule⟩ := perronNO_cls hskew hup hconn0 hwild sd 0 hB hks hΛ0 hz hz0
  set s := zSigns o0 e0 with hsdef
  have hsz' : ∀ x, s x = SignType.sign (z x) := fun x => by rw [hzs]; exact hsz x
  have hsign : ∀ v w, (s v = s w ↔ 0 < z v * z w) := by
    intro v w
    simp only [hsz']
    rcases lt_or_gt_of_ne (hnz v) with hv | hv <;> rcases lt_or_gt_of_ne (hnz w) with hw | hw
    · simp [sign_neg hv, sign_neg hw, mul_pos_of_neg_of_neg hv hw]
    · simp [sign_neg hv, sign_pos hw, (mul_neg_of_neg_of_pos hv hw).le.not_gt]
    · simp [sign_pos hv, sign_neg hw, (mul_neg_of_pos_of_neg hv hw).le.not_gt]
    · simp [sign_pos hv, sign_pos hw, mul_pos hv hw]
  have hor : ∀ v w, B v w ≠ 0 → (opos o v < opos o w ↔ Sel.before o0 s v w) := by
    intro v w hvw
    have h1 := hrule v w hvw
    have h2 := hsign v w
    unfold Sel.before
    tauto
  have hs0 : ¬ ∃ x, s x = 0 := by
    rintro ⟨x, hx⟩; rw [hsz'] at hx; exact hnz x (sign_eq_zero_iff.1 hx)
  obtain ⟨σ, hσ, hsame⟩ := linExt_sameOr hB o0 s hor
  set L' := L * colMat fun a => simple (relOrd o σ a) with hL'def
  have hL' : IsTransport B0 (companionAt B σ) L' := isTransport_sameOr hsame hL
  have hLe : ∀ a, L' *ᵥ simple a = L *ᵥ simple (relOrd o σ a) := fun a => by
    rw [hL'def, ← mulVec_mulVec, colMat_mulVec_simple]
  have hst' : StOk (companionAt B σ) (fun a => if 0 < ev (ellP sd) (L' *ᵥ simple a) then 1 else -1) := by
    simp only [hLe]; exact stOk_sameOr hsame hst
  obtain ⟨e, he, hU, -, -, -, ⟨a0, ha0⟩, -, -, -⟩ := exactOrder_complete hskew hup hconn0 hwild sd hL'.1
  -- the sign test
  have hUu : IsUnitri e.U := by rw [hU]; exact companion_isUnitri _
  have hgram : L'ᵀ * companion B0 * L' = e.U := by rw [hU]; exact hL'.1
  obtain ⟨⟨ap, hap⟩, -⟩ := Caps.adj_rows hskew hup hconn0 hwild sd hgram hUu
    (coxP hskew hup hgram hUu) e.rp
  have hap0 : ap ≠ 0 := by intro h0; apply ha0; rw [hap, h0, zero_mul]
  have hlam : E2E.A.lamTest e.U (rowSigns e.U e.rp) = true := by
    refine lamTest_of (x := fun k => ev (ellP sd) (L' *ᵥ simple k)) hap0 (fun k => ?_) (fun k => ?_) ?_
    · show ev (ellP sd) (L' *ᵥ simple k) ≠ 0
      rw [hLe]; exact hne _
    · show sgnR e.U (lpPoly e.U e.rp k) = _
      rw [sgnR_eq hskew hup sd hgram hUu, lp_eval sd, hap]
    · rw [hU]; exact hst'
  refine ⟨σ, e, ?_, he, inLambda_sameOr hB hsame hΛo, ⟨L', hL'⟩⟩
  simp only [selectD, hwo, he0]
  rw [if_neg hs0, hσ]
  simp only [he, hlam, if_true]

end QuiverMutation.Dyadic
