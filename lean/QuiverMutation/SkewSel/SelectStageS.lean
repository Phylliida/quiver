import QuiverMutation.SkewSel.SelectSignsS

/-!
# The SELECT stage for skew-symmetrizable `B'`

`candidatesS B'` (computable from `B'` alone, length `≤ 1`) is `[σ₊]` with
* `o₀ = lambdaOrderS B' 0`, an element of `Λ(B')` (sign pattern of `B'`, `OrderS.lean`);
* `s = perronSignS B' o₀ 0`, the exact signs of the Perron vector of `o₀` (`SelectSignsS.lean`);
* `σ₊ = perronExtS B' o₀ s`, a linear extension of the Perron-rule orientation.

**Theorem `select_stageS`** (species analogue of the library `select_stage`). Let `IsSymz d B'`, `B'` connected,
and `mutateSeq ks B⁰ = relabel π B'` for a connected wild upper labelled `B⁰` with spectral data `sd`
(the symmetrizer of `B⁰` is then `d ∘ π`). Then `σ₊ ∈ candidatesS B'` is a seed order of `B'`: there is
transport data `L` from `B⁰` (`SeedHypsS`: `Lᵀ U₀ L = U(B', σ₊)` with `U₀ = companionS (d ∘ π) B⁰`, real roots,
generation, `det L = ±1`, `Φ L = L Φ_{σ₊}`), and `σ₊` passes the `λ₊` test, both in the `ℓ⁺ ∘ L` form and in the
adjugate-row form (`PassPlusS`).

Proof: as for `select_stage`. `select_exists_lambda_clsS` gives `Λ(B') ≠ ∅`; `fn_wiggleS` and
`transport_of_movesS` transport to `o₀`; `perronSignS_spec` gives a nonzero Perron vector `z` of `o₀` with the
computed signs; `perronNO_clsS` gives a passing order `o` with the Perron-rule orientation; and
`perronExtS_sameOr`, `isTransport_sameOrS`, `stOk_sameOrS` move everything to `σ₊`.
-/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ}

/-- **The `λ₊` test in the form of `cert_stage`**: for every row `r` of `adj(ρI − Φ_in)` with a nonzero entry,
some sign `g` makes `StOk U (g · sgn adj(ρI − Φ_in)_{r ·})` hold. Here `Φ_in = coxeterAtS B' σ`. -/
def PassPlusS (U A : Mat n) (ρ : ℝ) : Prop :=
  ∀ r : Fin n, (∃ a, adjugate (scalar (Fin n) ρ - toReal A) r a ≠ 0) →
    ∃ g : ℤ, (g = 1 ∨ g = -1) ∧
      StOk U (fun k => g * sgnZ (adjugate (scalar (Fin n) ρ - toReal A) r k))

/-- **From the `ℓ⁺ ∘ L` form to the adjugate-row form of the `λ₊` test.** -/
theorem passPlusS_of_stOk {B0 : Mat n} {d0 : Fin n → ℤ} (h0 : IsSymz d0 B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) {L U A : Mat n}
    (hdetL : IsUnit L.det) (hcox : coxeter B0 * L = L * A)
    (hroots : ∀ a, IsRealRoot (cartan B0) (L *ᵥ simple a))
    (hst : StOk U (fun a => if 0 < ev (ellPS d0 sd) (L *ᵥ simple a) then 1 else -1)) :
    PassPlusS U A sd.ρ := by
  intro r ⟨a0, ha0⟩
  obtain ⟨ap, hap⟩ := adj_rowsS h0 hup hconn hwild sd hdetL hcox r
  have hap0 : ap ≠ 0 := by
    intro h'; apply ha0; rw [hap, h', zero_mul]
  refine ⟨sgnZ ap, by unfold sgnZ; split_ifs <;> simp, ?_⟩
  have e : (fun k => sgnZ ap * sgnZ (adjugate (scalar (Fin n) sd.ρ - toReal A) r k)) =
      fun a => if 0 < ev (ellPS d0 sd) (L *ᵥ simple a) then 1 else -1 := by
    funext k
    rw [hap]
    have hx := ell_neS h0 hup hconn hwild sd (hroots k)
    set x := ev (ellPS d0 sd) (L *ᵥ simple k)
    unfold sgnZ
    rcases lt_or_gt_of_ne hap0 with ha | ha <;> rcases lt_or_gt_of_ne hx with hx' | hx'
    · rw [if_neg (not_lt.2 ha.le), if_pos (mul_pos_of_neg_of_neg ha hx'), if_neg (not_lt.2 hx'.le)]; rfl
    · rw [if_neg (not_lt.2 ha.le), if_neg (not_lt.2 (mul_neg_of_neg_of_pos ha hx').le), if_pos hx']; rfl
    · rw [if_pos ha, if_neg (not_lt.2 (mul_neg_of_pos_of_neg ha hx').le), if_neg (not_lt.2 hx'.le)]; rfl
    · rw [if_pos ha, if_pos (mul_pos ha hx'), if_pos hx']; rfl
  rw [e]; exact hst

/-- **The SELECT order** `σ₊` of a skew-symmetrizable `B'`: the computed linear extension of the Perron-rule
orientation of the computed element `o₀` of `Λ(B')`. -/
def plusOrderS {m : ℕ} (B' : Mat (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  perronExtS B' (lambdaOrderS B' 0) (perronSignS B' (lambdaOrderS B' 0) 0)

/-- **The candidate orders of SELECT** (computable): `[σ₊]` for `n ≥ 1`. -/
def candidatesS : {n : ℕ} → Mat n → List (Equiv.Perm (Fin n))
  | 0, _ => []
  | _ + 1, B' => [plusOrderS B']

theorem candidatesS_length_le (B' : Mat n) : (candidatesS B').length ≤ 1 := by
  cases n <;> simp [candidatesS]

/-- **The SELECT stage, skew-symmetrizable** (species analogue of the library `select_stage`). Let
`IsSymz d B'` with `B'` connected, and `mutateSeq ks B⁰ = relabel π B'` for a connected wild acyclic (upper
labelled) `B⁰` with spectral data `sd`. Then some `σ ∈ candidatesS B'` (a list of length `≤ 1`, computed from
`B'` alone) is a seed order: there is transport data `L` from `B⁰` (symmetrizer `d ∘ π`) satisfying
`SeedHypsS` for `U = U(B', σ)`, and `σ` passes the `λ₊` test, in the `ℓ⁺ ∘ L` form and in the adjugate-row
form (`PassPlusS`, with `Φ_in = coxeterAtS B' σ`). -/
theorem select_stageS {B' : Mat n} (hB' : IsSymz d B') (hconn' : IsConnected B') {B0 : Mat n}
    (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0)
    {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B') :
    ∃ σ ∈ candidatesS B', ∃ L : Mat n, SeedHypsS (d ∘ π) d B0 B' σ L ∧
      (∀ a, ev (ellPS (d ∘ π) sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAtS d B' σ)
        (fun a => if 0 < ev (ellPS (d ∘ π) sd) (L *ᵥ simple a) then 1 else -1) ∧
      PassPlusS (companionAtS d B' σ) (coxeterAtS B' σ) sd.ρ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := pos_of_spectralData sd; omega⟩
  have h0 := isSymz_of_mutateSeq hB' hks
  have hprod : ∏ i, d i = ∏ i, (d ∘ π) i := (Equiv.prod_comp π d).symm
  -- `Λ(B')` is nonempty and contains a transported order
  obtain ⟨o1, L1, hΛ1, hL1, -, -⟩ := select_exists_lambda_clsS hB' hup hconn hwild sd hks
  -- the computed element of `Λ(B')` and its transport data
  set o0 := lambdaOrderS B' 0 with ho0def
  have hΛ0 : InLambda B' o0 := lambdaOrderS_inLambda hB' hconn' ⟨o1, hΛ1⟩ 0
  have hmoves := fn_wiggleS hB' o1 o0 fun ℓ w hw => by rw [hΛ1 ℓ w hw, hΛ0 ℓ w hw]
  obtain ⟨L0, hL0⟩ := transport_of_movesS h0 hup hB' hL1 hmoves
  have hS0 := seedHyps_of_transportS h0 hup hB' hprod hL0
  -- the computed Perron signs
  obtain ⟨z, hz, hz0, hsz⟩ := perronSignS_spec hB' h0 hup hconn hwild sd hS0.det hS0.coxeter 0
  -- Theorem `select`: the Perron-rule class passes
  obtain ⟨hnz, o, L, -, hL, hne, hst, hrule⟩ := perronNO_clsS hB' hup hconn hwild sd hks hΛ0 hz hz0
  set s := perronSignS B' o0 0
  have hsign : ∀ v w, (s v = s w ↔ 0 < z v * z w) := by
    intro v w
    simp only [s, hsz]
    rcases lt_or_gt_of_ne (hnz v) with hv | hv <;> rcases lt_or_gt_of_ne (hnz w) with hw | hw
    · simp [sign_neg hv, sign_neg hw, mul_pos_of_neg_of_neg hv hw]
    · simp [sign_neg hv, sign_pos hw, (mul_neg_of_neg_of_pos hv hw).le.not_gt]
    · simp [sign_pos hv, sign_neg hw, (mul_neg_of_pos_of_neg hv hw).le.not_gt]
    · simp [sign_pos hv, sign_pos hw, mul_pos hv hw]
  have hor : ∀ v w, B' v w ≠ 0 → (opos o v < opos o w ↔ Sel.before o0 s v w) := by
    intro v w hvw
    have h1 := hrule v w hvw
    have h2 := hsign v w
    unfold Sel.before
    tauto
  -- the computed linear extension has the orientation of `o`
  have hsame : SameOr B' o (plusOrderS B') := perronExtS_sameOr hB' o0 s hor
  set σ := plusOrderS B'
  set L' := L * colMat fun a => simple (relOrd o σ a)
  have hL' : IsTransportS (d ∘ π) B0 (companionAtS d B' σ) L' := isTransport_sameOrS hsame hL
  have hLe : ∀ a, L' *ᵥ simple a = L *ᵥ simple (relOrd o σ a) := fun a => by
    rw [← mulVec_mulVec, colMat_mulVec_simple]
  have hst' : StOk (companionAtS d B' σ)
      (fun a => if 0 < ev (ellPS (d ∘ π) sd) (L' *ᵥ simple a) then 1 else -1) := by
    simp only [hLe]; exact stOk_sameOrS hsame hst
  have hseed := seedHyps_of_transportS h0 hup hB' hprod hL'
  refine ⟨σ, by simp [candidatesS, σ], L', hseed, fun a => by rw [hLe]; exact hne _, hst', ?_⟩
  exact passPlusS_of_stOk h0 hup hconn hwild sd hseed.det hseed.coxeter hL'.2.1 hst'

end QuiverMutation.SkewSel
