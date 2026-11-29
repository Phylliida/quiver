import QuiverMutation.SelectSigns

/-!
# The SELECT stage: a computable candidate order that is a seed order passing the `λ₊` test

`candidates B'` (computable, length `≤ 1`) is the list `[σ₊]` with
* `o₀ = Sel.lambdaOrder B' 0`: an element of `Λ(B')` (Proposition `windingorder`, `SelectLambda.lean`);
* `s = Sel.perronSign B' o₀ 0`: the exact signs of the Perron vector of `o₀` (`SelectSigns.lean`, through the
  computable exact sign procedure `Exact.signOf`; no oracle argument is needed);
* `σ₊ = Sel.perronExt B' o₀ s`: a linear extension of the Perron-rule orientation (`o₀` with the arrows between
  vertices of opposite sign reversed).

**Theorem `select_stage`.** For skew connected `B'` mutation equivalent (up to relabelling) to a connected wild
acyclic `B⁰` with spectral data `sd`, the order `σ₊ ∈ candidates B'` is a seed order of `B'` in the sense of
`seed_run` / `cert_stage` (`SeedHyps`: transport data `L` from `B⁰` with `Lᵀ U₀ L = U(B', σ₊)`, the Coxeter
conjugation, real roots, generation), and it passes the `λ₊` test, both in the `ℓ⁺ ∘ L` form of
`select_exists_cls` and in the adjugate-row form of `cert_stage` (`PassPlus`).

Proof: `select_exists_lambda_cls` gives `Λ(B') ≠ ∅` and a transported order in it; `fn_wiggle` and
`transport_of_moves` transport to `o₀`; `perronSign_spec` gives a nonzero Perron vector `z` of `o₀` with the
computed signs; `perronNO_cls` (Theorem `select`, class level, Lemma D but no Theorem M) gives a passing
transported order `o` whose orientation is the Perron rule for `z`; `perronExt_sameOr` gives
`SameOr B' o σ₊`; and an order with the same orientation as a passing seed order is one
(`companionAt_sameOr`, `isTransport_sameOr`, `stOk_sameOr`: the companion is conjugated by the permutation
matrix of `o⁻¹σ₊`). So every linear extension of the Perron-rule orientation works, in particular the
computed one.

Theorem 2 (the chain of `≤ n + 1` classes) and Theorem M are not used. Only `λ₊` is needed: the `λ₊` class
always exists (`select_exists_cls`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-! ### Orders with the same orientation -/

/-- The relabelling from `σ` to `o`: `σ a = o (π a)`. -/
def relOrd (o σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := σ.trans o.symm

lemma relOrd_apply (o σ : Equiv.Perm (Fin n)) (a : Fin n) : o (relOrd o σ a) = σ a := by
  simp [relOrd]

lemma relOrd_lt_iff {B' : Mat n} {o σ : Equiv.Perm (Fin n)} (h : SameOr B' o σ) {a b : Fin n}
    (hab : B' (σ a) (σ b) ≠ 0) : relOrd o σ a < relOrd o σ b ↔ a < b := by
  have := h (σ a) (σ b) hab
  simp only [opos, Equiv.symm_apply_apply] at this
  rw [Fin.lt_def, Fin.lt_def]
  exact this

/-- **Same orientation, conjugate companions**: `U(B', σ) = Pᵀ U(B', o) P` entrywise, `P` the permutation
`relOrd o σ`. -/
lemma companionAt_sameOr {B' : Mat n} {o σ : Equiv.Perm (Fin n)} (h : SameOr B' o σ) (a b : Fin n) :
    companionAt B' σ a b = companionAt B' o (relOrd o σ a) (relOrd o σ b) := by
  simp only [companionAt, companion, relabel_apply, relOrd_apply]
  by_cases hab : a = b
  · subst hab; simp
  have hne : relOrd o σ a ≠ relOrd o σ b := fun e => hab ((relOrd o σ).injective e)
  rw [if_neg hab, if_neg hne]
  by_cases h0 : B' (σ a) (σ b) = 0
  · simp [h0]
  by_cases hlt : a < b
  · rw [if_pos hlt, if_pos ((relOrd_lt_iff h h0).2 hlt)]
  · rw [if_neg hlt, if_neg (fun h' => hlt ((relOrd_lt_iff h h0).1 h'))]

/-- Transport data survive a change of order with the same orientation. -/
theorem isTransport_sameOr {B0 B' L : Mat n} {o σ : Equiv.Perm (Fin n)} (h : SameOr B' o σ)
    (hL : IsTransport B0 (companionAt B' o) L) :
    IsTransport B0 (companionAt B' σ) (L * colMat fun a => simple (relOrd o σ a)) := by
  obtain ⟨hgram, hroots, hgen⟩ := hL
  set π := relOrd o σ
  set P := colMat fun c => simple (π c)
  have hP : ∀ c, (L * P) *ᵥ simple c = L *ᵥ simple (π c) := by
    intro c; rw [← mulVec_mulVec, colMat_mulVec_simple]
  refine ⟨?_, fun c => by rw [hP]; exact hroots _, fun k => ?_⟩
  · calc (L * P)ᵀ * companion B0 * (L * P) = Pᵀ * (Lᵀ * companion B0 * L) * P := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = Pᵀ * companionAt B' o * P := by rw [hgram]
      _ = _ := by
          ext x y
          rw [transpose_colMat_mul_mul_apply, companionAt_sameOr h]
          simp [bil, simple, mulVec, dotProduct, Pi.single_apply, π]
  · have hfun : (fun c => (L * P) *ᵥ simple c) = fun c => L *ᵥ simple (π c) := funext hP
    rw [hfun]
    refine IsWgen.of_gens (fun b => ?_) (hgen k)
    have := IsWgen.gen (S := cartan B0) (gs := fun c => L *ᵥ simple (π c)) (π.symm b)
    simp only [Equiv.apply_symm_apply] at this
    exact this

/-- The test `StOk` survives a change of order with the same orientation. -/
theorem stOk_sameOr {B' : Mat n} {o σ : Equiv.Perm (Fin n)} (h : SameOr B' o σ) {s : Fin n → ℤ}
    (hst : StOk (companionAt B' o) s) : StOk (companionAt B' σ) (fun a => s (relOrd o σ a)) := by
  intro a b hab
  rw [companionAt_sameOr h]
  by_cases h0 : B' (σ a) (σ b) = 0
  · have hz : companionAt B' o (relOrd o σ a) (relOrd o σ b) = 0 := by
      rw [← companionAt_sameOr h]
      simp [companionAt, companion, relabel_apply, h0, hab.ne]
    rw [hz]; exact ⟨fun _ => le_rfl, fun _ _ => rfl⟩
  · exact hst _ _ ((relOrd_lt_iff h h0).2 hab)

/-! ### The hypotheses of `seed_run` / `cert_stage` and the `λ₊` test -/

/-- **Seed-order hypotheses**: the hypotheses of `seed_run` and `cert_stage` on `U = U(B', σ)` (besides those
on `B⁰` itself and the free parameters `t`, `βin`, `i0`). -/
def SeedHyps (B0 B' : Mat n) (σ : Equiv.Perm (Fin n)) (L : Mat n) : Prop :=
  Lᵀ * companion B0 * L = companionAt B' σ ∧ IsUnitri (companionAt B' σ) ∧
    coxeter B0 * L = L * reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple ∧
    (∀ a, IsRealRoot (cartan B0) (L *ᵥ simple a)) ∧
    ∀ k, IsWgen (cartan B0) (fun a => L *ᵥ simple a) (reflMat (cartan B0) (simple k))

/-- **The `λ₊` test in the form of `cert_stage`** (`CertFacts`): for every row `r` of `adj(ρI − Φ_in)` with a
nonzero entry (the algorithm's `r₊`), some sign `g` makes `StOk U (g · sgn adj(ρI − Φ_in)_{r ·})` hold. -/
def PassPlus (U : Mat n) (ρ : ℝ) : Prop :=
  ∀ r : Fin n, (∃ a, adjugate (scalar (Fin n) ρ - toReal (reflProd (U + Uᵀ) simple)) r a ≠ 0) →
    ∃ g : ℤ, (g = 1 ∨ g = -1) ∧
      StOk U (fun k => g * sgnZ (adjugate (scalar (Fin n) ρ - toReal (reflProd (U + Uᵀ) simple)) r k))

lemma seedHyps_of_transport {B0 B' L : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    {σ : Equiv.Perm (Fin n)} (hL : IsTransport B0 (companionAt B' σ) L) : SeedHyps B0 B' σ L := by
  have hU := companion_isUnitri (relabel σ B')
  refine ⟨hL.1, hU, ?_, hL.2.1, hL.2.2⟩
  have := coxeter_conj_of_gram (companion_isUnitri B0) hU hL.1
  show reflProd (cartan B0) simple * _ = _
  rwa [cartan_eq_companion_add hskew hup]

/-- **From the `ℓ⁺ ∘ L` form to the adjugate-row form of the `λ₊` test.** -/
theorem passPlus_of_stOk {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) {L U : Mat n}
    (hgram : Lᵀ * companion B0 * L = U) (hU : IsUnitri U)
    (hcox : coxeter B0 * L = L * reflProd (U + Uᵀ) simple)
    (hroots : ∀ a, IsRealRoot (cartan B0) (L *ᵥ simple a))
    (hst : StOk U (fun a => if 0 < ev (ellP sd) (L *ᵥ simple a) then 1 else -1)) : PassPlus U sd.ρ := by
  intro r ⟨a0, ha0⟩
  obtain ⟨⟨ap, hap⟩, -⟩ := Caps.adj_rows hskew hup hconn hwild sd hgram hU hcox r
  have hap0 : ap ≠ 0 := by
    intro h; apply ha0; rw [hap, h, zero_mul]
  refine ⟨sgnZ ap, by unfold sgnZ; split_ifs <;> simp, ?_⟩
  have e : (fun k => sgnZ ap *
      sgnZ (adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) r k)) =
      fun a => if 0 < ev (ellP sd) (L *ᵥ simple a) then 1 else -1 := by
    funext k
    rw [hap]
    have hx := (Caps.ell_ne hskew hup hconn hwild sd hroots k).1
    set x := ev (ellP sd) (L *ᵥ simple k)
    unfold sgnZ
    rcases lt_or_gt_of_ne hap0 with ha | ha <;> rcases lt_or_gt_of_ne hx with hx' | hx'
    · rw [if_neg (not_lt.2 ha.le), if_pos (mul_pos_of_neg_of_neg ha hx'), if_neg (not_lt.2 hx'.le)]; rfl
    · rw [if_neg (not_lt.2 ha.le), if_neg (not_lt.2 (mul_neg_of_neg_of_pos ha hx').le), if_pos hx']; rfl
    · rw [if_pos ha, if_neg (not_lt.2 (mul_neg_of_pos_of_neg ha hx').le), if_neg (not_lt.2 hx'.le)]; rfl
    · rw [if_pos ha, if_pos (mul_pos ha hx'), if_pos hx']; rfl
  rw [e]; exact hst

/-! ### The candidate list -/

namespace Sel

/-- **The SELECT order** `σ₊`: the computed linear extension of the Perron-rule orientation of the computed
element `o₀` of `Λ(B')`. -/
def plusOrder {m : ℕ} (B' : Mat (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  perronExt B' (lambdaOrder B' 0) (perronSign B' (lambdaOrder B' 0) 0)

end Sel

/-- **The candidate orders of SELECT** (computable): `[σ₊]` for `n ≥ 1`. -/
def candidates : {n : ℕ} → Mat n → List (Equiv.Perm (Fin n))
  | 0, _ => []
  | _ + 1, B' => [Sel.plusOrder B']

theorem candidates_length_le (B' : Mat n) : (candidates B').length ≤ 1 := by
  cases n <;> simp [candidates]

/-! ### The theorem -/

/-- **The SELECT stage.** Let `B'` be skew and connected, and `mutateSeq ks B⁰ = relabel π B'` for a connected
wild acyclic (upper labelled) `B⁰` with spectral data `sd`. Then some `σ ∈ candidates B'` (a list of length
`≤ 1`, computed from `B'` alone) is a seed order: there is transport data `L` from `B⁰` satisfying the
hypotheses of `seed_run` / `cert_stage` for `U = U(B', σ)` (`SeedHyps`), and `σ` passes the `λ₊` test, in the
`ℓ⁺ ∘ L` form (`select_exists_cls`) and in the adjugate-row form of `cert_stage` (`PassPlus`). -/
theorem select_stage {B' : Mat n} (hB' : IsSkew B') (hconn' : IsConnected B') {B0 : Mat n}
    (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    (sd : SpectralData B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B') :
    ∃ σ ∈ candidates B', ∃ L : Mat n, SeedHyps B0 B' σ L ∧
      (∀ a, ev (ellP sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAt B' σ) (fun a => if 0 < ev (ellP sd) (L *ᵥ simple a) then 1 else -1) ∧
      PassPlus (companionAt B' σ) sd.ρ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := pos_of_spectralData sd; omega⟩
  -- `Λ(B')` is nonempty and contains a transported order
  obtain ⟨o1, L1, hΛ1, hL1, -, -⟩ := select_exists_lambda_cls hskew hup hconn hwild sd 0 hks
  -- the computed element of `Λ(B')` and its transport data
  set o0 := Sel.lambdaOrder B' 0 with ho0def
  have hΛ0 : InLambda B' o0 := Sel.lambdaOrder_inLambda hB' hconn' ⟨o1, hΛ1⟩ 0
  have hmoves := fn_wiggle B' hB' o1 o0 fun ℓ w hw => by rw [hΛ1 ℓ w hw, hΛ0 ℓ w hw]
  have hC : IsSkew (relabel o1 B') := fun i j => by simp only [relabel_apply]; exact hB' _ _
  obtain ⟨L0, hL0⟩ := transport_of_moves hskew hup hC hL1 hmoves
  -- the computed Perron signs
  obtain ⟨z, hz, hz0, hsz⟩ := Sel.perronSign_spec hskew hup hconn hwild sd hL0 0
  -- Theorem `select`: the Perron-rule class passes
  obtain ⟨hnz, o, L, -, hL, hne, hst, hrule⟩ :=
    perronNO_cls hskew hup hconn hwild sd 0 hB' hks hΛ0 hz hz0
  set s := Sel.perronSign B' o0 0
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
  have hsame : SameOr B' o (Sel.plusOrder B') := Sel.perronExt_sameOr hB' o0 s hor
  set σ := Sel.plusOrder B'
  set L' := L * colMat fun a => simple (relOrd o σ a)
  have hL' : IsTransport B0 (companionAt B' σ) L' := isTransport_sameOr hsame hL
  have hLe : ∀ a, L' *ᵥ simple a = L *ᵥ simple (relOrd o σ a) := fun a => by
    rw [← mulVec_mulVec, colMat_mulVec_simple]
  have hst' : StOk (companionAt B' σ) (fun a => if 0 < ev (ellP sd) (L' *ᵥ simple a) then 1 else -1) := by
    simp only [hLe]; exact stOk_sameOr hsame hst
  have hseed := seedHyps_of_transport hskew hup hL'
  refine ⟨σ, by simp [candidates, σ], L', hseed, fun a => by rw [hLe]; exact hne _, hst', ?_⟩
  exact passPlus_of_stOk hskew hup hconn hwild sd hseed.1 hseed.2.1 hseed.2.2.1 hseed.2.2.2.1 hst'

end QuiverMutation
