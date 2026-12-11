import QuiverMutation.SkewSel.SelectPassS

/-!
# The Perron rule (`perronNO`), for skew-symmetrizable `B⁰`

* `isPerronVec_of_chiS`: the vector `z` with `χ_U(z, -) = λ` for a left `μ`-eigenvector `λ` of the order's
  Coxeter matrix is a Perron vector of the order.
* `perron_lineS`: at an order whose Coxeter matrix is integrally conjugate to `Φ = coxeter B⁰`, the Perron
  vectors for `ρ` form a line (`ρ` is a simple root).
* `perronNO_clsS` (**Corollary `perronNO`**): for `o₀ ∈ Λ(B')` and a nonzero Perron vector `z₀` of `o₀`, `z₀`
  has no zero entry, and some order `o ∈ Λ(B')` passing the `λ₊` test is obtained from `o₀` by reversing
  exactly the arrows between vertices where `z₀` has opposite signs.
-/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ}

lemma eq_of_dotProduct_eq {x y : Fin n → ℝ} (h : ∀ v, x ⬝ᵥ v = y ⬝ᵥ v) : x = y := by
  funext i; simpa using h (Pi.single i 1)

lemma det_companionAtS_ne_zero {B : Mat n} (h : IsSymz d B) (o : Equiv.Perm (Fin n)) :
    (companionAtS d B o).det ≠ 0 :=
  det_companionS_ne_zero (isSymz_relabel h o)

/-- The vector `z` with `χ_U(z, -) = λ`, for a left `μ`-eigenvector `λ` of `Φ_o`, is a Perron vector. -/
theorem isPerronVec_of_chiS {B' : Mat n} (hB' : IsSymz d B') (o : Equiv.Perm (Fin n)) {μ : ℝ}
    {lp z : Fin n → ℝ}
    (heig : ∀ v : Fin n → ℝ, lp ⬝ᵥ (toReal (coxeterAtS B' o) *ᵥ v) = μ * (lp ⬝ᵥ v))
    (hz : ∀ v : Fin n → ℝ, chiR (companionAtS d B' o) z v = lp ⬝ᵥ v) :
    IsPerronVecS d B' o μ (fun x => z (o.symm x)) := by
  rw [isPerronVecS_iff_leftEigen hB' o μ]
  have hzo : ((fun x => z (o.symm x)) ∘ o) = z := by funext a; simp
  rw [hzo]
  have hUz : (toReal (companionAtS d B' o))ᵀ *ᵥ z = lp := by
    apply eq_of_dotProduct_eq
    intro v
    rw [← hz, chiR, mulVec_transpose, dotProduct_mulVec]
  rw [hUz]
  apply eq_of_dotProduct_eq
  intro v
  rw [mulVec_transpose, ← dotProduct_mulVec, heig, smul_dotProduct, smul_eq_mul]

/-- **The Perron vectors at an order form a line**, if the order's Coxeter matrix is integrally conjugate
to `Φ`. -/
theorem perron_lineS {B0 B' : Mat n} (hB' : IsSymz d B') (sd : SpectralData B0)
    {o : Equiv.Perm (Fin n)} {L : Mat n} (hdet : IsUnit L.det)
    (hcox : coxeter B0 * L = L * coxeterAtS B' o) {y y' : Fin n → ℝ}
    (hy : IsPerronVecS d B' o sd.ρ y) (hy' : IsPerronVecS d B' o sd.ρ y') (hy'0 : y' ≠ 0) :
    ∃ c : ℝ, y = c • y' := by
  set U := companionAtS d B' o
  set c := coxeterAtS B' o
  have hsimple : ((toReal c)ᵀ).charpoly.rootMultiplicity sd.ρ = 1 := by
    rw [charpoly_transpose, show toReal c = c.map (Int.castRingHom ℝ) from rfl, charpoly_map,
      ← charpoly_eq_of_conj hdet hcox]
    exact sd.simple
  have heig : ∀ w : Fin n → ℝ, IsPerronVecS d B' o sd.ρ w →
      (toReal c)ᵀ *ᵥ ((toReal U)ᵀ *ᵥ (w ∘ o)) = sd.ρ • ((toReal U)ᵀ *ᵥ (w ∘ o)) :=
    fun w hw => (isPerronVecS_iff_leftEigen hB' o sd.ρ w).1 hw
  have hdetU : IsUnit ((toReal U)ᵀ).det := by
    rw [det_transpose, show (toReal U).det = ((U.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
    exact isUnit_iff_ne_zero.2 (by exact_mod_cast det_companionAtS_ne_zero hB' o)
  have hinj : ∀ v w : Fin n → ℝ, (toReal U)ᵀ *ᵥ v = (toReal U)ᵀ *ᵥ w → v = w := by
    intro v w h
    have := congrArg (fun x => ((toReal U)ᵀ)⁻¹ *ᵥ x) h
    simpa only [mulVec_mulVec, nonsing_inv_mul _ hdetU, one_mulVec] using this
  have hne : (toReal U)ᵀ *ᵥ (y' ∘ o) ≠ 0 := by
    intro h0
    apply hy'0
    have h1 := hinj _ 0 (by rw [h0, mulVec_zero])
    funext x
    simpa using congrFun h1 (o.symm x)
  obtain ⟨t, ht⟩ := eq_smul_of_eigvec hsimple (heig y' hy') hne (heig y hy)
  refine ⟨t, ?_⟩
  have h1 := hinj _ (t • (y' ∘ o)) (by rw [ht, mulVec_smul])
  funext x
  simpa using congrFun h1 (o.symm x)

/-- **Corollary `perronNO`** (class level, skew-symmetrizable). Let `μ_ks B⁰ = relabel π B'` with
`IsSymz d B'`, `B⁰` connected, wild and upper labelled, `o₀ ∈ Λ(B')`, and `z₀ ≠ 0` a Perron vector of `o₀`
for `ρ`. Then `z₀` has no zero entry, and some order `o ∈ Λ(B')` with transport data from `B⁰` passes the
`λ₊` test and is obtained from `o₀` by reversing exactly the arrows between vertices where `z₀` has
opposite signs. -/
theorem perronNO_clsS {m : ℕ} {B0 B' : Mat (m + 1)} {d : Fin (m + 1) → ℤ} (hB' : IsSymz d B')
    (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0)
    {ks : List (Fin (m + 1))} {π : Equiv.Perm (Fin (m + 1))} (hks : mutateSeq ks B0 = relabel π B')
    {o0 : Equiv.Perm (Fin (m + 1))} (ho0 : InLambda B' o0) {z0 : Fin (m + 1) → ℝ}
    (hz0 : IsPerronVecS d B' o0 sd.ρ z0) (hz0ne : z0 ≠ 0) :
    (∀ x, z0 x ≠ 0) ∧ ∃ (o : Equiv.Perm (Fin (m + 1))) (L : Mat (m + 1)), InLambda B' o ∧
      IsTransportS (d ∘ π) B0 (companionAtS d B' o) L ∧
      (∀ a, ev (ellPS (d ∘ π) sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAtS d B' o)
        (fun a => if 0 < ev (ellPS (d ∘ π) sd) (L *ᵥ simple a) then 1 else -1) ∧
      ∀ v w, B' v w ≠ 0 → ((opos o0 v < opos o0 w ↔ opos o v < opos o w) ↔ 0 < z0 v * z0 w) := by
  obtain ⟨o, L, hΛ, hL, hne, hst⟩ := select_exists_lambda_clsS hB' hup hconn hwild sd hks
  have h0 := isSymz_of_mutateSeq hB' hks
  have hw : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B' w →
      wind B' o0 w = wind B' o w := fun ℓ w hw => by rw [ho0 ℓ w hw, hΛ ℓ w hw]
  set U := companionAtS d B' o with hUdef
  have hUlow : ∀ a b, b < a → U a b = 0 := fun a b hab => companionS_lower _ _ a b hab
  have hUdiag : ∀ a, 0 < U a a := fun a => by
    rw [hUdef, companionAtS, companionS_diag]; exact hB'.1 _
  -- `λ₊ = ℓ⁺ ∘ L`
  set lp : Fin (m + 1) → ℝ := (toReal L)ᵀ *ᵥ ellPS (d ∘ π) sd
  have hlp : ∀ v : Fin (m + 1) → ℝ, lp ⬝ᵥ v = 1 * (ellPS (d ∘ π) sd ⬝ᵥ (toReal L *ᵥ v)) := by
    intro v; rw [one_mul, dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hlpa : ∀ a, lp a = ev (ellPS (d ∘ π) sd) (L *ᵥ simple a) := by
    intro a
    have := hlp (Pi.single a 1)
    rw [one_mul, show lp ⬝ᵥ Pi.single a 1 = lp a by simp,
      show (Pi.single a (1 : ℝ) : Fin (m + 1) → ℝ) = vR (simple a) by
        ext i; simp [vR, simple, Pi.single_apply], toReal_mulVec, ← ev_eq_dotProduct] at this
    exact this
  have hdetU : IsUnit ((toReal U)ᵀ).det := by
    rw [det_transpose, show (toReal U).det = ((U.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
    exact isUnit_iff_ne_zero.2 (by exact_mod_cast det_companionAtS_ne_zero hB' o)
  set z : Fin (m + 1) → ℝ := ((toReal U)ᵀ)⁻¹ *ᵥ lp
  have hz : ∀ v : Fin (m + 1) → ℝ, chiR U z v = lp ⬝ᵥ v := by
    intro v
    simp only [chiR, z]
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mul_nonsing_inv _ hdetU, one_mulVec]
  have hpass := select_pass_clsS h0 hup hconn hwild sd hUlow hUdiag hL one_ne_zero hlp
    (fun a => by rw [hlpa]; exact hne a) (Or.inl rfl)
    (by intro a b hab; simp only [one_mul, hlpa]; exact hst a b hab) hz
  -- the eigen-equation of `λ₊`
  have hprod : ∏ i, d i = ∏ i, (d ∘ π) i := (Equiv.prod_comp π d).symm
  have hdetL := isUnit_det_of_gramS h0 hprod hL.1
  have hcoxL : coxeter B0 * L = L * coxeterAtS B' o :=
    coxeter_conj_of_gramS h0 hup hB' hdetL.ne_zero hL.1
  have heig : ∀ v : Fin (m + 1) → ℝ, lp ⬝ᵥ (toReal (coxeterAtS B' o) *ᵥ v) = sd.ρ * (lp ⬝ᵥ v) := by
    intro v
    rw [hlp, hlp, one_mul, one_mul, mulVec_mulVec, ← toReal_mul, ← hcoxL, toReal_mul,
      ← mulVec_mulVec, ellPS_coxeter h0 hup]
  set zv : Fin (m + 1) → ℝ := fun x => z (o.symm x)
  have hzv : IsPerronVecS d B' o sd.ρ zv := isPerronVec_of_chiS hB' o heig hz
  have hzvpos : ∀ x, 0 < zv x := fun x => by simpa using hpass (o.symm x)
  have hzvne : zv ≠ 0 := fun h' => by
    have := hzvpos 0; rw [h'] at this; simp at this
  have hline' : ∀ y, IsPerronVecS d B' o sd.ρ y → ∃ c : ℝ, y = c • zv := fun y hy =>
    perron_lineS hB' sd hdetL hcoxL hy hzv hzvne
  have hρ : 0 < sd.ρ := by linarith [sd.one_lt]
  -- no zero entry
  have hnz : ∀ x, z0 x ≠ 0 := by
    intro x hx
    obtain ⟨g, hg⟩ := exists_nat_potentialS hB' hw
    obtain ⟨c, hc⟩ := hline' _ (perronVec_of_potS hB' g hg hz0)
    have hcx := congrFun hc x
    simp only [hx, mul_zero, Pi.smul_apply, smul_eq_mul] at hcx
    have hc0 : c = 0 := by
      rcases mul_eq_zero.1 hcx.symm with h' | h'
      · exact h'
      · exact absurd h' (hzvpos x).ne'
    apply hz0ne
    funext y
    have hcy := congrFun hc y
    simp only [hc0, zero_smul, Pi.zero_apply] at hcy
    rcases mul_eq_zero.1 hcy with h' | h'
    · exact absurd h' (pow_ne_zero _ (by linarith))
    · exact h'
  refine ⟨hnz, o, L, hΛ, hL, hne, hst, fun v w hvw => ?_⟩
  exact perron_ruleS hB' hw hρ hz0 hnz hline' hzvpos hvw

end QuiverMutation.SkewSel
