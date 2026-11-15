import QuiverMutation.TheoremB
import QuiverMutation.SelectExists
import QuiverMutation.SelectMinus
import QuiverMutation.ReflClass
import QuiverMutation.TheoremBT2

/-!
# Results that use the remaining literature axioms

Every theorem reported as a result takes no unproven hypothesis: a derived model, a cluster model or
the Caldero–Keller statement enters only through an explicit axiom, so `#print axioms` shows it.
This file discharges the hypothesis of the conditional statements that still need one:

* Theorem M (Hom version), Theorem B and Theorem `select`: the model comes from the axiom
  `clusterModel_exists` (the arrow version of Theorem M, `tu_arrow`, needs no axiom);
* Corollary `class`: its content is the Caldero–Keller theorem, the axiom `calderoKeller`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- `u` strictly decreases along a nonempty path of `ℤQ₀ᵒᵖ` (from `tu_arrow`, no axioms). -/
lemma tu_lt_of_tpath {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) {x y : ℤ × Fin n} (hp : TPath B x y) (hxy : x ≠ y) :
    tu sd y < tu sd x := by
  have hle : ∀ {a b : ℤ × Fin n}, TPath B a b → tu sd b ≤ tu sd a := by
    intro a b h
    induction h with
    | refl => exact le_rfl
    | tail _ hbc ih => exact le_trans (tu_arrow hskew hup sd hconn hwild hbc).le ih
  rcases Relation.ReflTransGen.cases_head hp with h | ⟨c, hc, hcy⟩
  · exact absurd h hxy
  · exact lt_of_le_of_lt (hle hcy) (tu_arrow hskew hup sd hconn hwild hc)

/-- **Theorem M** (Hom version) in the derived model of `clusterModel_exists`: from `hom_path` (a
nonzero map between transjective objects runs along a path of irreducible maps) and the arrow
version `tu_arrow` (no axioms), which is all the algorithms use. -/
theorem theoremM' {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) :
    ∃ D : DerivedModel B, ∀ x y : ℤ × Fin n, x ≠ y → D.hom (D.tobj x) (D.tobj y) ≠ 0 →
      D.uT sd y < D.uT sd x := by
  obtain ⟨D, -⟩ := clusterModel_exists hskew hup hconn hwild
  refine ⟨D, fun x y hxy h => ?_⟩
  rw [D.uT_eq_tu hskew hup, D.uT_eq_tu hskew hup]
  exact tu_lt_of_tpath hskew hup hconn hwild sd (D.hom_path x y h) hxy

/-- Theorem `select` (passing classes have one-signed Perron vectors), with the cluster category of
`clusterModel_exists`. -/
theorem select_pass' {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) {B' : Mat n}
    {o : Equiv.Perm (Fin n)} {L : Mat n} (hL : IsTransport B0 (companionAt B' o) L) {κ : ℝ}
    (hκ : κ ≠ 0) {lp : Fin n → ℝ}
    (hlp : ∀ v : Fin n → ℝ, lp ⬝ᵥ v = κ * (ellP sd ⬝ᵥ (toReal L *ᵥ v))) (hne : ∀ a, lp a ≠ 0)
    {g : ℤ} (hg : g = 1 ∨ g = -1) (hst : StOk (companionAt B' o)
    (fun a => g * (if 0 < lp a then 1 else -1))) {z : Fin n → ℝ}
    (hz : ∀ v : Fin n → ℝ, chiR (companionAt B' o) z v = lp ⬝ᵥ v) :
    ∀ a, 0 < (g : ℝ) * z a := by
  obtain ⟨D, ⟨C⟩⟩ := clusterModel_exists hskew hup hconn hwild
  exact D.select_pass C hskew hup hconn hwild sd (axisFacts hskew hup hconn hwild sd) i0 hL hκ hlp
    hne hg hst hz

/-- Theorem `select`, uniqueness, with the cluster category of `clusterModel_exists`. -/
theorem select_unique' {m : ℕ} {B0 B' : Mat (m + 1)} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin (m + 1))
    (hB' : IsSkew B') {o1 o2 : Equiv.Perm (Fin (m + 1))} (hw : ∀ (ℓ : ℕ)
    (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B' w → wind B' o1 w = wind B' o2 w)
    {L1 L2 : Mat (m + 1)} (hL1 : IsTransport B0 (companionAt B' o1) L1)
    (hL2 : IsTransport B0 (companionAt B' o2) L2) {κ1 κ2 : ℝ} (hκ1 : κ1 ≠ 0) (hκ2 : κ2 ≠ 0)
    {lp1 lp2 z1 z2 : Fin (m + 1) → ℝ}
    (hlp1 : ∀ v : Fin (m + 1) → ℝ, lp1 ⬝ᵥ v = κ1 * (ellP sd ⬝ᵥ (toReal L1 *ᵥ v)))
    (hlp2 : ∀ v : Fin (m + 1) → ℝ, lp2 ⬝ᵥ v = κ2 * (ellP sd ⬝ᵥ (toReal L2 *ᵥ v)))
    (heig1 : ∀ v : Fin (m + 1) → ℝ, lp1 ⬝ᵥ (toReal (reflProd (companionAt B' o1 +
      (companionAt B' o1)ᵀ) simple) *ᵥ v) = sd.ρ * (lp1 ⬝ᵥ v))
    (heig2 : ∀ v : Fin (m + 1) → ℝ, lp2 ⬝ᵥ (toReal (reflProd (companionAt B' o2 +
      (companionAt B' o2)ᵀ) simple) *ᵥ v) = sd.ρ * (lp2 ⬝ᵥ v)) (hne1 : ∀ a, lp1 a ≠ 0)
    (hne2 : ∀ a, lp2 a ≠ 0) {g1 g2 : ℤ} (hg1 : g1 = 1 ∨ g1 = -1) (hg2 : g2 = 1 ∨ g2 = -1)
    (hst1 : StOk (companionAt B' o1) (fun a => g1 * (if 0 < lp1 a then 1 else -1)))
    (hst2 : StOk (companionAt B' o2) (fun a => g2 * (if 0 < lp2 a then 1 else -1)))
    (hz1 : ∀ v : Fin (m + 1) → ℝ, chiR (companionAt B' o1) z1 v = lp1 ⬝ᵥ v)
    (hz2 : ∀ v : Fin (m + 1) → ℝ, chiR (companionAt B' o2) z2 v = lp2 ⬝ᵥ v) :
    SameOr B' o1 o2 := by
  obtain ⟨D, ⟨C⟩⟩ := clusterModel_exists hskew hup hconn hwild
  exact select_unique D C hskew hup hconn hwild sd (axisFacts hskew hup hconn hwild sd) i0 hB' hw hL1 hL2 hκ1 hκ2 hlp1 hlp2 heig1 heig2
    hne1 hne2 hg1 hg2 hst1 hst2 hz1 hz2

/-- Theorem `select` for `λ₋`, with the cluster category of `clusterModel_exists`. -/
theorem select_pass_minus' {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) {B' : Mat n}
    {o : Equiv.Perm (Fin n)} {L : Mat n} (hL : IsTransport B0 (companionAt B' o) L) {κ : ℝ}
    (hκ : κ ≠ 0) {lm : Fin n → ℝ}
    (hlm : ∀ v : Fin n → ℝ, lm ⬝ᵥ v = κ * (ellM sd ⬝ᵥ (toReal L *ᵥ v))) (hne : ∀ a, lm a ≠ 0)
    {g : ℤ} (hg : g = 1 ∨ g = -1) (hst : StOk (companionAt B' o)
    (fun a => g * (if 0 < lm a then 1 else -1))) {z : Fin n → ℝ}
    (hz : ∀ v : Fin n → ℝ, chiR (companionAt B' o) z v = lm ⬝ᵥ v) :
    ∀ a, 0 < (g : ℝ) * z a := by
  obtain ⟨D, ⟨C⟩⟩ := clusterModel_exists hskew hup hconn hwild
  exact D.select_pass_minus C hskew hup hconn hwild sd i0 hL hκ hlm hne hg hst hz

/-- Theorem `select` for `λ₋`, uniqueness, with the cluster category of `clusterModel_exists`. -/
theorem select_unique_minus' {m : ℕ} {B0 B' : Mat (m + 1)} (hskew : IsSkew B0)
    (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0)
    (i0 : Fin (m + 1)) (hB' : IsSkew B') {o1 o2 : Equiv.Perm (Fin (m + 1))} (hw : ∀ (ℓ : ℕ)
    (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B' w → wind B' o1 w = wind B' o2 w)
    {L1 L2 : Mat (m + 1)} (hL1 : IsTransport B0 (companionAt B' o1) L1)
    (hL2 : IsTransport B0 (companionAt B' o2) L2) {κ1 κ2 : ℝ} (hκ1 : κ1 ≠ 0) (hκ2 : κ2 ≠ 0)
    {lm1 lm2 z1 z2 : Fin (m + 1) → ℝ}
    (hlm1 : ∀ v : Fin (m + 1) → ℝ, lm1 ⬝ᵥ v = κ1 * (ellM sd ⬝ᵥ (toReal L1 *ᵥ v)))
    (hlm2 : ∀ v : Fin (m + 1) → ℝ, lm2 ⬝ᵥ v = κ2 * (ellM sd ⬝ᵥ (toReal L2 *ᵥ v)))
    (heig1 : ∀ v : Fin (m + 1) → ℝ, lm1 ⬝ᵥ (toReal (reflProd (companionAt B' o1 +
      (companionAt B' o1)ᵀ) simple) *ᵥ v) = sd.ρ⁻¹ * (lm1 ⬝ᵥ v))
    (heig2 : ∀ v : Fin (m + 1) → ℝ, lm2 ⬝ᵥ (toReal (reflProd (companionAt B' o2 +
      (companionAt B' o2)ᵀ) simple) *ᵥ v) = sd.ρ⁻¹ * (lm2 ⬝ᵥ v)) (hne1 : ∀ a, lm1 a ≠ 0)
    (hne2 : ∀ a, lm2 a ≠ 0) {g1 g2 : ℤ} (hg1 : g1 = 1 ∨ g1 = -1) (hg2 : g2 = 1 ∨ g2 = -1)
    (hst1 : StOk (companionAt B' o1) (fun a => g1 * (if 0 < lm1 a then 1 else -1)))
    (hst2 : StOk (companionAt B' o2) (fun a => g2 * (if 0 < lm2 a then 1 else -1)))
    (hz1 : ∀ v : Fin (m + 1) → ℝ, chiR (companionAt B' o1) z1 v = lm1 ⬝ᵥ v)
    (hz2 : ∀ v : Fin (m + 1) → ℝ, chiR (companionAt B' o2) z2 v = lm2 ⬝ᵥ v) :
    SameOr B' o1 o2 := by
  obtain ⟨D, ⟨C⟩⟩ := clusterModel_exists hskew hup hconn hwild
  exact select_unique_minus D C hskew hup hconn hwild sd i0 hB' hw hL1 hL2 hκ1 hκ2 hlm1 hlm2 heig1
    heig2 hne1 hne2 hg1 hg2 hst1 hst2 hz1 hz2

/-- **Theorem B**, with the derived and cluster categories of `clusterModel_exists`. -/
theorem theoremB' {B0 : Mat n} {B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B) (sd : SpectralData B0) :
    ∃ σ : Equiv.Perm (Fin n),
      (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple).charpoly = (coxeter B0).charpoly ∧
      ∀ (lp lm x0 : Fin n → ℝ),
        (∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
          sd.ρ * (lp ⬝ᵥ x)) →
        (∀ x, lm ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
          sd.ρ⁻¹ * (lm ⬝ᵥ x)) →
        (∀ z, (lp + lm) ⬝ᵥ z = chiR (companionAt B σ) x0 z) → 0 < chiR (companionAt B σ) x0 x0 →
        (∀ k, lm k ≠ 0) ∧
        (∃ g : ℤ, (g = 1 ∨ g = -1) ∧ StOk (companionAt B σ) (fun k => g * sgnZ (lm k))) ∧
        ∀ S : Finset ℚ, S.card = n + 1 → (∀ s ∈ S, 0 < s) → ∃ s ∈ S,
          (∀ chain : ℕ → (Fin n → Vec n),
            chain 0 = (fun a => normPos ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (simple a)) →
            ¬ ∀ k, DStep (companionAt B σ + (companionAt B σ)ᵀ) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm)
              (chain k) (chain (k + 1))) ∧
          ∀ Γ, Relation.ReflTransGen
              (DStep (companionAt B σ + (companionAt B σ)ᵀ) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm))
              (fun a => normPos ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) (simple a)) Γ →
            (∀ Γ', ¬ DStep (companionAt B σ + (companionAt B σ)ᵀ)
              ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) Γ Γ') →
            ∃ π' : Equiv.Perm (Fin n), IsUnitri (gramOf (companionAt B σ) Γ π') ∧
              (∀ a b, a < b → gramOf (companionAt B σ) Γ π' a b ≤ 0) ∧
              IsConnected (quiverOfGram (gramOf (companionAt B σ) Γ π')) ∧
              CertifyOK B σ π' Γ := by
  exact TF.theoremB hskew0 hup0 hconn0 hwild0 hks sd

/-- **Caldero–Keller** (*From triangulated categories to cluster algebras II*, Ann. Sci. ENS 39
(2006), Thm 4; arXiv:math/0510251): mutation-equivalent acyclic quivers are reflection equivalent.
Used only by Corollary `class` (`cor_class'`); Theorem D does not need it (`decideME_iff`). -/
axiom calderoKeller (n : ℕ) : CalderoKeller n

/-- **Corollary `class`.** The acyclic quiver certified by Theorem A is reflection equivalent to
every acyclic quiver in the mutation class of `B` (Caldero–Keller). -/
theorem cor_class' {B Q' : Mat n} {G : Mat n} (hG1 : IsUnitri G)
    (hG2 : ∀ a b, a < b → G a b ≤ 0) (hcert : MutEquiv (quiverOfGram G) B) (hQ'a : IsAcyclic Q')
    (hQ' : MutEquiv B Q') : ReflEquiv (quiverOfGram G) Q' :=
  cor_class (calderoKeller n) hG1 hG2 hcert hQ'a hQ'

end QuiverMutation
