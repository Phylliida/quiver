import QuiverMutation.Readable.Defs
import QuiverMutation.SelectExists
import QuiverMutation.UserImpl.CapSage
import QuiverMutation.AdjDescent.Slice

/-!
# Wild completeness of the readable procedure (**(C)**)

`docs/lean-ug/READABLE-DECIDE-BLUEPRINT.md` (version 3). If `B` is mutation equivalent to a connected wild acyclic
`B⁰`, some order of `B` certifies (`wild_complete`):

1. **Theorem `select`** (`select_exists_lambda_cls`): an order `o`, transport data `L` (`Lᵀ U₀ L = U`, columns real
   roots), `ℓ⁺(L e_a) ≠ 0`, and `StOk(U, sgn ℓ⁺∘L)`.
2. **Sage's eigen data** at `U` (`beaconOK_exists`): `v₊ = κ ℓ⁺∘L` (`vp_eq_transport`), so `v₊` has no zero entry
   and passes the `λ₊` sign test; the eigenspace check holds because `ρ` is a simple root (`eigenLines_of_charpoly`).
3. **The transported parameter** (`sage_transport`): the beacon at `s = sageS n` is `η (φ_u ∘ L')` with `η > 0`,
   `L' = ±L`, and `u` generic (`sage_hgen`: `s²` is not in `ℚ(ρ)`).
4. **The slice candidate** (`slice_candidate`): `axis_chamber` and `SecFrame.sliceChamber` give a frame `w` with
   `φ_u > 0` on `w e_a`, `P_{φ_u} = w Δ⁺`, and an obtuse unitriangular Euler matrix. The basis
   `Γ_a = L'⁻¹ w e_{π a}` gives the candidate `(1 − gram U Γ, (colMat Γ)⁻¹)`; it is compatible with the start
   family (each normalized `L' e_k` is a `φ_u`-positive real root, so lies in `w Δ⁺`, with coordinates `≥ 0` in the
   basis `w e_i`). Its rows are real roots of the candidate quiver: they are `w⁻¹ Φ^m L' e_k`, reindexed by `π`, and
   the candidate quiver's Cartan matrix is that of `B⁰` reindexed by `π` (`cartan_relabel_secQ`).
5. **At the first coherent time `m*`** (`exists_firstCoherent`) the rows are sign-coherent with the pattern
   `± sgn v₊`, so for the right global sign their pattern is the one of the sign test: Theorem A's test passes.

No descent is run; `certexists_plus` is not needed (the coherent time comes from `window_plus` in
`exists_firstCoherent`).
-/

namespace QuiverMutation.Readable

open Matrix Polynomial QuiverMutation.UserImpl QuiverMutation.AdjDescent

variable {n : ℕ}

/-- A basis with unitriangular obtuse Gram matrix and positive heights is a candidate (the first half of the old
`cand_of_obtuse`; no run is involved). -/
lemma isCand_of_basis {U : Mat n} (hU : IsUnitri U) {ψ : Fin n → ℝ} {Γ : Fin n → Vec n}
    (hg : IsUnitri (gram U Γ)) (hob : ∀ a b, a < b → bil U (Γ a) (Γ b) ≤ 0) (hpos : ∀ a, 0 < ev ψ (Γ a)) :
    IsCand U ψ (1 - gram U Γ) (colMat Γ)⁻¹ := by
  set P := colMat Γ
  have hP : IsUnit P.det := isUnit_det_colMat hU hg
  have hG : Pᵀ * U * P = gram U Γ := colMat_gram U Γ
  have hdiag : ∀ i, bil U (Γ i) (Γ i) = 1 := fun i => by have := hg.diag i; rwa [gram_apply] at this
  have hlow : ∀ i j, j < i → bil U (Γ i) (Γ j) = 0 := fun i j h => by
    have := hg.lower i j h; rwa [gram_apply] at this
  refine ⟨fun i j => ?_, fun i j hji => ?_, isUnit_nonsing_inv_det P hP, ?_, fun i => ?_⟩
  · rcases lt_trichotomy i j with h | rfl | h
    · have := hob i j h
      simp only [Matrix.sub_apply, Matrix.one_apply, if_neg (ne_of_lt h), gram_apply]; linarith
    · simp [hdiag i]
    · simp [ne_of_gt h, hlow i j h]
  · rcases hji.lt_or_eq with h | rfl
    · simp [ne_of_gt h, hlow i j h]
    · simp [hdiag j]
  · rw [sub_sub_cancel, ← hG]
    have hPT : P⁻¹ᵀ * Pᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv P hP, transpose_one]
    calc P⁻¹ᵀ * (Pᵀ * U * P) * P⁻¹ = (P⁻¹ᵀ * Pᵀ) * U * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = U := by rw [hPT, mul_nonsing_inv P hP, Matrix.one_mul, Matrix.mul_one]
  · rw [nonsing_inv_nonsing_inv P hP, ← ev_eq_vecMul_colMat]; exact hpos i

section Wild

variable {B0 : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0) (hconn0 : IsConnected B0)
  (hwild0 : IsWild B0) (sd : SpectralData B0)

include hskew0 hup0 hconn0 hwild0 in
/-- **The slice candidate.** For transport data `L` and a beacon `ψ = η (φ_u ∘ L)` (`η > 0`, `u` generic), the slice
basis gives a candidate compatible with the start family whose rows are real roots of the candidate quiver, at every
time and for both global signs. -/
theorem slice_candidate {U L : Mat n} (hU : IsUnitri U) (hgram : Lᵀ * companion B0 * L = U)
    (hroots : ∀ a, IsRealRoot (cartan B0) (L *ᵥ simple a)) {ψ : Fin n → ℝ} {η u : ℝ} (hη : 0 < η)
    (hu : 0 < u) (hugen : ∀ x, tu sd x ≠ u) (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v)) :
    ∃ p : Mat n × Mat n, p ∈ Cand0 U ψ ∧ ∀ (m : ℕ) (g : ℤ), (g = 1 ∨ g = -1) →
      ∀ k, IsRealRoot (cartan (quiverOfGram (1 - p.1))) (g • rowsAt U p.2 m k) := by
  obtain ⟨kk, w, hk, -, hwf, hφpos, hP, hGen⟩ := axis_chamber hskew0 hup0 hconn0 hwild0 sd hu hugen
  obtain ⟨⟨hw, hG1, hG2, -⟩, hq⟩ := hwf.sliceChamber hskew0 hup0 hk
  set π := Tuple.sort (secKey kk)
  set M := colMat fun a => w *ᵥ simple (π a) with hM
  have hS0 := isCartanLike_cartan hskew0
  obtain ⟨Nw, hNw, -, hwNw⟩ := hw.exists_inv hS0
  have hdetL : IsUnit L.det := det_isUnit_of_gram (companion_isUnitri B0) hU hgram
  set Γ : Fin n → Vec n := fun a => L⁻¹ *ᵥ (w *ᵥ simple (π a)) with hΓdef
  have hLΓ : ∀ a, L *ᵥ Γ a = w *ᵥ simple (π a) := fun a => by
    simp only [Γ]; rw [mulVec_mulVec, mul_nonsing_inv L hdetL, one_mulVec]
  have hgramΓ : gram U Γ = Mᵀ * companion B0 * M := by
    ext a b
    rw [gram_apply, transpose_colMat_mul_mul_apply, ← hgram, ← bil_mulVec_mulVec, hLΓ, hLΓ]
  have hg : IsUnitri (gram U Γ) := by rw [hgramΓ]; exact hG1
  have hob : ∀ a b, a < b → bil U (Γ a) (Γ b) ≤ 0 := fun a b hab => by
    have := hG2 a b hab; rwa [← hgramΓ, gram_apply] at this
  have hpos : ∀ a, 0 < ev ψ (Γ a) := fun a => by rw [hψ, hLΓ]; exact mul_pos hη (hφpos (π a))
  have hcand := isCand_of_basis hU hg hob hpos
  set P := colMat Γ
  have hdetP : IsUnit P.det := isUnit_det_colMat hU hg
  have hPM : P = L⁻¹ * M := colMat_mulVec_fam L⁻¹ fun a => w *ᵥ simple (π a)
  -- the coordinates of `y` with `L y = w x` are `x ∘ π`
  have hcoord : ∀ y x : Vec n, L *ᵥ y = w *ᵥ x → P⁻¹ *ᵥ y = x ∘ π := by
    intro y x hyx
    have h1 : P *ᵥ (x ∘ π) = y := by
      rw [hPM, ← mulVec_mulVec, hM, colMat_frame_mulVec, ← hyx, mulVec_mulVec, nonsing_inv_mul L hdetL,
        one_mulVec]
    rw [← h1, mulVec_mulVec, nonsing_inv_mul P hdetP, one_mulVec]
  refine ⟨(1 - gram U Γ, P⁻¹), ⟨hcand, fun k i => ?_⟩, fun m g hg' k => ?_⟩
  · -- the start family has nonnegative coordinates
    have hroot : IsRealRoot (cartan B0) (L *ᵥ initFamily ψ k) := by
      unfold initFamily UserImpl.normalize
      split_ifs
      · rw [mulVec_neg]; exact (hroots k).neg hS0
      · exact hroots k
    have hvpos : 0 < ev ψ (initFamily ψ k) := by
      refine lt_of_le_of_ne (initFamily_heights ψ k) (fun h0 => ?_)
      rw [hψ] at h0
      exact mul_ne_zero hη.ne' (hGen _ hroot) h0.symm
    have hmem : L *ᵥ initFamily ψ k ∈ PosSys B0 (phiU sd u) :=
      ⟨hroot, by rw [hψ] at hvpos; exact pos_of_mul_pos_right hvpos hη.le⟩
    rw [hP] at hmem
    obtain ⟨x, hx, hxe⟩ := hmem
    show 0 ≤ (P⁻¹ *ᵥ initFamily ψ k) i
    rw [hcoord _ x hxe]
    exact hx.2 (π i)
  · -- the rows are real roots of the candidate quiver
    show IsRealRoot (cartan (quiverOfGram (1 - (1 - gram U Γ)))) (g • rowsAt U P⁻¹ m k)
    rw [sub_sub_cancel, hgramΓ, hq]
    have hS' : IsCartanLike (cartan (relabel π (secQ B0 kk))) :=
      isCartanLike_cartan fun a b => secQ_skew hskew0 kk (π a) (π b)
    refine smul_pm_isRealRoot hS' hg' ?_
    rw [cartan_relabel_secQ]
    have hcoxL : coxeter B0 * L = L * coxU U := by
      have := coxeter_conj_of_gram (companion_isUnitri B0) hU hgram
      show reflProd (cartan B0) simple * _ = _
      rwa [cartan_eq_companion_add hskew0 hup0]
    have hpow : L * coxU U ^ m = coxeter B0 ^ m * L := SemiconjBy.pow_right hcoxL.symm m
    have hLy : L *ᵥ (coxU U ^ m *ᵥ simple k) = coxeter B0 ^ m *ᵥ (L *ᵥ simple k) := by
      rw [mulVec_mulVec, hpow, ← mulVec_mulVec]
    set z := Nw *ᵥ (L *ᵥ (coxU U ^ m *ᵥ simple k))
    have hz : IsRealRoot (cartan B0) z :=
      hNw.isRealRoot (by rw [hLy]; exact (isW_coxeter_pow B0 m).isRealRoot (hroots k))
    have hwN : ∀ v : Vec n, w *ᵥ (Nw *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hwNw, one_mulVec]
    have hwz : L *ᵥ (coxU U ^ m *ᵥ simple k) = w *ᵥ z := (hwN _).symm
    have hrow : rowsAt U P⁻¹ m k = z ∘ π := hcoord _ z hwz
    rw [hrow]
    exact isRealRoot_reindex hz π

include hskew0 hup0 hconn0 hwild0 sd in
/-- **The eigenspace check passes** whenever `c_U` has the Coxeter polynomial of `B⁰` (the proof of
`eigenCheck_sage`, `TermCorrect.lean`, from the characteristic polynomial alone): `ρ` is a simple root, so the left
eigenspaces for `λ₊ = ρ` and (via `c⁻¹`) `λ₋ = ρ⁻¹` are lines. -/
theorem eigenLines_of_charpoly (B' : Mat n)
    (hcp : (reflProd (companion B' + (companion B')ᵀ) simple).charpoly = (coxeter B0).charpoly)
    {lp lm : ℝ} {vp vm : Fin n → ℝ} (he : EigenOK (companion B') lp lm vp vm) :
    EigenLines (companion B') lp lm vp vm := by
  obtain ⟨hlp, hlm⟩ := eigenOK_lambda hskew0 hup0 hconn0 hwild0 sd B' hcp he
  obtain ⟨hvp0, hvp, hvm0, hvm, -⟩ := he
  have hU : IsUnitri (companion B') := companion_isUnitri _
  rw [coxQ_real hU] at hvp hvm
  subst hlp hlm
  set c := reflProd (companion B' + (companion B')ᵀ) simple
  have hρ0 : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have hs1 : ((toReal c)ᵀ).charpoly.rootMultiplicity sd.ρ = 1 := by
    rw [charpoly_transpose, toReal, Matrix.charpoly_map, hcp]; exact sd.simple
  have hs2 : ((toReal (coxPow hU (-1)))ᵀ).charpoly.rootMultiplicity sd.ρ = 1 := by
    rw [charpoly_transpose, toReal, Matrix.charpoly_map, charpoly_coxInv' B', hcp]
    exact sd.simple
  have hi : ∀ v : Fin n → ℝ, v ᵥ* toReal c = sd.ρ⁻¹ • v →
      (toReal (coxPow hU (-1)))ᵀ *ᵥ v = sd.ρ • v := by
    intro v hv
    rw [mulVec_transpose, vecMul_coxInv hU (inv_ne_zero hρ0) hv, inv_inv]
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · exact eq_smul_of_eigvec hs1 (by rw [mulVec_transpose]; exact hvp) hvp0
      (by rw [mulVec_transpose]; exact hw)
  · exact eq_smul_of_eigvec hs2 (hi vm hvm) hvm0 (hi w hw)

include hskew0 hup0 hconn0 hwild0 in
/-- **The transported parameter at Sage's `s`**: the beacon at `s = sageS n` is `η (φ_u ∘ L')` with `η > 0`,
`L' = ±L` (again transport data) and `u > 0` generic (the genericity block of `theoremB_at_adj_s`, with
`sage_hgen`). -/
theorem sage_transport {B : Mat n} (o : Equiv.Perm (Fin n)) {L : Mat n}
    (hL : IsTransport B0 (companionAt B o) L)
    (hcp : (reflProd (companionAt B o + (companionAt B o)ᵀ) simple).charpoly = (coxeter B0).charpoly)
    {lp lm : ℝ} {vp vm : Fin n → ℝ} (he : EigenOK (companionAt B o) lp lm vp vm) (ep : IsEchelon vp)
    (em : IsEchelon vm) :
    ∃ (L' : Mat n) (η u : ℝ), L'ᵀ * companion B0 * L' = companionAt B o ∧
      (∀ a, IsRealRoot (cartan B0) (L' *ᵥ simple a)) ∧ 0 < η ∧ 0 < u ∧ (∀ x, tu sd x ≠ u) ∧
      ∀ v : Vec n, ev (beacon (companionAt B o) vp vm) v = η * ev (phiU sd u) (L' *ᵥ v) := by
  obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, pos_of_spectralData sd⟩⟩
  have hF := axisFacts hskew0 hup0 hconn0 hwild0 sd
  obtain ⟨hgram, hroots, -⟩ := hL
  set U := companionAt B o
  have hUunit : IsUnitri U := companion_isUnitri _
  have hcox : coxeter B0 * L = L * reflProd (U + Uᵀ) simple := by
    have := coxeter_conj_of_gram (companion_isUnitri B0) hUunit hgram
    show reflProd (cartan B0) simple * _ = _
    rwa [cartan_eq_companion_add hskew0 hup0]
  have hdetL := det_isUnit_of_gram (companion_isUnitri _) hUunit hgram
  obtain ⟨-, -, hvp, hvm, x0, hx0, hpos⟩ :=
    eigenOK_theoremB hskew0 hup0 hconn0 hwild0 sd (relabel o B) hcp he
  obtain ⟨κp, κm, hκ, hlp', hlm'⟩ :=
    TF.transport hskew0 hup0 hconn0 hwild0 sd i0 hgram hUunit hcox hvp hvm hx0 hpos
  have hκp : κp ≠ 0 := fun h => by rw [h, zero_mul] at hκ; exact lt_irrefl _ hκ
  have hrows := sage_rows_mem hskew0 hup0 hconn0 hwild0 sd (relabel o B) hcp he ep em
  have hgen := sage_hgen sd (fun k => (hrows k).1) (fun k => (hrows k).2)
  set s : ℝ := sageS n
  have hs0 : 0 < s := sageS_pos n
  set A := -κm / κp
  obtain ⟨hu, hψ⟩ := DerivedModel.transport_axis sd hκ hlp' hlm' hs0
  have huA : -κm / (κp * s ^ 2) = A / s ^ 2 := by simp only [A]; field_simp
  rw [huA] at hu hψ
  -- genericity from `sage_hgen` (as in `theoremB_at_adj_s`)
  have hsgen : ∀ x : ℤ × Fin n, tu sd x ≠ A / s ^ 2 := by
    intro x hx
    set t := tclass B0 x.1 x.2 with htdef
    have htroot : IsRealRoot (cartan B0) t := tclass_isRealRoot hskew0 hup0 x.1 x.2
    obtain ⟨hpt, hqt⟩ := hF.pq_ne htroot
    have hφ : ev (phiU sd (A / s ^ 2)) t = 0 := by
      rw [htdef, ev_phiU_tclass hskew0 hup0 sd, ← hx]; ring
    set β : Vec n := L⁻¹ *ᵥ t with hβdef
    have hLβ : L *ᵥ β = t := by
      rw [hβdef, mulVec_mulVec, mul_nonsing_inv _ hdetL, one_mulVec]
    have hlpβ : vp ⬝ᵥ vR β = -κp * ev (pF sd) t := by
      rw [hlp', toReal_mulVec, hLβ, ev_eq_dotProduct, pF, neg_dotProduct]; ring
    have hlmβ : sageVm (companion (relabel o B)) vp vm ⬝ᵥ vR β = -κm * ev (qF sd) t := by
      rw [hlm', toReal_mulVec, hLβ, ev_eq_dotProduct, qF, neg_dotProduct]; ring
    have hne : vp ⬝ᵥ vR β ≠ 0 := by rw [hlpβ]; exact mul_ne_zero (neg_ne_zero.2 hκp) hpt
    apply hgen β hne
    rw [hlpβ, hlmβ]
    have hφ' : A / s ^ 2 * ev (qF sd) t - ev (pF sd) t = 0 := by
      rw [← hφ, phiU, ev_sub_fun, ev_smul_fun']
    simp only [A] at hφ'
    field_simp at hφ'
    linear_combination hφ'
  have hψv : ∀ v : Vec n, ev (beacon U vp vm) v = (s * κp) * ev (phiU sd (A / s ^ 2)) (L *ᵥ v) := by
    intro v
    rw [beacon, beaconOfR_eq, ev_eq_dotProduct, ev_eq_dotProduct, ← toReal_mulVec]
    exact hψ (vR v)
  rcases lt_or_gt_of_ne hκp with hneg | hposκ
  · -- `η < 0`: use `-L`
    refine ⟨-L, -(s * κp), A / s ^ 2, ?_, fun a => ?_, by nlinarith, hu, hsgen, fun v => ?_⟩
    · rw [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]; exact hgram
    · rw [Matrix.neg_mulVec]; exact (hroots a).neg (isCartanLike_cartan hskew0)
    · rw [hψv, Matrix.neg_mulVec, ev_neg]; ring
  · exact ⟨L, s * κp, A / s ^ 2, hgram, hroots, mul_pos hs0 hposκ, hu, hsgen, hψv⟩

include hskew0 hup0 hconn0 hwild0 in
/-- **(C) Wild completeness.** If `B` is mutation equivalent to a connected wild acyclic `B⁰`, some order of `B`
certifies. -/
theorem wild_complete {B : Mat n} {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B) : ∃ σ, OrderCertifies B σ := by
  obtain ⟨sd⟩ := spectralData_nonempty hskew0 hup0 hconn0 hwild0
  have hn : 0 < n := pos_of_spectralData sd
  -- (1) Theorem `select`
  obtain ⟨o, L, -, hL, hne, hst⟩ := select_exists_lambda_cls hskew0 hup0 hconn0 hwild0 sd ⟨0, hn⟩ hks
  set U := companionAt B o
  have hU : IsUnitri U := companion_isUnitri _
  -- (2) Sage's eigen data and the `λ₊` sign test
  have hcp := (theoremB_at hskew0 hup0 hconn0 hwild0 sd o hL).1
  obtain ⟨ψ0, -, lp, lm, vp, vm, he, ep, em, -⟩ :=
    beaconOK_exists hskew0 hup0 hconn0 hwild0 sd (relabel o B) hcp one_pos
  obtain ⟨-, κ, hκ, hκv⟩ := vp_eq_transport hskew0 hup0 hconn0 hwild0 sd hL hcp he
  have hvpk : ∀ a, vp a = κ * ev (ellP sd) (L *ᵥ simple a) := by
    intro a
    have := hκv (Pi.single a 1)
    rw [dotProduct_single, mul_one] at this
    rw [this, ev_eq_dotProduct, ← toReal_mulVec]
    congr 3
    ext j; simp [vR, simple, Pi.single_apply]
  have hnz : ∀ a, vp a ≠ 0 := fun a => by rw [hvpk]; exact mul_ne_zero hκ (hne a)
  have hsq : sgnZ κ * sgnZ κ = 1 := by rcases sgnZ_pm κ with h | h <;> rw [h] <;> norm_num
  have hsign : StOk U (fun a => sgnZ κ * sgnZ (vp a)) := by
    convert hst using 2 with a
    rw [hvpk, sgnZ_mul hκ (hne a), ← mul_assoc, hsq, one_mul]
    rfl
  have hd : SpecData U lp lm vp vm :=
    ⟨he, ep, em, eigenLines_of_charpoly hskew0 hup0 hconn0 hwild0 sd (relabel o B) hcp he, hnz⟩
  -- (3) the transported parameter, (4) the slice candidate
  obtain ⟨L', η, u, hgram', hroots', hη, hu, hugen, hψ⟩ :=
    sage_transport hskew0 hup0 hconn0 hwild0 sd o hL hcp he ep em
  obtain ⟨p, hp, hroots⟩ := slice_candidate hskew0 hup0 hconn0 hwild0 sd hU hgram' hroots' hη hu hugen hψ
  -- (5) the first coherent time
  obtain ⟨m, ⟨s, hs, hcoh⟩, hfirst⟩ := exists_firstCoherent hd hp.1
  have hg : sgnZ κ * s = 1 ∨ sgnZ κ * s = -1 := by
    rcases sgnZ_pm κ with h | h <;> rcases hs with h' | h' <;> simp [h, h']
  have hfacts : ∀ k, (sgnZ κ * s) • rowsAt U p.2 m k ≠ 0 ∧
      (Nonneg ((sgnZ κ * s) • rowsAt U p.2 m k) ∨ Nonpos ((sgnZ κ * s) • rowsAt U p.2 m k)) ∧
      (if Nonneg ((sgnZ κ * s) • rowsAt U p.2 m k) then (1 : ℤ) else -1) = sgnZ κ * sgnZ (vp k) := by
    intro k
    have he' : sgnZ κ * sgnZ (vp k) = 1 ∨ sgnZ κ * sgnZ (vp k) = -1 := by
      rcases sgnZ_pm κ with h | h <;> rcases sgnZ_pm (vp k) with h' | h' <;> simp [h, h']
    refine sign_facts hn he' (fun i => ?_)
    have e : (sgnZ κ * sgnZ (vp k)) * ((sgnZ κ * s) • rowsAt U p.2 m k) i =
        (sgnZ κ * sgnZ κ) * ((s * sgnZ (vp k)) * rowsAt U p.2 m k i) := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, hsq, one_mul]
    exact hcoh k i
  refine ⟨o, lp, lm, vp, vm, hd, p, hp, m, ⟨⟨s, hs, hcoh⟩, hfirst⟩, sgnZ κ * s, hg,
    fun k => hroots m _ hg k, fun k => (hfacts k).1, fun k => (hfacts k).2.1, ?_⟩
  have e : (fun k => if Nonneg ((sgnZ κ * s) • rowsAt U p.2 m k) then (1 : ℤ) else -1) =
      fun k => sgnZ κ * sgnZ (vp k) := funext fun k => (hfacts k).2.2
  rw [e]; exact hsign

end Wild

end QuiverMutation.Readable
