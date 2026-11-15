import QuiverMutation.AnyClass
import QuiverMutation.DepthOrder
import QuiverMutation.R1
import QuiverMutation.DescentT

/-!
# Proposition `anyclass`, the depth order and Lemma `R1` without a derived model

Ports of the derived-model versions in `AnyClass.lean`, `DepthOrder.lean` and `R1.lean` to the
combinatorial transjective component (`u = tu`; genericity, chambers and the descent from
`GenPSet.lean` and `DescentT.lean`).
-/

namespace QuiverMutation

open Matrix Filter Topology

variable {n : ℕ}

namespace TF



section AnyClassT
variable {m : ℕ} {B : Mat (m + 1)}

/-- **Proposition `anyclass`** (relative to a seed order): every order reached from a seed order by
rotations and exchanges of unjoined adjacent vertices has transport data, so the descent there
never runs forever for generic `u` (and ends at a slice chamber, Proposition `descent`). -/
theorem anyclass (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin (m + 1)) (ks : List (Fin (m + 1))) :
    ∃ σ : Equiv.Perm (Fin (m + 1)), ∀ C' : Mat (m + 1),
      Relation.ReflTransGen OrderMove (relabel σ (seedOf B ks).B) C' →
      ∃ L' : Mat (m + 1), IsTransport B (companion C') L' ∧
        ∀ (ψ : Fin (m + 1) → ℝ) (η u : ℝ), 0 < η → 0 < u → (∀ x, tu sd x ≠ u) →
          (∀ v : Vec (m + 1), ev ψ v = η * ev (phiU sd u) (L' *ᵥ v)) →
          ∀ chain : ℕ → (Fin (m + 1) → Vec (m + 1)), chain 0 = (fun a => normPos ψ (simple a)) →
            ¬ ∀ k, DStep (companion C' + (companion C')ᵀ) ψ (chain k) (chain (k + 1)) := by
  obtain ⟨σ, hσ⟩ := isTransport_seedOrder hskew hup ks
  refine ⟨σ, fun C' hm => ?_⟩
  have hC : IsSkew (relabel σ (seedOf B ks).B) := fun i j => by
    simp only [relabel_apply, seedOf_B]; exact (mutateSeq_isSkew ks hskew) (σ i) (σ j)
  obtain ⟨L', hL'⟩ := transport_of_moves hskew hup hC hσ hm
  refine ⟨L', hL', fun ψ η u hη hu hgen hψ => ?_⟩
  obtain ⟨hgram, hroots, hgenL⟩ := hL'
  exact (prop_descent hskew hup hconn hwild sd i0 hgram (companion_isUnitri _) hroots hgenL
    hη hu hgen hψ).1




end AnyClassT

variable {B : Mat n}

/-- **Theorem `depth`** (order frame): the greedy descent at a seed order with transport map `L`,
for `ψ = η φ_u ∘ L` with `u` generic, takes at most `Σ_a dp_P(L(±e_a)) - n` steps. -/
theorem depth_order (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n}
    (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgen : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u : ℝ} (hη : 0 < η) (hu : 0 < u) (hugen : ∀ x, tu sd x ≠ u)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v)) :
    ∃ w0 N0 : Mat n, IsW (cartan B) w0 ∧ N0 * w0 = 1 ∧ PosSys B (phiU sd u) = WPos B w0 ∧
      ∀ (N : ℕ) (chain : ℕ → (Fin n → Vec n)), chain 0 = (fun a => normPos ψ (simple a)) →
        (∀ k < N, Depth.GStep (U + Uᵀ) ψ (chain k) (chain (k + 1))) →
        N + n ≤ Depth.Dsum B N0 (fun a => L *ᵥ normPos ψ (simple a)) := by
  have hS := isCartanLike_cartan hskew
  have hiso : Lᵀ * cartan B * L = U + Uᵀ := by
    rw [cartan_eq_companion_add hskew hup, Matrix.mul_add, Matrix.add_mul, hgram]
    congr 1; rw [← hgram]; simp [transpose_mul, Matrix.mul_assoc]
  have hφgen := phiU_generic' hskew hup hconn hwild sd hu hugen
  obtain ⟨k0, w0, -, -, hw0f, -, hP, -⟩ := axis_chamber hskew hup hconn hwild sd hu hugen
  have hw0 := hw0f.1
  obtain ⟨N0, hN0, hNw, hwN⟩ := hw0.exists_inv hS
  have hinv0 := descent_start_inv hskew hup hconn hwild sd i0 hgram hU hroots hgen hη hu hugen hψ
  refine ⟨w0, N0, hw0, hNw, hP, fun N chain h0 hchain => ?_⟩
  have := Depth.depth_bound hskew hφgen hw0 hN0 hNw hwN hP hinv0 N (fun k i => L *ᵥ chain k i)
    (by simp only [h0]) (fun k hk => Depth.gstep_transport hiso hη hψ (hchain k hk))
  exact this





/-- The start of a transported descent satisfies `DInv0` (no genericity needed). -/
theorem descent_start_inv0 (hskew : IsSkew B) {L U : Mat n}
    (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgen : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    (sd : SpectralData B) {ψ : Fin n → ℝ} {η u : ℝ} (hη : 0 < η)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v)) :
    DInv0 B (fun a => L *ᵥ normPos ψ (simple a)) := by
  have hS := isCartanLike_cartan hskew
  set Γ0 : Fin n → Vec n := fun a => normPos ψ (simple a)
  have hLnorm : ∀ v, L *ᵥ normPos ψ v = normPos (phiU sd u) (L *ᵥ v) := by
    intro v; unfold normPos
    have : ev ψ v < 0 ↔ ev (phiU sd u) (L *ᵥ v) < 0 := by
      rw [hψ]; constructor
      · intro h'; by_contra h''; push Not at h''; nlinarith
      · intro h'; nlinarith
    by_cases h1 : ev (phiU sd u) (L *ᵥ v) < 0
    · rw [if_pos (this.2 h1), if_pos h1, mulVec_neg]
    · rw [if_neg (fun h2 => h1 (this.1 h2)), if_neg h1]
  show DInv0 B (fun a => L *ᵥ Γ0 a)
  refine ⟨fun a => ?_, ?_, fun k => ?_⟩
  · simp only [Γ0, hLnorm]
    obtain ⟨ε, hε, he⟩ := normPos_eq (phiU sd u) (L *ᵥ simple a)
    rw [he]; exact smul_pm_isRealRoot hS hε (hroots a)
  · have hdetL : IsUnit L.det := by
      have h1 : U.det = 1 := det_eq_one_of_unitri hU
      rw [← hgram, det_mul, det_mul, det_transpose, det_eq_one_of_unitri (companion_isUnitri B),
        mul_one] at h1
      exact IsUnit.of_mul_eq_one _ h1
    have hcol : colMat (fun a => L *ᵥ Γ0 a) = L * colMat Γ0 := by
      ext r c; simp [colMat, mulVec, dotProduct, mul_apply]
    have hdiag : colMat Γ0 = diagonal fun a => (if ev ψ (simple a) < 0 then -1 else 1 : ℤ) := by
      ext r c
      by_cases h : r = c
      · subst h; simp only [colMat, Γ0, normPos, diagonal_apply_eq, Matrix.of_apply]
        split_ifs <;> simp [simple]
      · rw [diagonal_apply_ne _ h]
        simp only [colMat, Γ0, normPos, Matrix.of_apply]
        split_ifs <;> simp [simple, h]
    rw [hcol, det_mul, hdiag, det_diagonal]
    refine hdetL.mul (isUnit_iff_exists_inv.2 ⟨∏ a, (if ev ψ (simple a) < 0 then -1 else 1 : ℤ), ?_⟩)
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun a _ => by split_ifs <;> norm_num
  · refine (hgen k).induction_mem .one (fun _ _ h1 h2 => h1.comp h2) fun a => ?_
    have : reflMat (cartan B) (L *ᵥ simple a) = reflMat (cartan B) (L *ᵥ Γ0 a) := by
      simp only [Γ0, hLnorm]
      obtain ⟨ε, hε, he⟩ := normPos_eq (phiU sd u) (L *ᵥ simple a)
      rw [he]; rcases hε with rfl | rfl
      · rw [one_smul]
      · rw [neg_one_smul, reflMat_neg]
    rw [this]; exact IsWgen.gen a

/-- Generic parameters are dense: near `u` there is a generic `u'` at which finitely many given
heights stay positive. -/
theorem exists_generic_near (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B)
    {u : ℝ} (hu : 0 < u) (vs : Fin n → Vec n) (hvs : ∀ i, 0 < ev (phiU sd u) (vs i)) :
    ∃ u', 0 < u' ∧ (∀ x, tu sd x ≠ u') ∧ ∀ i, 0 < ev (phiU sd u') (vs i) := by
  have hcont : ∀ i, Continuous fun t : ℝ => ev (phiU sd t) (vs i) := by
    intro i; simp only [ev_phiU]; fun_prop
  have hev : ∀ᶠ t in 𝓝 u, ∀ i, 0 < ev (phiU sd t) (vs i) := by
    rw [eventually_all]; intro i
    exact ((hcont i).tendsto u).eventually (lt_mem_nhds (hvs i))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨K, hK⟩ := exists_nat_gt (3 * u / ε)
  set f : ℕ → ℚ := fun k => 1 + 1 / ((K + k + 1 : ℕ) : ℚ)
  have hfinj : Function.Injective f := by
    intro a b h
    simp only [f, add_right_inj, one_div, _root_.inv_inj, Nat.cast_inj] at h
    omega
  set S : Finset ℚ := (Finset.range (n + 1)).image f
  have hS : S.card = n + 1 := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_range]
  have hSpos : ∀ s ∈ S, 0 < s := by
    intro s hs; simp only [S, Finset.mem_image] at hs; obtain ⟨k, -, rfl⟩ := hs
    simp only [f]; positivity
  obtain ⟨s, hsS, hsgen⟩ := exists_generic_s hskew hup sd hu S hS hSpos
  simp only [S, Finset.mem_image] at hsS
  obtain ⟨k, -, rfl⟩ := hsS
  have htdef : ((f k : ℚ) : ℝ) = 1 + 1 / ((K : ℝ) + k + 1) := by simp only [f]; push_cast; ring
  rw [htdef] at hsgen
  set t : ℝ := 1 + 1 / ((K : ℝ) + k + 1) with ht
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have ht1 : 1 < t := by
    have : (0 : ℝ) < 1 / ((K : ℝ) + k + 1) := by positivity
    linarith
  have ht2 : t ≤ 1 + 1 / ((K : ℝ) + 1) := by
    have : 1 / ((K : ℝ) + k + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hK1 : 1 / ((K : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have := (Nat.cast_nonneg K : (0 : ℝ) ≤ K); linarith
  refine ⟨u / t ^ 2, by positivity, hsgen, hball ?_⟩
  -- `|u/t² - u| ≤ u (t² - 1) ≤ 3u/(K+1) < ε`
  have ht2pos : 0 < t ^ 2 := by positivity
  have ht21 : 1 < t ^ 2 := one_lt_pow₀ ht1 two_ne_zero
  have hdist : dist (u / t ^ 2) u = u - u / t ^ 2 := by
    rw [Real.dist_eq, abs_of_neg]; · ring
    rw [sub_neg, div_lt_iff₀ ht2pos]; exact lt_mul_of_one_lt_right hu ht21
  rw [hdist]
  have h1 : u - u / t ^ 2 ≤ u * (t ^ 2 - 1) := by
    have e : u - u / t ^ 2 = u * (t ^ 2 - 1) / t ^ 2 := by field_simp
    rw [e]; exact div_le_self (mul_nonneg hu.le (by linarith)) ht21.le
  have h2 : t ^ 2 - 1 ≤ 3 * (1 / ((K : ℝ) + 1)) := by
    have hd : t - 1 ≤ 1 / ((K : ℝ) + 1) := by linarith
    have ht3 : t + 1 ≤ 3 := by linarith
    calc t ^ 2 - 1 = (t - 1) * (t + 1) := by ring
      _ ≤ 1 / ((K : ℝ) + 1) * 3 := mul_le_mul hd ht3 (by linarith) (by positivity)
      _ = 3 * (1 / ((K : ℝ) + 1)) := by ring
  have h3 : 3 * u * (1 / ((K : ℝ) + 1)) < ε := by
    have hKpos : (0 : ℝ) < K + 1 := by positivity
    rw [mul_one_div, div_lt_iff₀ hKpos]
    have := (div_lt_iff₀ hε).1 hK
    nlinarith
  nlinarith

/-- **Lemma `R1`**, genericity: an obtuse end with positive heights forces `u` to be generic. -/
theorem generic_of_obtuse (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n}
    (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgen : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u : ℝ} (hη : 0 < η) (hu : 0 < u)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v)) {Γ : Fin n → Vec n}
    (hreach : Relation.ReflTransGen (DStep (U + Uᵀ) ψ) (fun a => normPos ψ (simple a)) Γ)
    (hposΓ : ∀ i, 0 < ev ψ (Γ i)) (hobt : ∀ i j, i ≠ j → bil (U + Uᵀ) (Γ i) (Γ j) ≤ 0) :
    ∀ x, tu sd x ≠ u := by
  have hS := isCartanLike_cartan hskew
  have hiso : Lᵀ * cartan B * L = U + Uᵀ := by
    rw [cartan_eq_companion_add hskew hup, Matrix.mul_add, Matrix.add_mul, hgram]
    congr 1; rw [← hgram]; simp [transpose_mul, Matrix.mul_assoc]
  set Γ' : Fin n → Vec n := fun i => L *ᵥ Γ i
  have hinv : DInv0 B Γ' := by
    have h0 := descent_start_inv0 hskew hgram hU hroots hgen sd hη hψ
    have key : ∀ Γ1, Relation.ReflTransGen (DStep (U + Uᵀ) ψ)
        (fun a => normPos ψ (simple a)) Γ1 → DInv0 B (fun a => L *ᵥ Γ1 a) := by
      intro Γ1 h1
      induction h1 with
      | refl => exact h0
      | tail _ hstep ih => exact (dstep_transport hiso hη hψ hstep).inv0 hskew ih
    exact key Γ hreach
  have hpos : ∀ i, 0 < ev (phiU sd u) (Γ' i) := fun i => by
    have := hposΓ i; rw [hψ] at this; exact pos_of_mul_pos_right this hη.le
  have hobt' : ∀ i j, i ≠ j → bil (cartan B) (Γ' i) (Γ' j) ≤ 0 := fun i j hij => by
    simp only [Γ']; rw [bil_mulVec_mulVec, hiso]; exact hobt i j hij
  -- a nearby generic parameter
  obtain ⟨u', hu', hgen', hpos'⟩ := exists_generic_near hskew hup sd hu Γ' hpos
  have hφgen := phiU_generic' hskew hup hconn hwild sd hu' hgen'
  have hφfin := invSet_phiU_finite' hskew hup hconn hwild sd hu' hgen'
  obtain ⟨w, hw, -, hP⟩ := tits hskew _ _ hφgen hφfin rfl
  obtain ⟨π, hπ⟩ := dyer_simple_system hskew hw Γ' hinv.root
    (fun i => hP ▸ ⟨hinv.root i, hpos' i⟩) hobt' hinv.gen hinv.unimod
  have hwe : ∀ k, 0 < ev (phiU sd u) (w *ᵥ simple k) := fun k => by
    have := hπ (π.symm k); rw [Equiv.apply_symm_apply] at this; rw [← this]; exact hpos _
  intro x hx
  have hβ := tclass_isRealRoot hskew hup x.1 x.2
  have h0 : ev (phiU sd u) (tclass B x.1 x.2) = 0 := by
    rw [ev_phiU_tclass hskew hup sd, hx, sub_self, mul_zero]
  obtain ⟨N, hN, hNw, hwN⟩ := hw.exists_inv hS
  set v := N *ᵥ tclass B x.1 x.2
  have hv : IsRealRoot (cartan B) v := hN.isRealRoot hβ
  have hβv : tclass B x.1 x.2 = w *ᵥ v := by simp only [v, mulVec_mulVec, hwN, one_mulVec]
  have hexp : ev (phiU sd u) (w *ᵥ v) = ∑ k, (v k : ℝ) * ev (phiU sd u) (w *ᵥ simple k) := by
    simp only [ev, mulVec, dotProduct, simple, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hβv, hexp] at h0
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra hall; push Not at hall
    exact realRoot_ne_zero hskew hv (funext hall)
  rcases realRoot_nonneg_or_nonpos B hskew hv with hnn | hnp
  · have : 0 < ∑ k, (v k : ℝ) * ev (phiU sd u) (w *ᵥ simple k) := by
      refine Finset.sum_pos' (fun j _ => mul_nonneg (by exact_mod_cast hnn j) (hwe j).le)
        ⟨k, Finset.mem_univ _, mul_pos (by exact_mod_cast lt_of_le_of_ne (hnn k) (Ne.symm hk))
          (hwe k)⟩
    linarith
  · have : ∑ k, (v k : ℝ) * ev (phiU sd u) (w *ᵥ simple k) < 0 := by
      refine Finset.sum_neg' (fun j _ => mul_nonpos_of_nonpos_of_nonneg
        (by exact_mod_cast hnp j) (hwe j).le)
        ⟨k, Finset.mem_univ _, mul_neg_of_neg_of_pos (by exact_mod_cast lt_of_le_of_ne (hnp k) hk)
          (hwe k)⟩
    linarith

/-- **Lemma `R1`**: an obtuse terminal basis with positive heights is, after reordering, the
slice-chamber basis: its Gram matrix is unitriangular with nonpositive entries above the diagonal,
and its quiver is in the mutation class of `B` (Theorem M, through Proposition `descent`). -/
theorem lemR1 (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n}
    (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgen : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u : ℝ} (hη : 0 < η) (hu : 0 < u)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v)) {Γ : Fin n → Vec n}
    (hreach : Relation.ReflTransGen (DStep (U + Uᵀ) ψ) (fun a => normPos ψ (simple a)) Γ)
    (hterm : ∀ Γ', ¬ DStep (U + Uᵀ) ψ Γ Γ')
    (hposΓ : ∀ i, 0 < ev ψ (Γ i)) (hobt : ∀ i j, i ≠ j → bil (U + Uᵀ) (Γ i) (Γ j) ≤ 0) :
    (∀ x, tu sd x ≠ u) ∧ ∃ π : Equiv.Perm (Fin n),
      IsUnitri ((colMat (Γ ∘ π))ᵀ * U * colMat (Γ ∘ π)) ∧
      (∀ a b, a < b → ((colMat (Γ ∘ π))ᵀ * U * colMat (Γ ∘ π)) a b ≤ 0) ∧
      ∃ (ks : List (Fin n)) (π0 : Equiv.Perm (Fin n)),
        mutateSeq ks B = relabel π0 (quiverOfGram ((colMat (Γ ∘ π))ᵀ * U * colMat (Γ ∘ π))) := by
  have hg := generic_of_obtuse hskew hup hconn hwild sd i0 hgram hU hroots hgen hη hu hψ hreach
    hposΓ hobt
  exact ⟨hg, (prop_descent hskew hup hconn hwild sd i0 hgram hU hroots hgen hη hu hg hψ).2 Γ
    hreach hterm⟩


end TF

end QuiverMutation
