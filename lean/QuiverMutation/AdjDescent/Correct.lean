import QuiverMutation.AdjDescent.Moves
import QuiverMutation.AdjDescent.Slice
import QuiverMutation.AdjDescent.Step

/-!
# The adjacent descent reaches the slice chamber (PROOF.md, Theorem)

`docs/adjacent-descent/PROOF.md`. Setting of Proposition `descent` (`TF.prop_descent`): `B` skew,
upper labelled, connected and wild, `U = Lᵀ U₀ L` upper unitriangular (`U₀ = companion B`), the
columns of `L` real roots whose reflections generate `W` (a seed order), and `ψ = η (φ_u ∘ L)` with
`η > 0` and `u > 0` generic. The adjacent descent `AStep U ψ` (`Moves.lean`) starts from
`Γ₀ = (normPos ψ e_a)_a`.

Main results:
* `exists_astep_of_pos` (**no stall at seed orders**): a reachable state with a positive pairing
  `χ_U(Γ a, Γ b) > 0`, `a < b`, has a step. Proof: pass to slice coordinates
  (`exists_slice_coords`), where the family consists of positive real roots of `cartan B_Σ` with
  upper unitriangular Euler Gram matrix; Milestone B (`exists_wiggleAdj_pos`) gives a
  wiggle-adjacent positive pair, `exists_linExt_adjacent` makes it adjacent, and Lemma `nostuck`
  (applied in the coordinates of `B`, where `φ_u` is generic with finite inversion set) gives a
  height-lowering Hurwitz direction.
* `adj_descent_correct` (**the Theorem**): every chain of the adjacent descent from `Γ₀` is finite;
  every terminal state `Γ` has upper unitriangular Gram matrix with nonpositive off-diagonal entries
  (obtuse), is (after reindexing) a terminal state of the full descent reachable from `Γ₀`, is
  mapped by `L` onto the simple system `w e_{π i}` of the slice chamber `P_φ = wΔ⁺`, and its quiver
  `quiverOfGram (gram U Γ)` is mutation equivalent to `B` up to relabelling.
* `exists_terminal`: a terminal state is reached.
-/

namespace QuiverMutation.AdjDescent

open Matrix

variable {n : ℕ} {B : Mat n}

lemma cartan_iso (hskew : IsSkew B) (hup : UpperLabelled B) {L U : Mat n}
    (hgram : Lᵀ * companion B * L = U) : Lᵀ * cartan B * L = U + Uᵀ := by
  rw [cartan_eq_companion_add hskew hup, Matrix.mul_add, Matrix.add_mul, hgram]
  congr 1; rw [← hgram]; simp [transpose_mul, Matrix.mul_assoc]

/-! ### No stall at seed orders -/

/-- **No stall** (PROOF.md, "No stall"). In the setting of Proposition `descent`, let `Γ` have upper
unitriangular Gram matrix with `L Γ a ∈ P_φ` for all `a`. If some `a < b` has `χ_U(Γ a, Γ b) > 0`,
the adjacent descent can make a step from `Γ`. -/
theorem exists_astep_of_pos (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    {ψ : Fin n → ℝ} {η u : ℝ} (hη : 0 < η) (hu : 0 < u) (hugen : ∀ x, tu sd x ≠ u)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v))
    {Γ : Fin n → Vec n} (hΓ : IsUnitri (gram U Γ)) (hP : ∀ a, L *ᵥ Γ a ∈ PosSys B (phiU sd u))
    (h : ∃ a b, a < b ∧ 0 < bil U (Γ a) (Γ b)) : ∃ Γ', AStep U ψ Γ Γ' := by
  have hφgen := phiU_generic' hskew hup hconn hwild sd hu hugen
  have hφfin := invSet_phiU_finite' hskew hup hconn hwild sd hu hugen
  have hiso := cartan_iso hskew hup hgram
  have hbU : ∀ x y, bil U x y = bil (companion B) (L *ᵥ x) (L *ᵥ y) := fun x y => by
    rw [bil_mulVec_mulVec, hgram]
  have hbS : ∀ x y, bil (U + Uᵀ) x y = bil (cartan B) (L *ᵥ x) (L *ᵥ y) := fun x y => by
    rw [bil_mulVec_mulVec, hiso]
  -- slice coordinates
  obtain ⟨Bs, T, hskS, hupS, hbilS, hrootS⟩ :=
    exists_slice_coords hskew hup hconn hwild sd hu hugen
  set γ : Fin n → Vec n := fun a => T (L *ᵥ Γ a) with hγdef
  have hγ : ∀ a b, bil (companion Bs) (γ a) (γ b) = bil U (Γ a) (Γ b) := fun a b => by
    rw [hγdef, hbilS, hbU]
  have hdiag : ∀ a, bil (companion Bs) (γ a) (γ a) = 1 := fun a => by
    rw [hγ]; simpa using hΓ.diag a
  have hlow : ∀ a b, b < a → bil (companion Bs) (γ a) (γ b) = 0 := fun a b hba => by
    rw [hγ]; simpa using hΓ.lower a b hba
  have hgγ : IsUnitri (Matrix.of fun a b => bil (companion Bs) (γ a) (γ b)) :=
    ⟨fun a => by simpa using hdiag a, fun a b h => by simpa using hlow a b h⟩
  -- Milestone B in slice coordinates: a wiggle-adjacent positive pair
  obtain ⟨a, b, hw, hα⟩ := exists_wiggleAdj_pos hskS hupS γ (fun a => (hrootS _ (hP a)).1)
    (fun a => (hrootS _ (hP a)).2) hgγ (by
      obtain ⟨a, b, hab, h⟩ := h
      exact ⟨a, b, hab, by rw [hγ]; exact h⟩)
  rw [hγ] at hα
  have hab : Prec (clsRel Bs γ) a b :=
    Relation.TransGen.single ⟨hw.1, by unfold clsRel; rw [hγ]; exact hα.ne'⟩
  -- wiggles: bring the pair to consecutive positions
  obtain ⟨π, hπ, p, hp, hpa, hpb⟩ := exists_linExt_adjacent hw hab
  obtain ⟨hd', hl'⟩ := isUnitri_comp_of_linExt hdiag hlow π hπ
  have hπU : IsUnitri (gram U (Γ ∘ π)) :=
    ⟨fun q => by simpa [hγ] using hd' q, fun q r h => by simpa [hγ] using hl' q r h⟩
  have hlowp : bil U ((Γ ∘ π) ⟨p + 1, hp⟩) ((Γ ∘ π) ⟨p, by omega⟩) = 0 := by
    simpa using hπU.lower ⟨p + 1, hp⟩ ⟨p, by omega⟩ (Fin.lt_def.2 (by simp))
  have hαp : 0 < bil U (Γ (π ⟨p, by omega⟩)) (Γ (π ⟨p + 1, hp⟩)) := by rw [hpa, hpb]; exact hα
  -- Lemma `nostuck` in the coordinates of `B`
  have hba : bil U (Γ b) (Γ a) = 0 := by simpa using hΓ.lower b a hw.1
  have hne : L *ᵥ Γ a ≠ L *ᵥ Γ b := by
    intro hxy
    have h1 : bil U (Γ a) (Γ a) = 1 := by simpa using hΓ.diag a
    rw [hbU] at h1
    have h2 := hba
    rw [hbU, ← hxy, h1] at h2
    exact one_ne_zero h2
  have hcart : bil (cartan B) (L *ᵥ Γ a) (L *ᵥ Γ b) = bil U (Γ a) (Γ b) := by
    rw [← hbS, bil_add_transpose, hba, add_zero]
  have key := nostuck hskew hφgen hφfin (hP a) (hP b) hne (by rw [hcart]; exact hα)
  rw [hcart] at key
  have hev : ∀ x y : Vec n, ev ψ (x - bil U (Γ a) (Γ b) • y) =
      η * (ev (phiU sd u) (L *ᵥ x) - bil U (Γ a) (Γ b) * ev (phiU sd u) (L *ᵥ y)) := by
    intro x y; rw [hψ, mulVec_sub, mulVec_smul, ev_sub_smul]
  rcases key with h1 | h1
  · -- lower the height of `x = Γ a` (position `p`): `σ_p⁻¹`
    refine ⟨_, AStep.bwd Γ π hπU p hp hαp ?_⟩
    rw [hurwitz_false_apply U (Γ ∘ π) hp hlowp]
    simp only [Function.comp_apply, hpa, hpb]
    rw [hev, abs_mul, abs_of_pos hη, hψ]
    exact mul_lt_mul_of_pos_left h1 hη
  · -- lower the height of `y = Γ b` (position `p + 1`): `σ_p`
    refine ⟨_, AStep.fwd Γ π hπU p hp hαp ?_⟩
    rw [hurwitz_true_apply U (Γ ∘ π) hp hlowp]
    simp only [Function.comp_apply, hpa, hpb]
    rw [hev, abs_mul, abs_of_pos hη, hψ]
    exact mul_lt_mul_of_pos_left h1 hη

/-! ### Invariants of reachable states -/

lemma isUnitri_gram_start {U : Mat n} (hU : IsUnitri U) (ψ : Fin n → ℝ) :
    IsUnitri (gram U (fun a => normPos ψ (simple a))) := by
  have hb : ∀ (c d : ℤ) (a b : Fin n), bil U (c • simple a) (d • simple b) = c * d * U a b := by
    intro c d a b
    simp only [bil, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    simp [simple, mulVec, dotProduct, Pi.single_apply]
    ring
  refine ⟨fun a => ?_, fun a b hba => ?_⟩
  · obtain ⟨ε, hε, he⟩ := normPos_eq ψ (simple a)
    rw [gram_apply, he, hb, hU.diag]
    rcases hε with rfl | rfl <;> norm_num
  · obtain ⟨ε, -, he⟩ := normPos_eq ψ (simple a)
    obtain ⟨ε', -, he'⟩ := normPos_eq ψ (simple b)
    rw [gram_apply, he, he', hb, hU.lower a b hba, mul_zero]

/-- **Invariants of reachable states** (PROOF.md, "Invariants" 1 and 3): a state reachable from
`Γ₀` has upper unitriangular Gram matrix, `L Γ a ∈ P_φ` for every `a` (real roots of positive
height), and, after reindexing, is reachable from `Γ₀` by the full descent. -/
theorem reach_inv (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n}
    (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgen : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u : ℝ} (hη : 0 < η) (hu : 0 < u) (hugen : ∀ x, tu sd x ≠ u)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v)) {Γ : Fin n → Vec n}
    (hreach : Relation.ReflTransGen (AStep U ψ) (fun a => normPos ψ (simple a)) Γ) :
    IsUnitri (gram U Γ) ∧ (∀ a, L *ᵥ Γ a ∈ PosSys B (phiU sd u)) ∧
      ∃ Q : Equiv.Perm (Fin n),
        Relation.ReflTransGen (DStep (U + Uᵀ) ψ) (fun a => normPos ψ (simple a)) (Γ ∘ Q) := by
  have hiso := cartan_iso hskew hup hgram
  have hφgen := phiU_generic' hskew hup hconn hwild sd hu hugen
  have hinv0 :=
    TF.descent_start_inv hskew hup hconn hwild sd i0 hgram hU hroots hgen hη hu hugen hψ
  have hreachInv : ∀ Γ1, Relation.ReflTransGen (DStep (U + Uᵀ) ψ)
      (fun a => normPos ψ (simple a)) Γ1 → DInv B (phiU sd u) (fun a => L *ᵥ Γ1 a) := by
    intro Γ1 h1
    induction h1 with
    | refl => exact hinv0
    | tail _ hstep ih => exact (dstep_transport hiso hη hψ hstep).inv hskew hφgen ih
  obtain ⟨Q, hQ⟩ := reach_dstep hreach
  refine ⟨?_, fun a => ?_, Q, hQ⟩
  · clear hQ
    induction hreach with
    | refl => exact isUnitri_gram_start hU ψ
    | tail _ hstep _ => exact hstep.isUnitri
  · simpa using (hreachInv _ hQ).pos (Q.symm a)

/-- A terminal state of the adjacent descent with the invariants is **obtuse**. -/
theorem terminal_obtuse_adj (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    {ψ : Fin n → ℝ} {η u : ℝ} (hη : 0 < η) (hu : 0 < u) (hugen : ∀ x, tu sd x ≠ u)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v))
    {Γ : Fin n → Vec n} (hΓ : IsUnitri (gram U Γ)) (hP : ∀ a, L *ᵥ Γ a ∈ PosSys B (phiU sd u))
    (hterm : ∀ Γ', ¬ AStep U ψ Γ Γ') : ∀ a b, a < b → bil U (Γ a) (Γ b) ≤ 0 := by
  intro a b hab
  by_contra hc
  obtain ⟨Γ', h'⟩ := exists_astep_of_pos hskew hup hconn hwild sd hgram hη hu hugen hψ hΓ hP
    ⟨a, b, hab, not_le.1 hc⟩
  exact hterm Γ' h'

/-- An obtuse family with upper unitriangular Gram matrix has no step of the full descent, in any
order. -/
lemma dstep_terminal_of_obtuse {U : Mat n} {ψ : Fin n → ℝ} {Γ : Fin n → Vec n}
    (hΓ : IsUnitri (gram U Γ)) (hob : ∀ a b, a < b → bil U (Γ a) (Γ b) ≤ 0)
    (Q : Equiv.Perm (Fin n)) : ∀ Γ', ¬ DStep (U + Uᵀ) ψ (Γ ∘ Q) Γ' := by
  intro Γ' h
  cases h with
  | step i j hij hα hdec =>
    simp only [Function.comp_apply, bil_add_transpose] at hα
    have hne : Q i ≠ Q j := fun e => hij (Q.injective e)
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := hob _ _ h
      have h2 : bil U (Γ (Q j)) (Γ (Q i)) = 0 := by simpa using hΓ.lower _ _ h
      omega
    · have h1 := hob _ _ h
      have h2 : bil U (Γ (Q i)) (Γ (Q j)) = 0 := by simpa using hΓ.lower _ _ h
      omega

/-! ### The Theorem -/

/-- **The adjacent descent reaches the slice chamber** (PROOF.md, Theorem). In the setting of
Proposition `descent` (`TF.prop_descent`: a seed order, `u` generic):
1. every chain of the adjacent descent `AStep U ψ` from `Γ₀ = (normPos ψ e_a)_a` is finite;
2. every terminal state `Γ` reachable from `Γ₀`
   * has upper unitriangular Gram matrix with nonpositive entries above the diagonal (obtuse);
   * is, after reindexing by some `Q`, a terminal state of the full descent `DStep (U + Uᵀ) ψ`
     reachable from `Γ₀` (the same endpoint as the full descent);
   * is mapped by `L` onto the simple system of the chamber of `φ_u`: `L Γ i = w e_{π i}` with
     `P_φ = wΔ⁺` (so `LΓ = ±Π_φ` up to order, the slice simple system);
   * has quiver `quiverOfGram (gram U Γ)` mutation equivalent to `B` up to relabelling (so
     certification proceeds as for the full descent). -/
theorem adj_descent_correct (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n}
    (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgen : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u : ℝ} (hη : 0 < η) (hu : 0 < u) (hugen : ∀ x, tu sd x ≠ u)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v)) :
    (∀ chain : ℕ → (Fin n → Vec n), chain 0 = (fun a => normPos ψ (simple a)) →
        ¬ ∀ k, AStep U ψ (chain k) (chain (k + 1))) ∧
    ∀ Γ, Relation.ReflTransGen (AStep U ψ) (fun a => normPos ψ (simple a)) Γ →
      (∀ Γ', ¬ AStep U ψ Γ Γ') →
      IsUnitri (gram U Γ) ∧ (∀ a b, a < b → bil U (Γ a) (Γ b) ≤ 0) ∧
      (∃ Q : Equiv.Perm (Fin n),
        Relation.ReflTransGen (DStep (U + Uᵀ) ψ) (fun a => normPos ψ (simple a)) (Γ ∘ Q) ∧
        ∀ Γ', ¬ DStep (U + Uᵀ) ψ (Γ ∘ Q) Γ') ∧
      (∃ (w : Mat n) (π : Equiv.Perm (Fin n)), IsW (cartan B) w ∧
        PosSys B (phiU sd u) = WPos B w ∧ ∀ i, L *ᵥ Γ i = w *ᵥ simple (π i)) ∧
      ∃ (ks : List (Fin n)) (π0 : Equiv.Perm (Fin n)),
        mutateSeq ks B = relabel π0 (quiverOfGram (gram U Γ)) := by
  have hfull := TF.prop_descent hskew hup hconn hwild sd i0 hgram hU hroots hgen hη hu hugen hψ
  refine ⟨fun chain h0 hchain => ?_, fun Γ hreach hterm => ?_⟩
  · -- termination: reindex to a chain of the full descent
    obtain ⟨Q, hQ0, hQ⟩ := chain_dstep chain hchain
    exact hfull.1 (fun k => chain k ∘ Q k) (by simp only [hQ0, h0]; rfl) hQ
  · obtain ⟨hΓ, hP, Q, hQ⟩ :=
      reach_inv hskew hup hconn hwild sd i0 hgram hU hroots hgen hη hu hugen hψ hreach
    have hob := terminal_obtuse_adj hskew hup hconn hwild sd hgram hη hu hugen hψ hΓ hP hterm
    have htermD := dstep_terminal_of_obtuse (ψ := ψ) hΓ hob Q
    obtain ⟨w, π, hw, hPw, hπ⟩ := TF.prop_descent_terminal hskew hup hconn hwild sd i0 hgram hU
      hroots hgen hη hu hugen hψ hQ htermD
    refine ⟨hΓ, hob, ⟨Q, hQ, htermD⟩,
      ⟨w, Q.symm.trans π, hw, hPw, fun i => by simpa using hπ (Q.symm i)⟩, ?_⟩
    obtain ⟨ρ, hG1, -, ks, π0, hmut⟩ := hfull.2 (Γ ∘ Q) hQ htermD
    rw [colMat_gram] at hG1 hmut
    refine ⟨ks, π0.trans (ρ.trans Q), ?_⟩
    rw [hmut, quiverOfGram_eq hG1, quiverOfGram_eq hΓ]
    ext a b
    simp [relabel]

/-- **The adjacent descent reaches a terminal state** (from `Γ₀`), to which
`adj_descent_correct` applies. -/
theorem exists_terminal (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n}
    (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgen : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u : ℝ} (hη : 0 < η) (hu : 0 < u) (hugen : ∀ x, tu sd x ≠ u)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v)) :
    ∃ Γ, Relation.ReflTransGen (AStep U ψ) (fun a => normPos ψ (simple a)) Γ ∧
      ∀ Γ', ¬ AStep U ψ Γ Γ' := by
  set Γ0 : Fin n → Vec n := fun a => normPos ψ (simple a)
  by_contra hno
  have hstep : ∀ Γ : {Γ // Relation.ReflTransGen (AStep U ψ) Γ0 Γ},
      ∃ Γ' : {Γ // Relation.ReflTransGen (AStep U ψ) Γ0 Γ}, AStep U ψ Γ.1 Γ'.1 := by
    rintro ⟨Γ, hΓ⟩
    have : ∃ Γ', AStep U ψ Γ Γ' := by
      by_contra h
      exact hno ⟨Γ, hΓ, fun Γ' h' => h ⟨Γ', h'⟩⟩
    obtain ⟨Γ', h'⟩ := this
    exact ⟨⟨Γ', hΓ.tail h'⟩, h'⟩
  choose f hf using hstep
  let c : ℕ → {Γ // Relation.ReflTransGen (AStep U ψ) Γ0 Γ} :=
    fun k => Nat.rec ⟨Γ0, Relation.ReflTransGen.refl⟩ (fun _ x => f x) k
  exact (adj_descent_correct hskew hup hconn hwild sd i0 hgram hU hroots hgen hη hu hugen hψ).1
    (fun k => (c k).1) rfl (fun k => hf (c k))

end QuiverMutation.AdjDescent
