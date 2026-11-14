import QuiverMutation.GripExists
import QuiverMutation.PerronFrobenius

/-!
# The spectral radius of a quiver with a grip

For an upper labelled quiver with a grip, the matrix of `Ψ = Φ⁻¹` in Ringel's basis is
nonnegative and primitive (`RingelCone`). It has the characteristic polynomial of `Φ`, so the
Perron–Frobenius theorem gives a simple root `r` of the Coxeter polynomial that strictly dominates
all other roots, and a positive eigenvector of `Ψ` for `r`, i.e. of `Φ` for `r⁻¹`
(`specOut_of_grip`). These facts are invariant under admissible changes of orientation
(`specOut_transfer`).
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ}

/-- The spectral facts produced by Perron–Frobenius. -/
structure SpecOut (B : Mat n) (r : ℝ) : Prop where
  pos : 0 < r
  root : (coxPoly ℝ B).IsRoot r
  simple : (coxPoly ℝ B).rootMultiplicity r = 1
  dom : ∀ μ : ℂ, (coxPoly ℂ B).IsRoot μ → μ ≠ r → ‖μ‖ < r
  ym : PosEig B r⁻¹

lemma coxPoly_real_map (B : Mat n) : (coxPoly ℝ B).map Complex.ofRealHom = coxPoly ℂ B := by
  rw [coxPoly, coxPoly, Polynomial.map_map]
  congr 1

lemma coxeter_mul_psiM {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) :
    coxeter B * psiM B = 1 := by
  have := (coxPow_inv (companion_isUnitri B) 1).2
  rw [coxPow_one'] at this
  show reflProd (cartan B) simple * psiM B = 1
  rw [cartan_eq_companion_add hskew hup]; exact this

lemma charpoly_psiM {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) :
    (psiM B).charpoly = (coxeter B).charpoly := by
  rw [psiM, charpoly_coxInv' B]
  show _ = (reflProd (cartan B) simple).charpoly
  rw [cartan_eq_companion_add hskew hup]

lemma reach_relabel_of {A : Mat n} (σ : Equiv.Perm (Fin n)) {a b : Fin n}
    (h : Reach A a b) : Reach (relabel σ A) (σ.symm a) (σ.symm b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (by simpa using hbc)

lemma reach_relabel (σ : Equiv.Perm (Fin n)) (A : Mat n) (a b : Fin n) :
    Reach (relabel σ A) a b ↔ Reach A (σ a) (σ b) := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail (by simpa using hbc)
  · intro h; simpa using reach_relabel_of σ h

/-- Relabelling a grip. -/
def Grip.relabel {A : Mat n} (G : Grip A) (σ : Equiv.Perm (Fin n)) :
    Grip (QuiverMutation.relabel σ A) where
  t := G.t
  ht := G.ht
  g := fun r => σ.symm (G.g r)
  inj := fun r s hr hs h => G.inj r s hr hs (σ.symm.injective h)
  arrow := fun r hr => by simpa using G.arrow r hr
  src := fun v hv => by
    obtain ⟨j, hj⟩ := G.src (σ v) (fun h => hv (by rw [← h, Equiv.symm_apply_apply]))
    exact ⟨σ.symm j, by simpa using hj⟩
  no_in := fun j => by simpa using G.no_in (σ j)
  deg := by
    have : ∑ x, A (G.g 0) (σ x) = ∑ x, A (G.g 0) x := Equiv.sum_comp σ (fun x => A (G.g 0) x)
    simpa [this] using G.deg
  inner_in := fun r h0 hr j hj => by
    have := G.inner_in r h0 hr (σ j) (by simpa using hj)
    rw [← this, Equiv.symm_apply_apply]
  inner_out := fun r h0 hr y hy hne hR => by
    rw [reach_relabel] at hR
    exact G.inner_out r h0 hr (σ y) (by simpa using hy)
      (fun h => hne (by rw [← h, Equiv.symm_apply_apply])) (by simpa using hR)
  extra := by
    rcases G.extra with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨x1, x, h1, h2, h3, h4, h5⟩
    · left; simpa using And.intro h1 h2
    · right; left; simpa using And.intro h1 h2
    · right; right
      refine ⟨σ.symm x1, σ.symm x, by simpa using h1, fun h => h2 (σ.symm.injective h), ?_,
        by simpa using h4, fun h => h5 (σ.symm.injective h)⟩
      simpa using reach_relabel_of σ h3

/-- **Perron–Frobenius for a quiver with a grip.** -/
theorem specOut_of_grip {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (G : Grip B) :
    SpecOut B (radM (toReal (G.Lm * psiM B * G.Pm))) := by
  set X := G.Lm * psiM B * G.Pm with hX
  set M := toReal X with hMdef
  have hn : 0 < n := Fin.pos (G.g 0)
  have hM : ∀ i j, 0 ≤ M i j := fun i j => by
    simp only [hMdef, toReal, map_apply, Int.coe_castRingHom]
    exact_mod_cast G.nonneg_M hskew hup i j
  obtain ⟨N, hN1, hN⟩ := G.primitive hskew hup
  have hpow : M ^ N = toReal (X ^ N) := (map_pow (RingHom.mapMatrix (Int.castRingHom ℝ)) X N).symm
  have hN' : ∀ i j, 0 < (M ^ N) i j := fun i j => by
    rw [hpow]; simp only [toReal, map_apply, Int.coe_castRingHom]; exact_mod_cast hN i j
  obtain ⟨hr0, ⟨v, hv, hMv⟩, -, hdom, hsimp⟩ := perron_frobenius hn hM hN1 hN'
  set r := radM M
  have hcp : M.charpoly = coxPoly ℝ B := by
    rw [hMdef, toReal, Matrix.charpoly_map, hX, Matrix.mul_assoc, Matrix.charpoly_mul_comm,
      Matrix.mul_assoc, G.Pm_mul_Lm, Matrix.mul_one, charpoly_psiM hskew hup]
    rfl
  have hroot : M.charpoly.IsRoot r :=
    (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic M).ne_zero).1 (by rw [hsimp]; norm_num)
  refine ⟨hr0, by rw [← hcp]; exact hroot, by rw [← hcp]; exact hsimp,
    fun μ hμ hne => hdom μ ?_ hne, ?_⟩
  · rw [toC_charpoly, hcp, coxPoly_real_map]; exact hμ
  -- the positive eigenvector `Pm v`
  set y := toReal G.Pm *ᵥ v with hy
  have hPL : toReal G.Pm * toReal G.Lm = 1 := by rw [← toReal_mul, G.Pm_mul_Lm, toReal_one]
  have hΨ : toReal (psiM B) *ᵥ y = r • y := by
    have h1 : toReal G.Pm *ᵥ (M *ᵥ v) = toReal G.Pm *ᵥ (r • v) := by rw [hMv]
    rw [hMdef, hX, toReal_mul, toReal_mul, mulVec_mulVec, mulVec_smul] at h1
    rw [show toReal G.Pm * (toReal G.Lm * toReal (psiM B) * toReal G.Pm) =
      toReal G.Pm * toReal G.Lm * toReal (psiM B) * toReal G.Pm by simp only [Matrix.mul_assoc],
      hPL, Matrix.one_mul, ← mulVec_mulVec] at h1
    exact h1
  have hΦΨ : toReal (coxeter B) * toReal (psiM B) = 1 := by
    rw [← toReal_mul, coxeter_mul_psiM hskew hup, toReal_one]
  have hΦ : toReal (coxeter B) *ᵥ y = r⁻¹ • y := by
    have h2 : toReal (coxeter B) *ᵥ (toReal (psiM B) *ᵥ y) = y := by
      rw [mulVec_mulVec, hΦΨ, one_mulVec]
    rw [hΨ, mulVec_smul] at h2
    calc toReal (coxeter B) *ᵥ y = r⁻¹ • (r • toReal (coxeter B) *ᵥ y) := by
          rw [smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
      _ = r⁻¹ • y := by rw [h2]
  refine ⟨y, fun i => ?_, (eigEq_iff_coxeter hskew hup _ _).2 hΦ⟩
  have hterm : ∀ u, 0 ≤ (G.bV u i : ℝ) * v u := fun u =>
    mul_nonneg (by exact_mod_cast G.bV_nonneg u i) (hv u).le
  have hy_i : y i = ∑ u, (G.bV u i : ℝ) * v u := by
    simp [hy, toReal, mulVec, dotProduct, Grip.Pm]
  rw [hy_i]
  calc (0 : ℝ) < (G.bV i i : ℝ) * v i := by rw [G.bV_self]; simpa using hv i
    _ ≤ _ := Finset.single_le_sum (f := fun u => (G.bV u i : ℝ) * v u) (fun u _ => hterm u)
        (Finset.mem_univ i)

/-- Equal Coxeter polynomials over `ℂ` are equal over `ℝ`. -/
lemma coxPoly_real_eq {B B' : Mat n} (h : coxPoly ℂ B = coxPoly ℂ B') :
    coxPoly ℝ B = coxPoly ℝ B' := by
  have hz : (coxeter B).charpoly = (coxeter B').charpoly :=
    Polynomial.map_injective (Int.castRingHom ℂ) (RingHom.injective_int _) h
  simp only [coxPoly, hz]

/-- **Transfer** along admissible changes of orientation. -/
lemma specOut_transfer {A A' : Mat n} (hA : IsSkew A) (h : MoveReach A A')
    {σ σ' : Equiv.Perm (Fin n)} (hσ : UpperLabelled (relabel σ A))
    (hσ' : UpperLabelled (relabel σ' A')) {r : ℝ} (hs : SpecOut (relabel σ' A') r) :
    SpecOut (relabel σ A) r := by
  have hC := coxPoly_moveReach hA h hσ hσ'
  have hR := coxPoly_real_eq hC
  refine ⟨hs.pos, by rw [hR]; exact hs.root, by rw [hR]; exact hs.simple,
    fun μ hμ hne => hs.dom μ (by rw [← hC]; exact hμ) hne, ?_⟩
  have h1 := (posEig_relabel_iff σ').1 hs.ym
  have h2 := posEig_moveReach (moveReach_skew hA h) (moveReach_symm hA h)
    (inv_pos.2 hs.pos) h1
  exact posEig_relabel h2 σ

/-- **The case of a partial grip.** -/
theorem specOut_of_pgrip {A : Mat n} (hA : IsSkew A) (hac : IsAcyclic A) (hconn : IsConnected A)
    {σ : Equiv.Perm (Fin n)} (hσ : UpperLabelled (relabel σ A))
    (hP : ∃ t A1, MoveReach A A1 ∧ Nonempty (PGrip A1 t)) : ∃ r, SpecOut (relabel σ A) r := by
  obtain ⟨A', hA', ⟨G⟩⟩ := exists_grip hA hac hconn hP
  obtain ⟨σ', hσ'⟩ := moveReach_acyclic hA hA' hac
  have hskew' : IsSkew (relabel σ' A') := fun i j => moveReach_skew hA hA' _ _
  exact ⟨_, specOut_transfer hA hA' hσ hσ' (specOut_of_grip hskew' hσ' (G.relabel σ'))⟩

end QuiverMutation
