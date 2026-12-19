import QuiverMutation.Paper.Time.Correct0

/-!
# Correctness of the computable run of Algorithm 8.1

* `runV_eq_true`: what a yes of `runV` means;
* `runV_sound`: a yes is correct (every skew `B`);
* `runV_complete`: a connected mutation-acyclic `B` with `S` indefinite gets a yes;
* `algV_iff`: `algV` (with step 2) decides mutation-acyclicity of connected quivers.
-/

namespace QuiverMutation.Paper

open Matrix Polynomial LPoly

variable {n m : ℕ}

/-- The grid exponent of `B`. -/
def PB (B : Mat (m + 1)) : ℕ := gridP (m + 1) (betaB B)
/-- The margin of `B`. -/
def thB (B : Mat (m + 1)) : ℚ := theta (m + 1) (betaB B)
/-- `ρ̂` for `B`. -/
def tB (B : Mat (m + 1)) (lo : ℕ) : ℚ := rhoHat (PB B) lo
/-- The signs of the chosen column. -/
def sB (B : Mat (m + 1)) (lo : ℕ) (c : Fin (m + 1)) : Fin (m + 1) → ℤ :=
  fun i => sZ (sgnQ (thB B) (adjMQ B (tB B lo) i c))

/-- **What a yes of the run means.** -/
theorem runV_eq_true {D : DescOps} {B : Mat (m + 1)} : runV D B = true ↔
    fCheck B = true ∧ ∃ lo c o, rootLo (fList B) (PB B) = some lo ∧ colQ (thB B) (adjMQ B (tB B lo)) = some c ∧
      (∀ i, sgnQ (thB B) (adjMQ B (tB B lo) i c) ≠ 0) ∧ topoOrd (relZ B (sB B lo c)) = some o ∧
      detCheck (companionAt B o) (fList B) = true ∧ step5Q (companionAt B o) (thB B) (tB B lo) = true ∧
      step6V D (companionAt B o) (thB B) (tB B lo) (Mn (m + 1) (betaB B)) = true := by
  constructor
  · intro h
    unfold runV at h
    split_ifs at h with h1
    refine ⟨by simpa using h1, ?_⟩
    try dsimp only at h
    split at h
    · simp at h
    · rename_i lo hlo
      try dsimp only at h
      split at h
      · simp at h
      · rename_i c hc
        split_ifs at h with h2
        try dsimp only at h
        split at h
        · simp at h
        · rename_i o ho
          try dsimp only at h
          split_ifs at h with h3 h4
          refine ⟨lo, c, o, hlo, hc, fun i => ?_, ho, by simpa using h3, by simpa using h4, h⟩
          intro h0
          apply h2
          rw [List.any_eq_true]
          exact ⟨i, List.mem_finRange i, by simpa using h0⟩
  · rintro ⟨h1, lo, c, o, hlo, hc, hz, ho, h3, h4, h5⟩
    unfold runV
    rw [if_neg (by simpa using h1)]
    try dsimp only
    rw [show rootLo (fList B) (gridP (m + 1) (betaB B)) = some lo from hlo]
    try dsimp only
    rw [show colQ (theta (m + 1) (betaB B)) (adjMQ B (rhoHat (gridP (m + 1) (betaB B)) lo)) = some c from hc]
    try dsimp only
    rw [if_neg (by
      rw [List.any_eq_true]; rintro ⟨i, -, hi⟩; exact hz i (by simpa using hi))]
    rw [show topoOrd (relZ B fun i => sZ (sgnQ (theta (m + 1) (betaB B))
      (adjMQ B (rhoHat (gridP (m + 1) (betaB B)) lo) i c))) = some o from ho]
    try dsimp only
    rw [if_neg (by simpa using h3), if_neg (by simpa using h4)]
    exact h5

/-! ### Soundness -/

lemma one_le_betaB (B : Mat n) : 1 ≤ betaB B := le_max_left _ _

lemma one_le_PB (B : Mat (m + 1)) : 1 ≤ PB B := Nat.succ_pos _

lemma fCheck_monic {B : Mat (m + 1)} (h : fCheck B = true) :
    MonicL (fList B) ∧ (fList B).length = m + 2 := by
  simp only [fCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨h.1.1.2, h.1.2⟩, h.2⟩

lemma isLargest_of_top {F : ℤ[X]} {ρ : ℝ} (h : IsTop (realP F) ρ) : IsLargestRealRoot F ρ :=
  ⟨h.1, fun t ht => h.2 t ht⟩

lemma rootMult_one {F : ℤ[X]} (hF : F ≠ 0) {ρ : ℝ} (hr : (realP F).IsRoot ρ)
    (hd : (derivative (realP F)).eval ρ ≠ 0) : (realP F).rootMultiplicity ρ = 1 := by
  have hF' : realP F ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℝ).injective_int).2 hF
  have h1 := (rootMultiplicity_pos hF').2 hr
  have h2 : ¬ 1 < (realP F).rootMultiplicity ρ := fun h => hd ((one_lt_rootMultiplicity_iff_isRoot hF').1 h).2
  omega

/-- The sign decisions for `K(U)` are exact on every input reaching step 5 (`f_U = f`, `ρ` its largest root). -/
theorem K_signs_exact {B : Mat (m + 1)} (hm : 1 ≤ m) (o : Equiv.Perm (Fin (m + 1))) {ρ : ℝ}
    (hρ : (realP (fU (companionAt B o))).IsRoot ρ) {lo : ℕ} (hlo : gridX (PB B) lo < ρ)
    (hhi : ρ ≤ gridX (PB B) (lo + 1)) (i j : Fin (m + 1)) :
    sgnQ (thB B) (KQ (companionAt B o) (tB B lo) i j) = SignType.sign (KU (companionAt B o) ρ i j) := by
  set U := companionAt B o
  set β := betaB B
  have hn : 2 ≤ m + 1 := by omega
  have hU : IsUnitri U := companionAt_isUnitri B o
  have hβ1 : 1 ≤ β := one_le_betaB B
  have hβU : ∀ a b, a ≠ b → |U a b| ≤ β := companionAt_abs_le (fun a b => abs_le_betaB B a b) o
  have hD2 := two_le_Dn (m + 1) β
  -- the margin
  have hroots : ∀ z : ℂ, ((fU U).map (algebraMap ℤ ℂ)).IsRoot z → ‖z‖ ≤ Dn (m + 1) β :=
    fun z hz => roots_le_D hU hβU hz
  have hUD : ∀ a b, |U a b| ≤ Dn (m + 1) β := fun a b =>
    (abs_le_of_unitri hU hβ1 hβU a b).trans (by
      have := Dn_ge (m + 1) β (by omega); exact_mod_cast (show β ≤ Dn (m + 1) β by
        have : (β : ℝ) ≤ Dn (m + 1) β := by linarith
        exact_mod_cast this))
  have hsmall := isSmall_KU (n := m + 1) hn hD2 hroots hUD ρ i j
  have hmarg : KU U ρ i j ≠ 0 → (Hn (m + 1) β : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) ≤ |KU U ρ i j| :=
    fun h0 => lemma_6_2_b hU hρ h0 hsmall
  -- the error
  have hρD : ρ ≤ Dn (m + 1) β := by
    have := roots_le_D hU hβU (z := (ρ : ℂ)) (by
      rw [isRoot_map_iff_aeval, aeval_ofReal, (realP_isRoot_iff _ _).1 hρ, Complex.ofReal_zero])
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    exact (le_abs_self ρ).trans this
  have hx1 : (1 : ℝ) < gridX (PB B) lo := one_lt_gridX _ _
  have ht : ((tB B lo : ℚ) : ℝ) = gridX (PB B) lo := rhoHat_cast _ _
  have hb : ∀ a b, |((U a b : ℤ) : ℝ)| ≤ (β : ℝ) := fun a b => by
    have := abs_le_of_unitri hU hβ1 hβU a b; exact_mod_cast this
  have hlip := KU_lip (n := m + 1) (U := U) (b := β) (by exact_mod_cast hβ1) hb (T := Dn (m + 1) β)
    (t := gridX (PB B) lo) (t' := ρ) (by linarith) (by linarith) (by linarith) hρD i j
  have hd : |gridX (PB B) lo - ρ| ≤ 2 / 2 ^ (PB B) := by
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    have := gridX_succ (PB B) lo; linarith
  have hLK := LK_le (n := m + 1) (β := β) hn hβ1
  have hs := small_of_lip (β := β) hn (L := LK (m + 1) β (Dn (m + 1) β)) hLK (abs_nonneg _) hd
  have hg := margin_gap (β := β) hn
  refine sgnQ_exact (n := m + 1) (β := β) (by omega) hmarg ?_
  rw [KQ_cast_apply, ht]
  have : 0 ≤ LK (m + 1) β (Dn (m + 1) β) := by unfold LK; positivity
  calc |KU U (gridX (PB B) lo) i j - KU U ρ i j| ≤ LK (m + 1) β (Dn (m + 1) β) * |gridX (PB B) lo - ρ| := hlip
    _ < _ := lt_of_le_of_lt hs hg

/-- **Soundness**: if the computable run answers yes, the quiver is mutation-acyclic. -/
theorem runV_sound (D : DescOps) {B : Mat (m + 1)} (hB : IsSkew B) (h : runV D B = true) : MutationAcyclic B := by
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    refine ⟨[], 1, fun i j hij => ?_⟩
    exact absurd hij (by fin_cases i; fin_cases j; decide)
  obtain ⟨h1, lo, c, o, hlo, -, -, -, h3, h4, h5⟩ := runV_eq_true.1 h
  obtain ⟨hFm, hlen⟩ := fCheck_monic h1
  obtain ⟨ρ, hiso⟩ := rootLo_some hFm (one_le_PB B) hlo
  set U := companionAt B o
  set β := betaB B
  have hU : IsUnitri U := companionAt_isUnitri B o
  have hβ1 : 1 ≤ β := one_le_betaB B
  have hβU : ∀ a b, a ≠ b → |U a b| ≤ β := companionAt_abs_le (fun a b => abs_le_betaB B a b) o
  have hdegF : (rP (fList B)).natDegree ≤ m + 1 := by have := hFm.natDegree; omega
  have hfU : fU U = LP.toPoly (fList B) := (detCheck_iff hU hβ1 hβU hdegF).1 h3
  have hreal : realP (fU U) = rP (fList B) := by rw [hfU]; rfl
  have hF0 : fU U ≠ 0 := by rw [hfU]; exact hFm.toPoly_ne
  have htop : IsTop (realP (fU U)) ρ := by rw [hreal]; exact hiso.top
  have hroot : (realP (fU U)).IsRoot ρ := htop.1
  have hρ1 : 1 < ρ := (one_lt_gridX _ _).trans hiso.lo_lt
  have hsimple : (derivative (realP (fU U))).eval ρ ≠ 0 := by rw [hreal]; exact hiso.simple
  have hPR : PerronRoot U ρ := ⟨isLargest_of_top htop, hρ1, rootMult_one hF0 hroot hsimple⟩
  -- step 5
  have hsg := K_signs_exact (B := B) hm o hroot hiso.lo_lt hiso.le_hi
  obtain ⟨hK, hx0, η, hη, hst⟩ := (step5Q_iff hsg).1 h4
  have hxne : xRow U ρ ≠ 0 := fun e => hx0 0 (by rw [e]; rfl)
  have hpass : PassesSignTest U :=
    ⟨ρ, hPR, xRow U ρ, hxne, xRow_eig hU hroot, hx0, η, hη, hst⟩
  -- step 6
  unfold step6V at h5
  rw [List.any_eq_true] at h5
  obtain ⟨j, -, hj⟩ := h5
  rw [Bool.and_eq_true, List.all_eq_true] at hj
  obtain ⟨hw0, hrow⟩ := hj
  have hw0' : ∀ ℓ, trialQ U (thB B) (tB B lo) (Mn (m + 1) β) j ℓ ≠ 0 := fun ℓ => by
    simpa using hw0 ℓ (List.mem_finRange ℓ)
  obtain ⟨W, hW, hgood⟩ := (D.row_val hU hw0').1 hrow
  obtain ⟨-, hfr⟩ := prop_5_4 hU hw0' hW
  obtain ⟨hsk, hup, hc, hfr'⟩ := frames_of_isFrame hfr
  set V := Wᵀ * U * W
  have hstand : Standing (Vᵀ - V) := ⟨hsk, hup, hgood.1, by rw [hc]; exact hgood.2⟩
  exact prop_4_6 hB hpass hstand hfr'

end QuiverMutation.Paper
