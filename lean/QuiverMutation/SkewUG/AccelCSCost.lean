import QuiverMutation.SkewUG.AccelCS
import QuiverMutation.SkewUG.MCost2S

/-!
# Computable symmetrizable ACCEL-R: cost on every input (SKEWAFF4)

Species version of `AccelCost.lean` (cost model there: unit ticks, oracle queries on vectors with entries `≤ V`
cost `≤ Co`). On every input, with the cap test implying entries `≤ E`:

* `cost_reduceCS_le`: REDUCE with budget `b` costs `≤ b·cRedStepS` (`cTpS` for the T-test, `4n³ + psdCostS n` for
  the selection and the PSD test, `Ca` for the affine macro); `cost_affMacro_fire` gives `Ca = CFS n a (VL n a E) X Co`
  (`cost_affMacroFS_le` on the fired state);
* **`cost_accelCS_le`**: the main loop with budget `b` on `I` costs `≤ cIterS·((b+1)(|I|+1) + |I|)`, and
  `≤ cIterS·((b − b')(|I|+1) + |I|)` when it returns with `b'` left. `cIterS` contains the fast rank-2 macro cost
  `cR2` (polynomial in `log Bn`, `cR2_le`).
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix Accel

variable {n : ℕ}

/-- The cost of one REDUCE iteration. -/
def cRedStepS (n Co Ca : ℕ) : ℕ := cTpS n Co + 4 * n * n * n + psdCostS n + Ca

/-- The cost of the thick search. -/
def cFindS (n Co R F : ℕ) : ℕ := n * n * (8 * n * n + (cR2 n Co R F + Co))

/-- The cost of one iteration of the main loop. -/
def cIterS (n Co R F Ca Ub : ℕ) : ℕ :=
  n * n * n + cFindS n Co R F + 8 * n * n + cR2 n Co R F + cTop n Co + (Ub + 1) * cRedStepS n Co Ca

lemma psdCostS_mono {r s : ℕ} (h : r ≤ s) : psdCostS r ≤ psdCostS s := by
  unfold psdCostS; gcongr

section Cost

variable (G : Mat n) (O : RawO n) {Co V a E : ℕ} (hlin : ∀ v : Vec n, Small V v → (O.lin v).cost ≤ Co)
  (hG : ∀ i j, |G i j| ≤ (a : ℤ)) {cap : (Fin n → Vec n) → Bool}
  (hcapE : ∀ Γ, cap Γ = true → ∀ k, Small E (Γ k))
include hlin hG hcapE

/-- The affine macro on the fired state of a capped state. -/
lemma cost_affMacro_fire {X : ℕ} (hVA : VwS n a (VL n a E * (2 ^ X + 1)) ≤ V) (S : Finset (Fin n))
    (y : Fin n) {Γ : Fin n → Vec n} (hc : cap Γ = true) (i : Fin n) (P : Finset (Fin n)) :
    (affMacroFS G O S y X (fireAtS G Γ y i) P).cost ≤ CFS n a (VL n a E) X Co := by
  have hΓ := hcapE Γ hc
  refine cost_affMacroFS_le G O S y (fun v hv => hlin v (fun k => (hv k).trans (by exact_mod_cast hVA))) hG
    (fun k => ?_) P
  by_cases hk : k = y
  · subst hk
    simp only [fireAtS, posS, Function.update_self]
    exact (small_cvec G hG (hΓ i) (hΓ k)).2.2
  · simp only [fireAtS, Function.update_of_ne hk]
    exact (hΓ k).mono (le_VL n a E)

variable {X : ℕ} {Ca : ℕ}
  (haffC : ∀ (S : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) (i : Fin n) (P : Finset (Fin n)),
    cap Γ = true → (affMacroFS G O S y X (fireAtS G Γ y i) P).cost ≤ Ca)
include haffC

/-- **REDUCE costs at most `b · cRedStepS`** with a budget of `b` macros, on every input. -/
lemma cost_reduceCS_le (hV : VL n a E ≤ V) (S : Finset (Fin n)) (y : Fin n) :
    ∀ (b : ℕ) (P : Finset (Fin n)) (Γ : Fin n → Vec n) (k : ℕ),
      (reduceCS G O X cap S y b P Γ k).cost ≤ b * cRedStepS n Co Ca := by
  have hS : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hpsd := psdCostS_mono hS
  have hVw : VwS n a E ≤ V := le_trans (by unfold VwS VL; omega) hV
  intro b
  induction b with
  | zero => intro P Γ k; simp [reduceCS]
  | succ b ih =>
    intro P Γ k
    unfold reduceCS
    split_ifs with hc
    · simp
    · have hcap : cap Γ = true := by simpa using hc
      have ht := cost_tposCS_small G O S y (fun v hv => hlin v hv) hG (W := E)
        (fun k => hcapE Γ hcap k) hVw
      have hX : (b + 1) * cRedStepS n Co Ca = b * cRedStepS n Co Ca + cRedStepS n Co Ca := Nat.succ_mul _ _
      have hR : cRedStepS n Co Ca = cTpS n Co + 4 * n * n * n + psdCostS n + Ca := rfl
      simp only [Costed.cost_bind]
      split_ifs
      · simp only [Costed.cost_pure]; omega
      · rcases selCS G S y Γ with _ | i
        · simp only [Costed.cost_pure]; omega
        · simp only [Costed.cost_bind, cost_tick]
          split_ifs
          · simp only [Costed.cost_bind]
            have h2 := haffC S y Γ i (insert i P) hcap
            have h3 := ih (insert i P) (affMacroFS G O S y X (fireAtS G Γ y i) (insert i P)).val (k + 1)
            omega
          · have h3 := ih ∅ (fireAtS G Γ y i) (k + 1)
            omega

variable {R F : ℕ}
  (hquad : ∀ x y a b : Vec n, Small V x → Small V y → Small V a → Small V b → (O.quad x y a b).cost ≤ Co)
include hquad

lemma cost_findThickCS (hVR : VR n a E R ≤ V) {I : Finset (Fin n)} {Γ : Fin n → Vec n}
    (hΓ : ∀ k, Small E (Γ k)) : (findThickCS G O cap R F I Γ).cost ≤ cFindS n Co R F := by
  unfold findThickCS cFindS
  rw [← length_allPairs n]
  refine cost_findC_le _ _ fun p => ?_
  unfold thickPairCS
  split_ifs
  · simp only [Costed.cost_bind, cost_tick]
    have := cost_thickR2C_le G O hlin hG hcapE hVR hquad F hΓ p.1 p.2
    omega
  · simp

/-- **The cost of the main loop on every input.** -/
theorem cost_accelCS_le (hqV : qV n a E ≤ V) (hVR : VR n a E R ≤ V) (Ub : ℕ) :
    ∀ (budget : ℕ) (I : Finset (Fin n)) (Γ : Fin n → Vec n),
      (accelCS G O X cap R F Ub budget I Γ).cost ≤
          cIterS n Co R F Ca Ub * ((budget + 1) * (I.card + 1) + I.card) ∧
        ∀ p, (accelCS G O X cap R F Ub budget I Γ).val = some p →
          (accelCS G O X cap R F Ub budget I Γ).cost ≤
            cIterS n Co R F Ca Ub * ((budget - p.1.2) * (I.card + 1) + I.card) := by
  have hVL : VL n a E ≤ V := le_trans (Nat.le_add_right _ _) hVR
  set K := cIterS n Co R F Ca Ub with hK
  intro budget
  induction budget using Nat.strong_induction_on with
  | _ b ihb =>
  intro I
  induction hI : I.card using Nat.strong_induction_on generalizing I with
  | _ m ihI =>
  intro Γ
  rw [accelCS.eq_1]
  split_ifs with h0 hb hc <;> try (simp; done)
  have hcap : cap Γ = true := by simpa using hc
  have hΓ := hcapE Γ hcap
  have hfind := cost_findThickCS G O hlin hG hcapE haffC hquad hVR (I := I) (F := F) hΓ
  have htop := cost_topC O hlin (I := I) hΓ hqV
  have hX1 : 1 ≤ (b + 1) * (m + 1) + m := by nlinarith
  have hK0 : n * n * n + ((findThickCS G O cap R F I Γ).cost + (topC O I Γ).cost) ≤ K := by
    simp only [hK, cIterS]; omega
  simp only [Costed.cost_bind, Costed.val_bind, cost_tick]
  rcases hth : (findThickCS G O cap R F I Γ).val with _ | ⟨i, j⟩
  · -- an episode
    dsimp only
    simp only [Costed.cost_bind, Costed.val_bind]
    rcases hto : (topC O I Γ).val with _ | y
    · simp only [Costed.cost_pure, Costed.val_pure, add_zero]
      exact ⟨le_K_mul hK0 hX1, fun p hp => by simp at hp⟩
    dsimp only
    split_ifs with hy
    swap
    · simp only [Costed.cost_pure, add_zero]
      exact ⟨le_K_mul hK0 hX1, fun p hp => by simp at hp⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := Finset.card_pos.2 ⟨y, hy⟩; omega⟩
    have hcard : (I.erase y).card = m' := by rw [Finset.card_erase_of_mem hy, hI]; rfl
    obtain ⟨hany1, hsucc1⟩ := ihI m' (by omega) (I.erase y) hcard Γ
    simp only [Costed.cost_bind, Costed.val_bind]
    rcases hr1 : (accelCS G O X cap R F Ub b (I.erase y) Γ).val with _ | ⟨⟨Γ1, b1⟩, hb1⟩
    · refine ⟨?_, fun p hp => by simp at hp⟩
      simp only [Costed.cost_pure, add_zero]
      have := K_add (c := n * n * n + ((findThickCS G O cap R F I Γ).cost + (topC O I Γ).cost)) (by omega)
        hany1 (ar_ep0 b m')
      omega
    have hs1 := hsucc1 _ hr1
    have hb1' : b1 ≤ b := hb1
    dsimp only
    simp only [Costed.cost_bind, Costed.val_bind]
    have hred := cost_reduceCS_le G O hlin hG hcapE haffC hVL (I.erase y) y (Ub + 1) ∅ Γ1 0
    have hc1 : n * n * n + ((findThickCS G O cap R F I Γ).cost + (topC O I Γ).cost) +
        (reduceCS G O X cap (I.erase y) y (Ub + 1) ∅ Γ1 0).cost ≤ K := by
      simp only [hK, cIterS]; omega
    rcases hr2 : (reduceCS G O X cap (I.erase y) y (Ub + 1) ∅ Γ1 0).val with _ | ⟨Γ2, k⟩
    · refine ⟨?_, fun p hp => by simp at hp⟩
      simp only [Costed.cost_pure, add_zero]
      have := K_add hc1 hs1 (ar_ep1 hb1')
      omega
    dsimp only
    split_ifs with hk
    swap
    · refine ⟨?_, fun p hp => by simp at hp⟩
      simp only [Costed.cost_pure, add_zero]
      have := K_add hc1 hs1 (ar_ep1 hb1')
      omega
    obtain ⟨hany3, hsucc3⟩ := ihb (b1 - k - 1) (by omega) I Γ2
    rw [hI] at hany3 hsucc3
    simp only [Costed.cost_bind, Costed.cost_pure, add_zero]
    refine ⟨?_, fun p hp => ?_⟩
    · have := K_add2 hc1 hs1 hany3 (ar_ep2 hb1' hk)
      omega
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
      have hq2 : q.1.2 ≤ b1 - k - 1 := q.2
      have := K_add2 hc1 hs1 (hsucc3 q hq) (ar_ep3 hb1' hk hq2)
      simp only
      omega
  · -- a thick macro
    dsimp only
    have hmac := cost_r2C_le G O hlin hG hcapE hVR F hΓ i j
    have hc0 : n * n * n + (findThickCS G O cap R F I Γ).cost + (8 * n * n + (r2C G O cap R F Γ i j).cost) ≤ K := by
      simp only [hK, cIterS]; omega
    simp only [Costed.cost_bind, Costed.val_bind, Costed.cost_pure, Costed.val_pure, add_zero, cost_tick]
    obtain ⟨hany, hsucc⟩ := ihb (b - 1) (by omega) I (r2C G O cap R F Γ i j).val
    rw [hI] at hany hsucc
    refine ⟨?_, fun p hp => ?_⟩
    · have := K_add hc0 hany (ar_thick_any hb)
      omega
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
      have hq2 : q.1.2 ≤ b - 1 := q.2
      have := K_add hc0 (hsucc q hq) (ar_thick_succ hq2 hb)
      simp only
      omega

end Cost

/-- **The cost of the computable symmetrizable ACCEL-R with the entry cap `capOK E`, on every input**: with the
fueled affine macro (exponent `X`), rank-2 search range `R` and fuel `F`, the loop with budget `b` on `I` costs at most
`cIterS n Co R F (CFS n a (VL n a E) X Co) Ub · ((b + 1)(|I| + 1) + |I|)`. -/
theorem cost_accelCS_capOK (G : Mat n) (O : RawO n) {a Co V E X R F : ℕ}
    (hG : ∀ i j, |G i j| ≤ (a : ℤ)) (hlin : ∀ v : Vec n, Small V v → (O.lin v).cost ≤ Co)
    (hquad : ∀ x y p q : Vec n, Small V x → Small V y → Small V p → Small V q → (O.quad x y p q).cost ≤ Co)
    (hqV : qV n a E ≤ V) (hVR : VR n a E R ≤ V) (hVA : VwS n a (VL n a E * (2 ^ X + 1)) ≤ V)
    (Ub budget : ℕ) (I : Finset (Fin n)) (Γ : Fin n → Vec n) :
    (accelCS G O X (capOK E) R F Ub budget I Γ).cost ≤
      cIterS n Co R F (CFS n a (VL n a E) X Co) Ub * ((budget + 1) * (I.card + 1) + I.card) :=
  (cost_accelCS_le G O hlin hG (fun _ hc k => capOK_small hc k)
    (fun S y _ i P hc => cost_affMacro_fire G O hlin hG (fun _ hc k => capOK_small hc k) hVA S y hc i P)
    hquad hqV hVR Ub budget I Γ).1

end QuiverMutation.SkewUG.AccS
