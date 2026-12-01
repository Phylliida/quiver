import QuiverMutation.E2E.A_StepJ

/-!
# E2E (A), the computable step, part 3: the cost of one macro-step

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, item 2 of the remaining (A) work. **`cost_jumpC_le`**: on every input
whose state has entries `≤ E` (no other hypothesis on the input, whatever the oracle answers), one call of
`jumpC A O D w X E` costs at most the explicit polynomial `cJump n a E X Co`, when `|A i j| ≤ a`, `|w i| ≤ W`, and
oracle calls on vectors with entries `≤ V` cost `≤ Co`, for `VJ n a E X D W ≤ V`.

Entry bounds along one call: fired vectors `E1 = E + n²aE³`; the output of the affine jump (in dimension `n + 2`,
from inputs `≤ E1`) `Ee = max E1 1 · (2^{X+1} + 1)` (the budget invariant `Affine.WB` of `affMacroF`); vectors fired
or tested at the end of a block `E2 = Ee + n²aEe³`. Queried vectors: bin tests `D·E2 + 2^X W`, blocked/`NoBlk` tests
`E2`, macro-moves `qV n a E`, the affine jump `2DV₁ + 2V₁·2^X W` with `V₁ = Vq (n+2) (max a 2) (max E1 1) (X+1)`.

The cost `cJump` is the sum of the bins (`n (log X + 1)(Co + 2n)`), the fold root (`4n³(n²+1)`), the blocked branch
(`n` blocked tests, `n` thick tests, one macro-move), the fold branch (`cCtl n`: two PSD tests and the
positive-definiteness bookkeeping, one firing with its bin test, one affine jump
`CFP (n+2) (max a 2) (size (max E1 1)) (X+1) Co` and its end `cFix`) and the within branch (`n²` pair tests, one
macro-move).
-/

namespace QuiverMutation.E2E.A

open Matrix Kac Accel Affine Finset LinN

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### Bounds -/

/-- Entries of fired vectors. -/
def E1 (n a E : ℕ) : ℕ := E + n * n * a * E * E * E
/-- Entries of the output of the affine jump. -/
def Ee (n a E X : ℕ) : ℕ := max (E1 n a E) 1 * (2 ^ (X + 1) + 1)
/-- Entries of the vectors tested at the end of a block. -/
def E2 (n a E X : ℕ) : ℕ := Ee n a E X + n * n * a * Ee n a E X * Ee n a E X * Ee n a E X
/-- The query bound of the affine jump. -/
def V1 (n a E X : ℕ) : ℕ := Vq (n + 2) (max a 2) (max (E1 n a E) 1) (X + 1)
/-- **The query bound of one macro-step.** -/
def VJ (n a E X D W : ℕ) : ℕ :=
  D * E2 n a E X + 2 ^ X * W + qV n a E + E2 n a E X + 2 * D * V1 n a E X + 2 * V1 n a E X * (2 ^ X * W)

/-- The bins. -/
def cBins (n X Co : ℕ) : ℕ := n * ((Nat.size X + 1) * (Co + 2 * n))
/-- One bin test. -/
def cFire (n Co : ℕ) : ℕ := Co + 2 * n
/-- The end of a block continuation. -/
def cFix (n Co : ℕ) : ℕ := 2 * cFire n Co + n * (Co + 2 * n) + (8 * n ^ 4 + 1)
/-- A block continuation. -/
def cCont (n a E X Co : ℕ) : ℕ := CFP (n + 2) (max a 2) (Nat.size (max (E1 n a E) 1)) (X + 1) Co + cFix n Co
/-- A fold step without blocked pair. -/
def cRest (n a E X Co : ℕ) : ℕ := cCtl n + (cFire n Co + cCont n a E X Co)
/-- The blocked scan and move. -/
def cBlk (n Co E : ℕ) : ℕ := n * (Co + 2 * n) + (n * (Co + 2 * n + (cMac n Co E + Co)) + cMac n Co E)
/-- The within-bin search and move. -/
def cWithin (n Co E : ℕ) : ℕ := n * n * (cWB n + (Co + n + (cMac n Co E + Co))) + cMac n Co E
/-- **The cost of one macro-step.** -/
def cJump (n a E X Co : ℕ) : ℕ :=
  cBins n X Co + (4 * n ^ 3 * (n * n + 1) + (cBlk n Co E + cRest n a E X Co + cWithin n Co E))

lemma E_le_E1 (n a E : ℕ) : E ≤ E1 n a E := Nat.le_add_right _ _

lemma E1_le_Ee (n a E X : ℕ) : E1 n a E ≤ Ee n a E X :=
  (le_max_left _ 1).trans (Nat.le_mul_of_pos_right _ (by positivity))

lemma Ee_le_E2 (n a E X : ℕ) : Ee n a E X ≤ E2 n a E X := Nat.le_add_right _ _

lemma E_le_E2 (n a E X : ℕ) : E ≤ E2 n a E X :=
  (E_le_E1 n a E).trans ((E1_le_Ee n a E X).trans (Ee_le_E2 n a E X))

lemma E_le_qV (n a E : ℕ) : 2 * E ≤ qV n a E := by have := le_qV_quad n a E; nlinarith

lemma E2_le_VJ (n a E X D W : ℕ) : E2 n a E X ≤ VJ n a E X D W := by unfold VJ; omega
lemma qV_le_VJ (n a E X D W : ℕ) : qV n a E ≤ VJ n a E X D W := by unfold VJ; omega
lemma bin_le_VJ (n a E X D W : ℕ) : D * E2 n a E X + 2 ^ X * W ≤ VJ n a E X D W := by unfold VJ; omega
lemma aff_le_VJ (n a E X D W : ℕ) :
    2 * D * V1 n a E X + 2 * V1 n a E X * (2 ^ X * W) ≤ VJ n a E X D W := by unfold VJ; omega
lemma blk_le_E1 (n a E : ℕ) : n * n * a * E * E * E + E ≤ E1 n a E := by unfold E1; omega
lemma blk_le_VJ (n a E X D W : ℕ) : n * n * a * E * E * E + E ≤ VJ n a E X D W :=
  (blk_le_E1 n a E).trans ((E1_le_Ee n a E X).trans ((Ee_le_E2 n a E X).trans (E2_le_VJ n a E X D W)))

/-! ### Entries of the output of the affine jump -/

section Out

variable (A : Mat n) (O : RawO n) (S : Finset (Fin n)) (y : Fin n) {Co V a : ℕ}
  (hO : ∀ v : Vec n, SmallV V v → (O.lin v).cost ≤ Co) (hA : ∀ i j, |A i j| ≤ (a : ℤ))
  {Γin : Fin n → Vec n} {E X : ℕ} (hin : ∀ i, SmallV E (Γin i)) (hV : Vq n a E X ≤ V)

include hO hA hin hV in
lemma wb_phase1B {P : Finset (Fin n)} (hPy : y ∉ P) :
    ∀ (l : List (Fin n)) (bud : ℕ) (Γ : Fin n → Vec n), WB y Γin E X Γ bud →
      ∃ bud', WB y Γin E X (phase1B A O S y X P l bud Γ).val bud' := by
  intro l
  induction l with
  | nil => intro bud Γ h; exact ⟨bud, h⟩
  | cons i l ih =>
    intro bud Γ h
    simp only [phase1B, Costed.val_bind]
    have hcs : ∀ a, (Affine.compOf A Γ P i).get a ≠ y := fun a e => hPy (e ▸ compOf_sub A Γ P i a)
    obtain ⟨-, h2⟩ := cost_compRunB_le' A O S y hO hA hin hV h hcs (length_compOf_le A Γ P i)
    exact ih _ _ h2

include hO hA hin hV in
/-- The fueled affine macro keeps entries `≤ E (2^X + 1)`. -/
lemma small_affMacroF (P : Finset (Fin n)) : ∀ i, SmallV (E * (2 ^ X + 1)) ((affMacroF A O S y X Γin P).val i) := by
  unfold affMacroF
  split_ifs with hy
  · intro i j
    refine (hin i j).trans ?_
    exact_mod_cast Nat.le_mul_of_pos_right _ (by positivity)
  · obtain ⟨bud', h⟩ := wb_phase1B A O S y hO hA hin hV hy (nodesOf P) (2 ^ X) Γin (WB.init y hin)
    exact WB.small y hin h

end Out

/-- The affine jump keeps entries `≤ max E 1 · (2^{X+1} + 1)`. -/
lemma small_affJump {A : Mat n} (O : RawO n) {Co V a D W E X : ℕ} {w : Vec n} (hw : SmallV W w)
    (hO : ∀ v : Vec n, SmallV (2 * D * V + 2 * V * W) v → (O.lin v).cost ≤ Co)
    (hA : ∀ i j, |A i j| ≤ (a : ℤ)) (hV : Vq (n + 2) (max a 2) (max E 1) (X + 1) ≤ V)
    {Γ : Fin n → Vec n} (hΓ : ∀ i, SmallV E (Γ i)) (S P : Finset (Fin n)) (y : Fin n) :
    ∀ i, SmallV (max E 1 * (2 ^ (X + 1) + 1)) ((affJump A O D w S y X Γ P).val i) := by
  have hO' : ∀ v : Vec (n + 2), SmallV V v → ((extO O D w).lin v).cost ≤ Co := fun v hv => by
    rw [cost_extO_lin]; exact hO _ (smallV_tv hw hv)
  have h := small_affMacroF (extA A) (extO O D w) (extS S) (cc y) hO' (extA_abs_le A hA)
    (smallV_lift hΓ y) hV (extP P)
  intro i j
  exact h (cc i) (cc j)

/-! ### The cost of the pieces -/

section Cost

variable {A : Mat n} (O : RawO n) {Co V a D W E X : ℕ} {w : Vec n}
  (hlin : ∀ v : Vec n, Small V v → (O.lin v).cost ≤ Co)
  (hquad : ∀ x y a' b : Vec n, Small V x → Small V y → Small V a' → Small V b → (O.quad x y a' b).cost ≤ Co)
  (hA : ∀ i j, |A i j| ≤ (a : ℤ)) (hw : Small W w) (hV : VJ n a E X D W ≤ V)

include hA in
lemma small_fire {E' : ℕ} {Γ : Fin n → Vec n} (hΓ : ∀ i, Small E' (Γ i)) (y σ : Fin n) :
    Small (E1 n a E') (gfireV A Γ y σ y) := by
  rw [gfireV_self]
  have h1 : Small ((n * n * a * E' * E') * E') (gpr A Γ y σ • Γ σ) := (hΓ σ).smul (bil_abs_le hA (hΓ y) (hΓ σ))
  have := (hΓ y).sub h1
  unfold E1
  exact this.mono (by nlinarith)

include hA in
lemma small_fireV {E' : ℕ} {Γ : Fin n → Vec n} (hΓ : ∀ i, Small E' (Γ i)) (y σ : Fin n) :
    ∀ i, Small (E1 n a E') (gfireV A Γ y σ i) := by
  intro i
  by_cases hi : i = y
  · subst hi; exact small_fire hA hΓ i σ
  · rw [agree_fire (A := A) Γ y σ i hi]; exact (hΓ i).mono (E_le_E1 n a E')

include hlin hw hV in
lemma cost_binTest_le {v : Vec n} (hv : Small (E2 n a E X) v) {b : ℤ} (hb : b.toNat ≤ X) :
    (binTest O D w v b).cost ≤ cFire n Co := by
  have hq : Small V ((D : ℤ) • v - (2 : ℤ) ^ b.toNat • w) := by
    have h1 : Small (D * E2 n a E X) ((D : ℤ) • v) := hv.smul (by simp)
    have h2 : Small (2 ^ X * W) ((2 : ℤ) ^ b.toNat • w) := hw.smul (by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) hb)
    exact (h1.sub h2).mono (le_trans (bin_le_VJ n a E X D W) hV)
  simp only [binTest, Costed.cost_bind, Costed.cost_pure, cost_tick, cFire]
  have := hlin _ hq; omega

include hlin hA hw hV in
lemma cost_fireOutC_le {bn : Fin n → ℤ} (hbn : ∀ k, 0 ≤ bn k ∧ bn k ≤ X) {c : GCfg n}
    (hΓ : ∀ i, Small E (c.st i)) (y σ : Fin n) (k : Ctl n) :
    (fireOutC A O D w bn c y σ k).cost ≤ cFire n Co := by
  have hv : Small (E2 n a E X) (gfireV A c.st y σ y) :=
    (small_fire hA hΓ y σ).mono ((E1_le_Ee n a E X).trans (Ee_le_E2 n a E X))
  simp only [fireOutC, Costed.cost_bind, Costed.cost_pure]
  have := cost_binTest_le O hlin hw hV hv (b := bn y) (by have := hbn y; omega)
  omega

include hlin hA hV in
lemma cost_noBlkC_le {Γ : Fin n → Vec n} (hΓ : ∀ i, Small (Ee n a E X) (Γ i)) (S : Finset (Fin n))
    (y : Fin n) : (noBlkC A O S y Γ).cost ≤ n * (Co + 2 * n) := by
  unfold noBlkC
  refine le_trans (cost_allC_le _ _ (Co + 2 * n) fun τ _ => ?_) (by simp)
  split_ifs
  · simp only [Costed.cost_bind, Costed.cost_pure, cost_tick]
    have hq : Small V (Γ y - posR A Γ y τ • Γ τ) := by
      have h1 : Small ((n * n * a * Ee n a E X * Ee n a E X) * Ee n a E X) (posR A Γ y τ • Γ τ) :=
        (hΓ τ).smul (bil_abs_le hA (hΓ y) (hΓ τ))
      exact ((hΓ y).sub h1).mono (le_trans (E2_le_VJ n a E X D W) hV)
    have := hlin _ hq; omega
  · simp

include hlin hA hw hV in
lemma cost_fixC_le {bn : Fin n → ℤ} (hbn : ∀ k, 0 ≤ bn k ∧ bn k ≤ X) {Γe : Fin n → Vec n}
    (hΓe : ∀ i, Small (Ee n a E X) (Γe i)) (y : Fin n) (I : Finset (Fin n)) (rst : Bool) (C P : Finset (Fin n)) :
    (fixC A O D w bn y I rst C P Γe).cost ≤ cFix n Co := by
  have hb : (bn y).toNat ≤ X := by have := hbn y; omega
  have h1 := cost_binTest_le O hlin hw hV ((hΓe y).mono (Ee_le_E2 n a E X)) hb
  have h2 := cost_noBlkC_le O hlin hA hV hΓe (lowB bn y) y
  have h3 : ∀ e nb, (fixTail A O D w bn y C P Γe e nb).cost ≤ cFire n Co := by
    intro e nb
    unfold fixTail
    split_ifs
    · split
      · rename_i σ _
        simp only [Costed.cost_bind, Costed.cost_pure]
        have hv : Small (E2 n a E X) (gfireV A Γe y σ y) := small_fire hA hΓe y σ
        have := cost_binTest_le O hlin hw hV hv hb
        omega
      · simp
    · simp
  unfold fixC cFix
  simp only [Costed.cost_bind, cost_tick]
  have := h3 (if (binTest O D w (Γe y) (bn y)).val = true then
      ⟨Γe, some y, I, ∅, rst, if ∃ τ ∈ C, 0 < pSB A bn Γe y τ then some C else none⟩
    else ⟨Γe, none, ∅, ∅, false, none⟩) (noBlkC A O (lowB bn y) y Γe).val
  omega

include hlin hA hw hV in
lemma cost_contC_le {bn : Fin n → ℤ} (hbn : ∀ k, 0 ≤ bn k ∧ bn k ≤ X) {Γ0 : Fin n → Vec n}
    (hΓ0 : ∀ i, Small (E1 n a E) (Γ0 i)) (y : Fin n) (I : Finset (Fin n)) (rst : Bool) (C : Finset (Fin n)) :
    (contC A O D w X bn Γ0 y I rst C).cost ≤ cCont n a E X Co := by
  have hb : (bn y).toNat ≤ X := by have := hbn y; omega
  have hw' : SmallV (2 ^ X * W) ((2 : ℤ) ^ (bn y).toNat • w) := hw.smul (by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) hb)
  have hO : ∀ v : Vec n, SmallV (2 * D * V1 n a E X + 2 * V1 n a E X * (2 ^ X * W)) v → (O.lin v).cost ≤ Co :=
    fun v hv => hlin v (fun i => (hv i).trans (by unfold VJ at hV; exact_mod_cast (by omega)))
  have hΓ0' : ∀ i, SmallV (E1 n a E) (Γ0 i) := fun i => hΓ0 i
  have hc := cost_affJump_le O hw' hO hA le_rfl hΓ0' (lowB bn y) (C.filter (· ∈ lowB bn y)) y
  have hs := small_affJump O hw' hO hA le_rfl hΓ0' (lowB bn y) (C.filter (· ∈ lowB bn y)) y
  have hf := cost_fixC_le O hlin hA hw hV hbn (fun i => hs i) y I rst C (C.filter (· ∈ lowB bn y))
  unfold contC cCont
  simp only [Costed.cost_bind]
  unfold V1 at hc
  omega

include hlin hA hw hV in
lemma cost_restC_le {bn : Fin n → ℤ} (hbn : ∀ k, 0 ≤ bn k ∧ bn k ≤ X) {c : GCfg n}
    (hΓ : ∀ i, Small E (c.st i)) (y : Fin n) : (restC A O D w X bn c y).cost ≤ cRest n a E X Co := by
  have hF : ∀ (c' : GCfg n) (σ : Fin n) (k : Ctl n), c'.st = c.st →
      (fireOutC A O D w bn c' y σ k).cost ≤ cFire n Co := fun c' σ k hst =>
    cost_fireOutC_le O hlin hA hw hV hbn (fun i => hst ▸ hΓ i) y σ k
  have hC : ∀ (Γ0 : Fin n → Vec n) (I : Finset (Fin n)) (rst : Bool) (C : Finset (Fin n)),
      (∀ i, Small (E1 n a E) (Γ0 i)) → (contC A O D w X bn Γ0 y I rst C).cost ≤ cCont n a E X Co :=
    fun Γ0 I rst C h => cost_contC_le O hlin hA hw hV hbn h y I rst C
  have hΓ1 : ∀ i, Small (E1 n a E) (c.st i) := fun i => (hΓ i).mono (E_le_E1 n a E)
  unfold restC cRest
  simp only [Costed.cost_bind, cost_tick]
  split
  · rename_i σ _
    simp only [Costed.cost_bind, Costed.cost_pure]
    have := hF c σ (batCtl (ctlOf A bn c y) σ) rfl; omega
  · split
    · rename_i C _
      simp only [Costed.cost_bind, Costed.cost_pure]
      have := hC c.st c.I c.rst C hΓ1; omega
    · split
      · rename_i σ _
        split_ifs
        · simp only [Costed.cost_bind, Costed.cost_pure]
          have := hF c σ ⟨(ctlOf A bn c y).I, ∅, (ctlOf A bn c y).rst, none⟩ rfl; omega
        · simp only [Costed.cost_bind, Costed.cost_pure]
          set c1 := fireOutC A O D w bn c y σ
            ⟨(ctlOf A bn c y).I, ∅, (ctlOf A bn c y).rst, startAff A bn c.st y (ctlOf A bn c y) σ⟩ with hc1
          have h1 : c1.cost ≤ cFire n Co := hF c σ ⟨(ctlOf A bn c y).I, ∅, (ctlOf A bn c y).rst,
            startAff A bn c.st y (ctlOf A bn c y) σ⟩ rfl
          have hst : c1.val.st = gfireV A c.st y σ := by
            rw [hc1]; simp only [fireOutC, Costed.val_bind, Costed.val_pure]; split_ifs <;> rfl
          have h2 : (afterStartC A O D w X bn y c1.val).cost ≤ cCont n a E X Co := by
            unfold afterStartC
            split
            · rename_i C _
              exact hC _ _ _ C (fun i => by rw [hst]; exact small_fireV hA hΓ y σ i)
            · simp
          omega
      · split
        · rename_i σ _
          simp only [Costed.cost_bind, Costed.cost_pure]
          have := hF ⟨c.st, some y, (rndCtl A bn c.st y (ctlOf A bn c y)).I,
            (rndCtl A bn c.st y (ctlOf A bn c y)).B, (rndCtl A bn c.st y (ctlOf A bn c y)).rst, none⟩ σ
            (batCtl (rndCtl A bn c.st y (ctlOf A bn c y)) σ) rfl
          omega
        · simp

include hlin hquad hA hV in
lemma cost_blockedMoveC_le (bn : Fin n → ℤ) {c : GCfg n} (hΓ : ∀ i, Small E (c.st i)) (y : Fin n) :
    (blockedMoveC A O E bn c y).cost ≤ n * (Co + 2 * n + (cMac n Co E + Co)) + cMac n Co E := by
  have hqV : qV n a E ≤ V := le_trans (by unfold VJ; omega) hV
  have hbl : ∀ σ, (blockedC A O bn c.st y σ).cost ≤ Co + 2 * n := fun σ => by
    refine cost_blockedC_le A O bn c.st y σ (hlin _ ?_)
    have h1 : Small ((n * n * a * E * E) * E) (gpr A c.st y σ • c.st σ) :=
      (hΓ σ).smul (bil_abs_le hA (hΓ y) (hΓ σ))
    refine (h1.sub (hΓ y)).mono (le_trans ?_ hV)
    exact blk_le_VJ n a E X D W
  have hbt : ∀ σ, (blkThickC A O E bn c.st y σ).cost ≤ Co + 2 * n + (cMac n Co E + Co) := fun σ => by
    unfold blkThickC
    simp only [Costed.cost_bind]
    have h1 := hbl σ
    split_ifs
    · have := cost_thickC O hlin hquad hA (hΓ σ) (hΓ y) hqV; omega
    · simp only [Costed.cost_pure]; omega
  have hf := cost_findC_le (List.finRange n) (blkThickC A O E bn c.st y) hbt
  rw [List.length_finRange] at hf
  unfold blockedMoveC
  simp only [Costed.cost_bind]
  split
  · rename_i σ _
    simp only [moveC, Costed.cost_bind, Costed.cost_pure]
    have := cost_macroNewC O hlin hA (hΓ σ) (hΓ y) hqV; omega
  · simp only [Costed.cost_pure]; omega

include hlin hquad hA hV in
lemma cost_withinC_le (bn : Fin n → ℤ) {c : GCfg n} (hΓ : ∀ i, Small E (c.st i)) :
    (withinC A O E bn c).cost ≤ cWithin n Co E := by
  have hqV : qV n a E ≤ V := le_trans (by unfold VJ; omega) hV
  have ht : ∀ ij : Fin n × Fin n, (withinTestC A O E bn c.st ij).cost ≤ cWB n + (Co + n + (cMac n Co E + Co)) := by
    intro ij
    unfold withinTestC
    simp only [Costed.cost_bind, cost_tick]
    split_ifs
    · simp only [Costed.cost_bind]
      have hl := cost_ltC O hlin (x := c.st ij.1) (y := c.st ij.2)
        (((hΓ ij.2).sub (hΓ ij.1)).mono (le_trans (by have := E_le_qV n a E; omega) hqV))
      have hth := cost_thickC O hlin hquad hA (hΓ ij.1) (hΓ ij.2) hqV
      split_ifs
      · omega
      · simp only [Costed.cost_pure]; omega
    · simp
  have hf := cost_findC_le ((List.finRange n).product (List.finRange n)) (withinTestC A O E bn c.st) ht
  have hlen : ((List.finRange n).product (List.finRange n)).length = n * n := by
    have : (List.finRange n).product (List.finRange n) = (List.finRange n) ×ˢ (List.finRange n) := rfl
    rw [this, List.length_product, List.length_finRange]
  rw [hlen] at hf
  unfold withinC cWithin
  simp only [Costed.cost_bind]
  split
  · rename_i ij _
    simp only [moveC, Costed.cost_bind, Costed.cost_pure]
    have := cost_macroNewC O hlin hA (hΓ ij.1) (hΓ ij.2) hqV; omega
  · simp only [Costed.cost_pure]; omega

include hlin hquad hA hw hV in
/-- **The cost of one macro-step**, on every input whose state has entries `≤ E`. -/
theorem cost_jumpC_le {c : GCfg n} (hΓ : ∀ i, Small E (c.st i)) :
    (jumpC A O D w X E c).cost ≤ cJump n a E X Co := by
  have hbins : (binsC O D w X c.st).cost ≤ cBins n X Co := by
    unfold binsC cBins
    refine cost_tabC_le _ fun k => cost_binC_le O fun b hb => hlin _ ?_
    have h1 : Small (D * E) ((D : ℤ) • c.st k) := (hΓ k).smul (by simp)
    have h2 : Small (2 ^ X * W) ((2 : ℤ) ^ b • w) := hw.smul (by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) hb)
    refine (h1.sub h2).mono (le_trans ?_ hV)
    have := Nat.mul_le_mul_left D (E_le_E2 n a E X)
    have := bin_le_VJ n a E X D W
    omega
  have hbn : ∀ k, 0 ≤ (binsC O D w X c.st).val k ∧ (binsC O D w X c.st).val k ≤ X := fun k => by
    simp only [binsC, val_tabC, binC]
    exact floorSearchC_mem _ _ _ _ (by positivity)
  unfold jumpC cJump
  simp only [Costed.cost_bind, cost_foldRootC]
  have hR := cost_restC_le O hlin hA hw hV hbn hΓ
  have hB := cost_blockedMoveC_le O hlin hquad hA hV (binsC O D w X c.st).val hΓ
  have hW := cost_withinC_le O hlin hquad hA hV (binsC O D w X c.st).val hΓ
  split
  · rename_i y _
    simp only [Costed.cost_bind]
    have hsc := cost_anyC_le (List.finRange n) (blockedC A O (binsC O D w X c.st).val c.st y)
      (c := Co + 2 * n) fun σ => by
        refine cost_blockedC_le A O _ c.st y σ (hlin _ ?_)
        have h1 : Small ((n * n * a * E * E) * E) (gpr A c.st y σ • c.st σ) :=
          (hΓ σ).smul (bil_abs_le hA (hΓ y) (hΓ σ))
        refine (h1.sub (hΓ y)).mono (le_trans ?_ hV)
        exact blk_le_VJ n a E X D W
    rw [List.length_finRange] at hsc
    have hR' := hR y
    unfold cBlk
    split_ifs
    · have := hB y; omega
    · omega
  · unfold cBlk; omega

end Cost

end QuiverMutation.E2E.A
