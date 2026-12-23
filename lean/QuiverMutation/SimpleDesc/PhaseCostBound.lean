import QuiverMutation.SimpleDesc.PhaseCostVal
import QuiverMutation.SimpleDesc.PhaseOuter

/-!
# PHASE with a step counter: cost bounds on every input

The fuels of `descendPhC` bound every loop, so the bounds hold on **every** input (no validity hypothesis).

* `cost_phaseC_le`: one phase with the fuels `phaseFuel n Z` costs at most `2130 n⁴` steps (`1 ≤ n`).
  This is the every-input bound for `descendPh` as defined: a phase has at most `2n + 1` component sorts (one per
  label of the sweep list, one per enlargement), and on an input that is not valid each of them may use its whole
  fuel (`4n² + 1` positive firings or `96n² + 1` corrections), each firing updating the `n` pairings. (On valid
  inputs `PHASE-PROOF.md` §11 counts `O(n²)` per phase; that count uses validity: degrees `≤ 4`,
  `LinN.play_length_sq`, Lemma 5.3.)
* `descendPhC_cost_le`: `(descendPhC (phaseFuel n Z) U h₀ (outerFuel n Z)).cost ≤ 1200000000 · n⁷ · Z²` for
  `1 ≤ n`, `1 ≤ Z`, on every input (with `phase_total_le`: at most `520766 n³ Z²` phases).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix QuiverMutation.Costed

variable {n : ℕ}

/-! ### Generic loops -/

lemma cost_gsolveC_le : ∀ (k : ℕ) (M : Fin k → Fin k → ℚ) (r : Fin k → ℚ), (gsolveC k M r).cost ≤ 3 * k ^ 3
  | 0, _, _ => by simp [gsolveC]
  | k + 1, M, r => by
    simp only [gsolveC, cost_bind, cost_tick]
    split
    · simp only [cost_pure]
      have := Nat.le_self_pow (n := 3) (by norm_num) (k + 1)
      omega
    · simp only [cost_bind, cost_tick, cost_pure]
      calc _ ≤ k + 1 + (3 * k * k + 3 * k + (3 * k ^ 3 + (2 * k + 2 + 0))) := by
            gcongr; exact cost_gsolveC_le _ _ _
        _ ≤ 3 * (k + 1) ^ 3 := by nlinarith

lemma cost_growLoopC_le (G : Mat n) (A : Finset (Fin n)) :
    ∀ (k : ℕ) (b g : Vec n), (growLoopC G A k b g).cost ≤ (k + 1) * (3 * n + 2)
  | 0, _, _ => by simp [growLoopC]
  | k + 1, b, g => by
    simp only [growLoopC, cost_bind, cost_tick]
    split
    · simp only [cost_pure]; nlinarith
    · rename_i l hl
      simp only [cost_bind, cost_tick]
      split_ifs
      · simp only [cost_pure]; nlinarith
      · simp only [cost_bind, cost_tick]
        have := cost_growLoopC_le G A k (b + ev l) (fun m => g m + G m l)
        nlinarith

lemma cost_compC (G : Mat n) (A : Finset (Fin n)) (j : Fin n) : (compC G A j).cost = n * (n * n + 2 * n) := by
  simp [compC]

lemma cost_bindC_le (x : PO n) (f : Vec n → Costed (PO n)) {B : ℕ} (h : ∀ W, (f W).cost ≤ B) :
    (bindC x f).cost ≤ B := by
  cases x <;> simp [bindC, h]

namespace Ctx

variable (c : Ctx n)

lemma length_delList_le (J : Finset (Fin n)) (d : Vec n) : (c.delList J d).length ≤ n := by
  unfold delList
  exact (List.length_filter_le _ _).trans (by simp)

lemma length_posList_le (W : Vec n) : (c.posList W).length ≤ n := by
  unfold posList
  exact (List.length_filter_le _ _).trans (by simp)

lemma cost_chkThenC_le (W : Vec n) (k : Costed (PO n)) {B : ℕ} (h : k.cost ≤ B) :
    (c.chkThenC W k).cost ≤ 2 * n + 9 + B := by
  simp only [chkThenC, cost_bind, cost_tick]
  split <;> simp [h]

lemma cost_chkC_le (W : Vec n) : (c.chkC W).cost ≤ 2 * n + 9 := by
  simpa using c.cost_chkThenC_le W (pure (.cont W)) (B := 0) (by simp)

lemma cost_sweepC_le : ∀ (l : List (Fin n)) (W : Vec n), (c.sweepC l W).cost ≤ l.length * (4 * n + 11)
  | [], _ => by simp [sweepC]
  | i :: l, W => by
    simp only [sweepC, cost_bind, cost_tick, List.length_cons]
    have := c.cost_chkThenC_le (c.fire W i) _ (cost_sweepC_le l (c.fire W i))
    nlinarith

lemma cost_pdSortC_le (C : Finset (Fin n)) :
    ∀ (k : ℕ) (W pv : Vec n), (c.pdSortC C k W pv).cost ≤ (k + 1) * (6 * n + 10)
  | 0, _, _ => by simp [pdSortC]
  | k + 1, W, pv => by
    simp only [pdSortC, cost_bind, cost_tick]
    split
    · simp only [cost_pure]; nlinarith
    · rename_i l hl
      simp only [cost_bind, cost_tick]
      have := c.cost_chkThenC_le (W + pv l • ev l) _ (cost_pdSortC_le C k (W + pv l • ev l) (c.updP pv (pv l) l))
      nlinarith

lemma cost_corrLoopC_le (J : Finset (Fin n)) :
    ∀ (k : ℕ) (W pv : Vec n), (c.corrLoopC J k W pv).cost ≤ (k + 1) * (4 * n + 1)
  | 0, _, _ => by simp [corrLoopC]
  | k + 1, W, pv => by
    simp only [corrLoopC, cost_bind, cost_tick]
    split
    · simp only [cost_pure]; nlinarith
    · rename_i l hl
      simp only [cost_bind, cost_tick]
      have := cost_corrLoopC_le J k (W + pv l • ev l) (c.updP pv (pv l) l)
      nlinarith

lemma cost_foldTC_le (J : Finset (Fin n)) (d W pv : Vec n) :
    (c.foldTC J d W pv).cost ≤ 3 * n ^ 3 + 4 * n ^ 2 + 13 * n + 3 := by
  simp only [foldTC, cost_bind, cost_tick, cost_pure]
  have hk := c.length_delList_le J d
  have hg := cost_gsolveC_le (c.delList J d).length
    (fun a b => (c.G ((c.delList J d).get a) ((c.delList J d).get b) : ℚ))
    (fun a => (pv ((c.delList J d).get a) : ℚ))
  have h3 : (c.delList J d).length ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hk 3
  have h4 : n * ((c.delList J d).length + 3) ≤ n * (n + 3) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

lemma cost_affOpC_le (J : Finset (Fin n)) (d : Vec n) (fc : ℕ) (W : Vec n) :
    (c.affOpC J d fc W).cost ≤ 3 * n ^ 3 + 8 * n ^ 2 + 21 * n + 13 + (fc + 1) * (4 * n + 1) := by
  simp only [affOpC, cost_bind, cost_tick]
  split_ifs
  · simp only [cost_pure]; nlinarith
  · simp only [cost_bind, cost_tick]
    have h1 := c.cost_foldTC_le J d W (c.p W)
    have h2 := c.cost_corrLoopC_le J fc (W + (c.foldTC J d W (c.p W)).val)
      (c.p (W + (c.foldTC J d W (c.p W)).val))
    split
    · simp only [cost_pure]; nlinarith
    · rename_i W' _
      have := c.cost_chkC_le W'
      nlinarith
  · simp only [cost_bind, cost_tick]
    have := c.cost_chkC_le (c.reflW J d W)
    nlinarith

/-- The bound of one component sort. -/
def sortBill (n pd fc : ℕ) : ℕ :=
  3 * n ^ 3 + 12 * n ^ 2 + 24 * n + 13 + (fc + 1) * (4 * n + 1) + (pd + 1) * (6 * n + 10)

lemma cost_sortCompC_le (F : Fuel) (C : Finset (Fin n)) (b W : Vec n) :
    (c.sortCompC F C b W).cost ≤ sortBill n F.pd F.corr := by
  unfold sortBill
  simp only [sortCompC, cost_bind, cost_tick]
  split_ifs
  · simp only [cost_bind, cost_tick]
    have := c.cost_affOpC_le C (marks C b) F.corr W
    nlinarith
  · simp only [cost_bind, cost_tick]
    have := c.cost_pdSortC_le C F.pd W (c.p W)
    nlinarith

lemma cost_insertAllC_le (F : Fuel) : ∀ (l : List (Fin n)) (A : Finset (Fin n)) (b : Vec n),
    (c.insertAllC F l A b).cost ≤ l.length * (2 * n ^ 2 + n + (F.grow + 1) * (3 * n + 2))
  | [], _, _ => by simp [insertAllC]
  | j :: l, A, b => by
    simp only [insertAllC, cost_bind, cost_tick, List.length_cons]
    have h1 := cost_growLoopC_le c.G (insert j A) F.grow (Function.update b j 1)
      (fun m => gb c.G (Function.update b j 1) m)
    split
    · rename_i b' _
      have := cost_insertAllC_le F l (insert j A) b'
      nlinarith
    · simp only [cost_pure]; nlinarith
    · simp only [cost_pure]; nlinarith

lemma cost_sortAllC_le (F : Fuel) (A : Finset (Fin n)) (b : Vec n) : ∀ (l : List (Fin n)) (W : Vec n),
    (c.sortAllC F A b l W).cost ≤ l.length * (n ^ 3 + 2 * n ^ 2 + sortBill n F.pd F.corr)
  | [], _ => by simp [sortAllC]
  | j :: l, W => by
    simp only [sortAllC, cost_bind, List.length_cons, cost_compC]
    have h1 := c.cost_sortCompC_le F (comp c.G A j) b W
    have h2 := cost_bindC_le (c.sortCompC F (comp c.G A j) b W).val (c.sortAllC F A b l)
      (fun W' => cost_sortAllC_le F A b l W')
    simp only [val_compC] at *
    nlinarith

lemma cost_chooseJC (A : Finset (Fin n)) (W : Vec n) : (c.chooseJC A W).cost = 4 * n ^ 2 + 9 * n := by
  simp only [chooseJC, cost_bind, cost_tick, cost_pure]; ring

/-- The bound of one enlargement step. -/
def enlBill (n grow pd fc : ℕ) : ℕ :=
  n ^ 3 + 8 * n ^ 2 + 14 * n + 11 + (grow + 1) * (3 * n + 2) + sortBill n pd fc

lemma cost_enlargeC_le (F : Fuel) : ∀ (k : ℕ) (A : Finset (Fin n)) (b W : Vec n),
    (c.enlargeC F k A b W).cost ≤ k * enlBill n F.grow F.pd F.corr
  | 0, _, _, _ => by simp [enlargeC]
  | k + 1, A, b, W => by
    simp only [enlargeC, cost_bind, cost_chooseJC]
    have hE : ∀ (A' : Finset (Fin n)) (b' W' : Vec n), (c.enlargeC F k A' b' W').cost ≤
        k * enlBill n F.grow F.pd F.corr := fun A' b' W' => cost_enlargeC_le F k A' b' W'
    have hk : enlBill n F.grow F.pd F.corr + k * enlBill n F.grow F.pd F.corr =
        (k + 1) * enlBill n F.grow F.pd F.corr := by ring
    split
    · simp only [cost_pure]
      have : 4 * n ^ 2 + 9 * n ≤ enlBill n F.grow F.pd F.corr := by unfold enlBill; nlinarith
      omega
    · rename_i j _
      simp only [cost_bind, cost_tick]
      have key : ∀ K : Costed (PO n), K.cost ≤ n * (2 * n + 1) + ((F.grow + 1) * (3 * n + 2) +
          (n * (n * n + 2 * n) + sortBill n F.pd F.corr + k * enlBill n F.grow F.pd F.corr)) →
          4 * n ^ 2 + 9 * n + (2 * n + 2 + (c.chkThenC (c.fire W j) K).cost) ≤
            (k + 1) * enlBill n F.grow F.pd F.corr := by
        intro K hK
        have h3 := c.cost_chkThenC_le (c.fire W j) K hK
        have : 4 * n ^ 2 + 9 * n + (2 * n + 2) + (2 * n + 9) + n * (2 * n + 1) + (F.grow + 1) * (3 * n + 2) +
            n * (n * n + 2 * n) + sortBill n F.pd F.corr ≤ enlBill n F.grow F.pd F.corr := by
          unfold enlBill; nlinarith
        omega
      apply key
      simp only [cost_bind, cost_tick]
      have hg := cost_growLoopC_le c.G (insert j A) F.grow (Function.update b j 1)
        (fun m => gb c.G (Function.update b j 1) m)
      split
      · simp only [cost_pure]; omega
      · simp only [cost_pure]; omega
      · rename_i b' _
        simp only [cost_bind, cost_compC, val_compC]
        have := c.cost_sortCompC_le F (comp c.G (insert j A) j) b' (c.fire W j)
        have := cost_bindC_le (c.sortCompC F (comp c.G (insert j A) j) b' (c.fire W j)).val
          (c.enlargeC F k (insert j A) b') (fun W' => hE _ _ W')
        omega

/-- The bound of one phase. -/
def phaseBill (n grow pd fc enl : ℕ) : ℕ :=
  2 * n ^ 2 + 4 * n + n * (4 * n + 11) + n + n * (2 * n ^ 2 + n + (grow + 1) * (3 * n + 2)) +
    n * (n ^ 3 + 2 * n ^ 2 + sortBill n pd fc) + enl * enlBill n grow pd fc

lemma cost_phaseC_le_bill (F : Fuel) (W : Vec n) :
    (c.phaseC F W).cost ≤ phaseBill n F.grow F.pd F.corr F.enl := by
  have hl := c.length_posList_le W
  simp only [phaseC, cost_bind, cost_tick]
  split_ifs
  · simp only [cost_pure]; unfold phaseBill; nlinarith
  · have hs := c.cost_sweepC_le (c.posList W) W
    have hs' : (c.sweepC (c.posList W) W).cost ≤ n * (4 * n + 11) :=
      hs.trans (Nat.mul_le_mul_right _ hl)
    have hi := c.cost_insertAllC_le F (c.posList W) ∅ 0
    have hi' : (c.insertAllC F (c.posList W) ∅ 0).cost ≤ n * (2 * n ^ 2 + n + (F.grow + 1) * (3 * n + 2)) :=
      hi.trans (Nat.mul_le_mul_right _ hl)
    have key : ∀ f : Vec n → Costed (PO n), (∀ W₁, (f W₁).cost ≤
        n + n * (2 * n ^ 2 + n + (F.grow + 1) * (3 * n + 2)) +
          (n * (n ^ 3 + 2 * n ^ 2 + sortBill n F.pd F.corr) + F.enl * enlBill n F.grow F.pd F.corr)) →
        n * (2 * n + 1) + 3 * n + ((c.sweepC (c.posList W) W).cost +
          (bindC (c.sweepC (c.posList W) W).val f).cost) ≤ phaseBill n F.grow F.pd F.corr F.enl := by
      intro f hf
      have hb := cost_bindC_le (c.sweepC (c.posList W) W).val f hf
      unfold phaseBill
      nlinarith
    apply key
    intro W₁
    simp only [cost_bind, cost_tick]
    split
    · simp only [cost_pure]; omega
    · simp only [cost_pure]; omega
    · rename_i b _
      simp only [cost_bind]
      have h5 := c.cost_sortAllC_le F (c.posList W).toFinset b (c.posList W) W₁
      have h5' : (c.sortAllC F (c.posList W).toFinset b (c.posList W) W₁).cost ≤
          n * (n ^ 3 + 2 * n ^ 2 + sortBill n F.pd F.corr) := h5.trans (Nat.mul_le_mul_right _ hl)
      have := cost_bindC_le (c.sortAllC F (c.posList W).toFinset b (c.posList W) W₁).val
        (c.enlargeC F F.enl (c.posList W).toFinset b) (fun W' => c.cost_enlargeC_le F F.enl _ b W')
      omega

/-- **One phase costs `O(n⁴)` on every input**: with the fuels `phaseFuel n Z`, at most `2130 n⁴` steps. -/
theorem cost_phaseC_le (hn : 1 ≤ n) (Z : ℕ) (W : Vec n) : (c.phaseC (phaseFuel n Z) W).cost ≤ 2130 * n ^ 4 := by
  refine (c.cost_phaseC_le_bill _ W).trans ?_
  simp only [phaseFuel, phaseBill, enlBill, sortBill]
  have h1 : n ≤ n ^ 2 := by nlinarith
  have h2 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h3 : n ^ 3 ≤ n ^ 4 := by nlinarith
  have h0 : 1 ≤ n ^ 4 := by nlinarith
  nlinarith

lemma cost_callLoopC_le (F : Fuel) {P : ℕ} (hP : ∀ W, (c.phaseC F W).cost ≤ P) :
    ∀ (k : ℕ) (W : Vec n), (c.callLoopC F k W).cost ≤ k * P
  | 0, _ => by simp [callLoopC]
  | k + 1, W => by
    simp only [callLoopC, cost_bind]
    have h1 := hP W
    have e : (k + 1) * P = P + k * P := by ring
    rw [e]
    split
    · simp only [cost_pure]; omega
    · simp only [cost_pure]; omega
    · rename_i W' _ _
      have := cost_callLoopC_le F hP k W'
      omega
    · simp only [cost_pure]; omega
    · simp only [cost_pure]; omega

end Ctx

lemma cost_stepPhC_le (F : Fuel) {P : ℕ} (hP : ∀ (c : Ctx n) W, (c.phaseC F W).cost ≤ P) (E : Mat n)
    (h : Vec n) : (stepPhC F E h).cost ≤ 10 * n ^ 2 + 5 * n + 11 + F.phases * P := by
  simp only [stepPhC, cost_bind, cost_tick]
  split
  · simp only [cost_pure]; nlinarith
  · rename_i x y _
    split_ifs
    all_goals try (simp only [cost_bind, cost_tick, cost_pure]; nlinarith)
    simp only [cost_bind, cost_tick]
    have h1 := Ctx.cost_callLoopC_le ⟨E, h, y⟩ F (hP _) F.phases 0
    split
    · simp only [cost_bind, cost_tick, cost_pure]; nlinarith
    · simp only [cost_pure]; nlinarith
    · simp only [cost_pure]; nlinarith

lemma cost_loopPhC_le (F : Fuel) {S : ℕ} (hS : ∀ (E : Mat n) h, (stepPhC F E h).cost ≤ S) :
    ∀ (fuel : ℕ) (E : Mat n) (h : Vec n), (loopPhC F fuel E h).cost ≤ fuel * (S + 4 * n ^ 3 + 2 * n ^ 2)
  | 0, _, _ => by simp [loopPhC]
  | f + 1, E, h => by
    simp only [loopPhC, cost_bind]
    have h1 := hS E h
    have e : (f + 1) * (S + 4 * n ^ 3 + 2 * n ^ 2) = S + 4 * n ^ 3 + 2 * n ^ 2 + f * (S + 4 * n ^ 3 + 2 * n ^ 2) :=
      by ring
    rw [e]
    split
    · simp only [cost_pure]; omega
    · simp only [cost_pure]; omega
    · rename_i M _
      simp only [cost_bind, cost_tick]
      have := cost_loopPhC_le F hS f (Mᵀ * E * M) (h ᵥ* M)
      omega
    · simp only [cost_pure]; omega

lemma cost_descendPhC_le (F : Fuel) {S : ℕ} (hS : ∀ (E : Mat n) h, (stepPhC F E h).cost ≤ S) (U : Mat n)
    (h₀ : Vec n) (fuel : ℕ) :
    (descendPhC F U h₀ fuel).cost ≤ n + 4 * n ^ 3 + 2 * n ^ 2 + fuel * (S + 4 * n ^ 3 + 2 * n ^ 2) := by
  simp only [descendPhC, cost_bind, cost_tick]
  split_ifs
  · simp
  · have := cost_loopPhC_le F hS fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀)
    omega

lemma outerFuel_le {Z : ℕ} (hn : 1 ≤ n) (hZ : 1 ≤ Z) : outerFuel n Z ≤ 46 * n ^ 2 * Z := by
  unfold outerFuel
  have b : n ≤ n ^ 2 := by nlinarith
  have : n ≤ n ^ 2 * Z := le_trans b (Nat.le_mul_of_pos_right _ hZ)
  have : n * Z ≤ n ^ 2 * Z := Nat.mul_le_mul_right _ b
  have e1 : 22 * n * (n + 1) * Z = 22 * (n ^ 2 * Z) + 22 * (n * Z) := by ring
  have e2 : 46 * n ^ 2 * Z = 46 * (n ^ 2 * Z) := by ring
  rw [e1, e2]
  omega

/-- **Every-input operation count of PHASE**: with the explicit fuels `phaseFuel n Z` and `outerFuel n Z`, the
costed run `descendPhC` (whose value is `descendPh`, `descendPhC_val`) takes at most `1200000000 · n⁷ · Z²`
unit-cost steps, on **every** input `U`, `h₀` (`1 ≤ n`, `1 ≤ Z`). This is the bound for `descendPh` as defined:
`≤ 520766 n³ Z²` phases (`phase_total_le`) of `≤ 2130 n⁴` steps each (`cost_phaseC_le`), plus `O(n³)` per frame
write. `PHASE-PROOF.md` §11's `O(n⁵ Z²)` count uses validity of the input and is not claimed here. -/
theorem descendPhC_cost_le {Z : ℕ} (hn : 1 ≤ n) (hZ : 1 ≤ Z) (U : Mat n) (h₀ : Vec n) :
    (descendPhC (phaseFuel n Z) U h₀ (outerFuel n Z)).cost ≤ 1200000000 * n ^ 7 * Z ^ 2 := by
  have hP : ∀ (c : Ctx n) W, (c.phaseC (phaseFuel n Z) W).cost ≤ 2130 * n ^ 4 :=
    fun c W => c.cost_phaseC_le hn Z W
  have hS := cost_stepPhC_le (phaseFuel n Z) hP
  have hD := cost_descendPhC_le (phaseFuel n Z) hS U h₀ (outerFuel n Z)
  refine hD.trans ?_
  have hT := phase_total_le (n := n) hn hZ
  have hO := outerFuel_le hn hZ
  set O := outerFuel n Z
  set Ph := (phaseFuel n Z).phases
  have h1 : n ≤ n ^ 2 := by nlinarith
  have h2 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h3 : 1 ≤ n ^ 3 := by nlinarith
  have hZ2 : 1 ≤ Z ^ 2 := by nlinarith
  have hZZ : Z ≤ Z ^ 2 := by nlinarith
  have hn7 : n ^ 3 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have hn57 : n ^ 5 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have hX : n ^ 7 ≤ n ^ 7 * Z ^ 2 := Nat.le_mul_of_pos_right _ hZ2
  -- the three parts
  have p1 : n + 4 * n ^ 3 + 2 * n ^ 2 ≤ 7 * (n ^ 7 * Z ^ 2) := by nlinarith
  have p2 : O * (10 * n ^ 2 + 5 * n + 11 + 4 * n ^ 3 + 2 * n ^ 2) ≤ 1472 * (n ^ 7 * Z ^ 2) := by
    have hq : 10 * n ^ 2 + 5 * n + 11 + 4 * n ^ 3 + 2 * n ^ 2 ≤ 32 * n ^ 3 := by nlinarith
    have h5 : n ^ 5 * Z ≤ n ^ 7 * Z ^ 2 := Nat.mul_le_mul hn57 hZZ
    calc O * (10 * n ^ 2 + 5 * n + 11 + 4 * n ^ 3 + 2 * n ^ 2) ≤ (46 * n ^ 2 * Z) * (32 * n ^ 3) :=
          Nat.mul_le_mul hO hq
      _ = 1472 * (n ^ 5 * Z) := by ring
      _ ≤ 1472 * (n ^ 7 * Z ^ 2) := Nat.mul_le_mul_left _ h5
  have p3 : O * (Ph * (2130 * n ^ 4)) ≤ 1109231580 * (n ^ 7 * Z ^ 2) := by
    calc O * (Ph * (2130 * n ^ 4)) = (O * Ph) * (2130 * n ^ 4) := by ring
      _ ≤ (520766 * n ^ 3 * Z ^ 2) * (2130 * n ^ 4) := Nat.mul_le_mul_right _ hT
      _ = 1109231580 * (n ^ 7 * Z ^ 2) := by ring
  have e : O * (10 * n ^ 2 + 5 * n + 11 + Ph * (2130 * n ^ 4) + 4 * n ^ 3 + 2 * n ^ 2) =
      O * (10 * n ^ 2 + 5 * n + 11 + 4 * n ^ 3 + 2 * n ^ 2) + O * (Ph * (2130 * n ^ 4)) := by ring
  have e2 : 1200000000 * n ^ 7 * Z ^ 2 = 1200000000 * (n ^ 7 * Z ^ 2) := by ring
  rw [e, e2]
  omega

end QuiverMutation.SimpleDesc.Phase
