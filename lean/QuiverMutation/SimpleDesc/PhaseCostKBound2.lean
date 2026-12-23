import QuiverMutation.SimpleDesc.PhaseCostKBound

/-!
# PHASE with per-phase cut-offs: the cost of a phase and of the run (every input)

* `Ctx.cost_phaseKC_le`: a phase of `descendPhK` with the fuels `phaseFuel n Z` costs `≤ 800 n³` (`1 ≤ n`).
* `descendPhKC_cost_le`: `(descendPhKC (phaseFuel n Z) U h₀ (outerFuel n Z)).cost ≤ 420000000 · n⁶ · Z²`.
* `descendPhKLC_cost_le`: with the global phase budget `N = 2^25 n³ Z` of `descendPhL`,
  `(descendPhKLC (phaseFuel n Z) U h₀ (outerFuel n Z) N).cost ≤ 27000000000 · n⁶ · Z`.
All on every input (`1 ≤ n`, `1 ≤ Z`).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset QuiverMutation.Costed

variable {n : ℕ}

/-- The counters are within the budgets. -/
def Bud (n : ℕ) (s : KS) : Prop := s.fc ≤ fireBud n ∧ s.fs ≤ n

namespace Ctx

variable (c : Ctx n)

lemma bud_bindK {r : PO n × KS} {f : Vec n → KS → PO n × KS} (hr : Bud n r.2)
    (hf : ∀ W s, Bud n s → Bud n (f W s).2) : Bud n (bindK r f).2 := by
  obtain ⟨o, s⟩ := r
  cases o
  · exact hf _ _ hr
  all_goals exact hr

lemma bud_fireK_bind {W : Vec n} {i : Fin n} {s : KS} {f : Vec n → KS → PO n × KS} (hs : Bud n s)
    (hf : ∀ W s, Bud n s → Bud n (f W s).2) : Bud n (bindK (c.fireK W i s) f).2 := by
  refine bud_bindK ?_ hf
  unfold fireK
  split_ifs with h
  · exact hs
  · exact ⟨by simp only; omega, hs.2⟩

lemma bud_sweepK : ∀ (l : List (Fin n)) (W : Vec n) (s : KS), Bud n s → Bud n (c.sweepK l W s).2
  | [], _, _, hs => hs
  | i :: l, W, s, hs => c.bud_fireK_bind hs fun W' s' hs' => bud_sweepK l W' s' hs'

lemma bud_pdSortK (C : Finset (Fin n)) : ∀ (f : ℕ) (W : Vec n) (s : KS), Bud n s → Bud n (c.pdSortK C f W s).2
  | 0, _, _, hs => hs
  | f + 1, W, s, hs => by
    unfold pdSortK
    split
    · exact hs
    · exact c.bud_fireK_bind hs fun W' s' hs' => bud_pdSortK C f W' s' hs'

lemma bud_affOpK (J : Finset (Fin n)) (d : Vec n) (fc : ℕ) (W : Vec n) (s : KS) (hs : Bud n s) :
    Bud n (c.affOpK J d fc W s).2 := by
  unfold affOpK
  split_ifs with h1 h2 h3
  · exact hs
  · exact hs
  · exact ⟨hs.1, by simp only; omega⟩
  · exact hs

lemma bud_sortCompK (F : Fuel) (C : Finset (Fin n)) (b W : Vec n) (s : KS) (hs : Bud n s) :
    Bud n (c.sortCompK F C b W s).2 := by
  unfold sortCompK
  split_ifs
  · exact c.bud_affOpK _ _ _ _ _ hs
  · exact c.bud_pdSortK _ _ _ _ hs

lemma bud_sortAllK (F : Fuel) (A : Finset (Fin n)) (b : Vec n) :
    ∀ (l : List (Fin n)) (W : Vec n) (s : KS), Bud n s → Bud n (c.sortAllK F A b l W s).2
  | [], _, _, hs => hs
  | j :: l, W, s, hs => bud_bindK (c.bud_sortCompK F _ b W s hs) fun W' s' hs' => bud_sortAllK F A b l W' s' hs'

lemma bud_enlargeK (F : Fuel) : ∀ (f : ℕ) (A : Finset (Fin n)) (b W : Vec n) (s : KS), Bud n s →
    Bud n (c.enlargeK F f A b W s).2
  | 0, _, _, _, _, hs => hs
  | f + 1, A, b, W, s, hs => by
    unfold enlargeK
    split
    · exact hs
    · refine c.bud_fireK_bind hs fun W₁ s₁ hs₁ => ?_
      split
      · exact hs₁
      · exact hs₁
      · exact bud_bindK (c.bud_sortCompK F _ _ W₁ s₁ hs₁) fun W' s' hs' => bud_enlargeK F f _ _ W' s' hs'

/-- The inner pair of `phaseK`. -/
def phaseKS (F : Fuel) (W : Vec n) : PO n × KS :=
  if c.posList W = [] then (.stop W 1, ⟨0, 0⟩)
  else bindK (c.sweepK (c.posList W) W ⟨0, 0⟩) fun W₁ k₁ =>
    match c.insertAll F (c.posList W) ∅ 0 with
    | .oof => (.oof, k₁)
    | .indef => (.reset W₁ (c.posList W).toFinset, k₁)
    | .ok b => bindK (c.sortAllK F (c.posList W).toFinset b (c.posList W) W₁ k₁)
        (c.enlargeK F F.enl (c.posList W).toFinset b)

lemma val_phaseKSC (F : Fuel) (W : Vec n) : (c.phaseKSC F W).val = c.phaseKS F W := by
  unfold phaseKSC phaseKS
  simp only [val_bind, val_tick]
  split_ifs
  · rfl
  · simp only [val_bind, val_bindKC, val_sweepKC]
    congr 1
    funext W₁ s₁
    simp only [val_bind, val_tick, val_insertAllC]
    rcases c.insertAll F (c.posList W) ∅ 0 with b | _ | _
    · simp only [val_bind, val_bindKC, val_sortAllKC]
      congr 1
      funext W₂ s₂
      exact c.val_enlargeKC F _ _ _ _ _
    · rfl
    · rfl

lemma bud_phaseKS (F : Fuel) (W : Vec n) : Bud n (c.phaseKS F W).2 := by
  have h0 : Bud n ⟨0, 0⟩ := ⟨Nat.zero_le _, Nat.zero_le _⟩
  unfold phaseKS
  split_ifs
  · exact h0
  · refine bud_bindK (c.bud_sweepK _ W _ h0) fun W₁ s₁ hs₁ => ?_
    split
    · exact hs₁
    · exact hs₁
    · exact bud_bindK (c.bud_sortAllK F _ _ _ W₁ s₁ hs₁) fun W' s' hs' => c.bud_enlargeK F _ _ _ W' s' hs'

/-- The structural bound of a phase. -/
def phD (n grow enl : ℕ) : ℕ :=
  n * (2 * n + 1) + 3 * n + n * (2 * n + 2) +
    (n + n * (2 * n ^ 2 + n + (grow + 1) * (3 * n + 2)) + n * (3 * n ^ 2 + sortD n) + enl * enlD n grow)

lemma potLe_tick {a b D : ℕ} (k : ℕ) {x : Costed (PO n × KS)} {s : KS} (h : PotLe a b D x s) :
    PotLe a b (k + D) (tick k >>= fun _ => x) s := by
  unfold PotLe at *
  simp only [cost_bind, cost_tick, val_bind, val_tick]
  omega

lemma potLe_seq {a b D D' : ℕ} {x : Costed (PO n × KS)} {s : KS} (f : Vec n → KS → Costed (PO n × KS))
    (hx : PotLe a b D x s) (hf : ∀ W s', PotLe a b D' (f W s') s') :
    PotLe a b (D + D') (x >>= fun r => bindKC r f) s := by
  have h2 := cost_bindKC_le x.val f hf
  unfold PotLe at *
  simp only [cost_bind, val_bind]
  omega

lemma cost_phaseKSC_le (F : Fuel) (W : Vec n) :
    PotLe (alK n) (beK n F.corr) (phD n F.grow F.enl) (c.phaseKSC F W) ⟨0, 0⟩ := by
  have hl := c.length_posList_le W
  unfold phaseKSC
  refine (potLe_tick (n * (2 * n + 1) + 3 * n) (D := n * (2 * n + 2) +
    (n + n * (2 * n ^ 2 + n + (F.grow + 1) * (3 * n + 2)) + n * (3 * n ^ 2 + sortD n) +
      F.enl * enlD n F.grow)) ?_).mono (by unfold phD; omega)
  split_ifs
  · exact (potLe_pure _).mono (Nat.zero_le _)
  · refine potLe_seq _ ((c.cost_sweepKC_le (beK n F.corr) (c.posList W) W ⟨0, 0⟩).mono
      (Nat.mul_le_mul_right _ hl)) ?_
    intro W₁ s₁
    unfold PotLe
    simp only [cost_bind, cost_tick, val_bind, val_tick]
    have hi := c.cost_insertAllC_le F (c.posList W) ∅ 0
    have hi' : (c.posList W).length * (2 * n ^ 2 + n + (F.grow + 1) * (3 * n + 2)) ≤
        n * (2 * n ^ 2 + n + (F.grow + 1) * (3 * n + 2)) := Nat.mul_le_mul_right _ hl
    split
    · simp only [cost_pure, val_pure]; nlinarith
    · simp only [cost_pure, val_pure]; nlinarith
    · rename_i b _
      simp only [cost_bind, val_bind]
      have h5 := c.cost_sortAllKC_le F (c.posList W).toFinset b (c.posList W) W₁ s₁
      have h5' : (c.posList W).length * (3 * n ^ 2 + sortD n) ≤ n * (3 * n ^ 2 + sortD n) :=
        Nat.mul_le_mul_right _ hl
      have h6 := cost_bindKC_le (c.sortAllKC F (c.posList W).toFinset b (c.posList W) W₁ s₁).val
        (c.enlargeKC F F.enl (c.posList W).toFinset b)
        (fun W' s' => c.cost_enlargeKC_le F F.enl _ b W' s')
      unfold PotLe at h5 h6
      nlinarith

/-- **One phase of `descendPhK` costs `O(n³)` on every input**: at most `800 n³` steps with the fuels
`phaseFuel n Z` (`1 ≤ n`). -/
theorem cost_phaseKC_le (hn : 1 ≤ n) (Z : ℕ) (W : Vec n) : (c.phaseKC (phaseFuel n Z) W).cost ≤ 800 * n ^ 3 := by
  have h := c.cost_phaseKSC_le (phaseFuel n Z) W
  have hb := c.bud_phaseKS (phaseFuel n Z) W
  rw [← c.val_phaseKSC] at hb
  unfold PotLe at h
  simp only [phaseKC, cost_bind, cost_pure]
  obtain ⟨h1, h2⟩ := hb
  set s := (c.phaseKSC (phaseFuel n Z) W).val.2
  have e1 : alK n * s.fc ≤ alK n * fireBud n := Nat.mul_le_mul_left _ h1
  have e2 : beK n (phaseFuel n Z).corr * s.fs ≤ beK n (phaseFuel n Z).corr * n := Nat.mul_le_mul_left _ h2
  simp only [mul_zero, add_zero] at h
  have key : alK n * fireBud n + beK n (phaseFuel n Z).corr * n +
      phD n (phaseFuel n Z).grow (phaseFuel n Z).enl ≤ 800 * n ^ 3 := by
    simp only [alK, beK, fireBud, phD, enlD, sortD, phaseFuel]
    have a1 : n ≤ n ^ 2 := by nlinarith
    have a2 : n ^ 2 ≤ n ^ 3 := by nlinarith
    have a3 : 1 ≤ n ^ 3 := by nlinarith
    nlinarith
  omega

end Ctx

/-! ### The outer machinery -/

section GenericCost

variable {phC : Ctx n → Vec n → Costed (PO n)} {P : ℕ} (hP : ∀ c W, (phC c W).cost ≤ P)
include hP

lemma cost_callLoopGC_le (c : Ctx n) : ∀ (k : ℕ) (W : Vec n), (callLoopGC phC c k W).cost ≤ k * P
  | 0, _ => by simp [callLoopGC]
  | k + 1, W => by
    simp only [callLoopGC, cost_bind]
    have h1 := hP c W
    have e : (k + 1) * P = P + k * P := by ring
    rw [e]
    split
    · simp only [cost_pure]; omega
    · simp only [cost_pure]; omega
    · rename_i W' _ _
      have := cost_callLoopGC_le c k W'
      omega
    · simp only [cost_pure]; omega
    · simp only [cost_pure]; omega

lemma cost_stepPhGC_le (F : Fuel) (E : Mat n) (h : Vec n) :
    (stepPhGC phC F E h).cost ≤ 10 * n ^ 2 + 5 * n + 11 + F.phases * P := by
  simp only [stepPhGC, cost_bind, cost_tick]
  split
  · simp only [cost_pure]; nlinarith
  · rename_i x y _
    split_ifs
    all_goals try (simp only [cost_bind, cost_tick, cost_pure]; nlinarith)
    simp only [cost_bind, cost_tick]
    have h1 := cost_callLoopGC_le hP ⟨E, h, y⟩ F.phases 0
    split
    · simp only [cost_bind, cost_tick, cost_pure]; nlinarith
    · simp only [cost_pure]; nlinarith
    · simp only [cost_pure]; nlinarith

lemma cost_loopPhGC_le (F : Fuel) : ∀ (f : ℕ) (E : Mat n) (h : Vec n),
    (loopPhGC phC F f E h).cost ≤ f * (10 * n ^ 2 + 5 * n + 11 + F.phases * P + 4 * n ^ 3 + 2 * n ^ 2)
  | 0, _, _ => by simp [loopPhGC]
  | f + 1, E, h => by
    simp only [loopPhGC, cost_bind]
    have h1 := cost_stepPhGC_le hP F E h
    have e : (f + 1) * (10 * n ^ 2 + 5 * n + 11 + F.phases * P + 4 * n ^ 3 + 2 * n ^ 2) =
        (10 * n ^ 2 + 5 * n + 11 + F.phases * P + 4 * n ^ 3 + 2 * n ^ 2) +
          f * (10 * n ^ 2 + 5 * n + 11 + F.phases * P + 4 * n ^ 3 + 2 * n ^ 2) := by ring
    rw [e]
    split
    · simp only [cost_pure]; omega
    · simp only [cost_pure]; omega
    · rename_i M _
      simp only [cost_bind, cost_tick]
      have := cost_loopPhGC_le F f (Mᵀ * E * M) (h ᵥ* M)
      omega
    · simp only [cost_pure]; omega

lemma cost_descendPhGC_le (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) :
    (descendPhGC phC F U h₀ fuel).cost ≤
      n + 4 * n ^ 3 + 2 * n ^ 2 + fuel * (10 * n ^ 2 + 5 * n + 11 + F.phases * P + 4 * n ^ 3 + 2 * n ^ 2) := by
  simp only [descendPhGC, cost_bind, cost_tick]
  split_ifs
  · simp
  · have := cost_loopPhGC_le hP F fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀)
    omega

lemma callLoopLGC_cnt_le (c : Ctx n) : ∀ (k N : ℕ) (W : Vec n), (callLoopLGC phC c k N W).val.2 ≤ N
  | 0, _, _ => by simp [callLoopLGC]
  | _ + 1, 0, _ => by simp [callLoopLGC]
  | k + 1, N + 1, W => by
    simp only [callLoopLGC, val_bind, val_tick]
    split
    · simp
    · simp
    · rename_i W' _ _
      simp only [val_bind, val_pure]
      have := callLoopLGC_cnt_le c k N W'
      omega
    · simp
    · simp

lemma cost_callLoopLGC_le (c : Ctx n) : ∀ (k N : ℕ) (W : Vec n),
    (callLoopLGC phC c k N W).cost ≤ (callLoopLGC phC c k N W).val.2 * (P + 1) + 1
  | 0, _, _ => by simp [callLoopLGC]
  | _ + 1, 0, _ => by simp [callLoopLGC]
  | k + 1, N + 1, W => by
    simp only [callLoopLGC, cost_bind, cost_tick, val_bind, val_tick]
    have h1 := hP c W
    split
    · simp only [cost_pure, val_pure]; nlinarith
    · simp only [cost_pure, val_pure]; nlinarith
    · rename_i W' _ _
      simp only [cost_bind, cost_pure, val_bind, val_pure]
      have := cost_callLoopLGC_le c k N W'
      nlinarith
    · simp only [cost_pure, val_pure]; nlinarith
    · simp only [cost_pure, val_pure]; nlinarith

lemma stepPhLGC_le (F : Fuel) (E : Mat n) (h : Vec n) (N : ℕ) :
    (stepPhLGC phC F E h N).val.2 ≤ N ∧
      (stepPhLGC phC F E h N).cost ≤ 10 * n ^ 2 + 5 * n + 12 + (stepPhLGC phC F E h N).val.2 * (P + 1) := by
  simp only [stepPhLGC, cost_bind, cost_tick, val_bind, val_tick]
  split
  · simp only [cost_pure, val_pure]; constructor <;> nlinarith
  · rename_i x y _
    split_ifs
    all_goals try (simp only [cost_bind, cost_tick, cost_pure, val_bind, val_tick, val_pure]; constructor <;>
      nlinarith)
    simp only [cost_bind, cost_tick, val_bind, val_tick]
    have h1 := cost_callLoopLGC_le hP ⟨E, h, y⟩ F.phases N 0
    have h2 := callLoopLGC_cnt_le hP ⟨E, h, y⟩ F.phases N 0
    split
    · rename_i W ε m hr
      rw [hr] at h1 h2
      simp only [cost_bind, cost_tick, cost_pure, val_bind, val_tick, val_pure]
      constructor <;> nlinarith
    · rename_i m hr
      rw [hr] at h1 h2
      simp only [cost_pure, val_pure]
      constructor <;> nlinarith
    · rename_i m hr
      rw [hr] at h1 h2
      simp only [cost_pure, val_pure]
      constructor <;> nlinarith

lemma cost_loopPhLGC_le (F : Fuel) : ∀ (f : ℕ) (E : Mat n) (h : Vec n) (N : ℕ),
    (loopPhLGC phC F f E h N).cost ≤ f * (10 * n ^ 2 + 5 * n + 13 + 4 * n ^ 3 + 2 * n ^ 2) + N * (P + 1)
  | 0, _, _, _ => by simp [loopPhLGC]
  | f + 1, E, h, N => by
    simp only [loopPhLGC, cost_bind]
    obtain ⟨hm, h1⟩ := stepPhLGC_le hP F E h N
    split
    · rename_i m hs
      rw [hs] at hm h1
      simp only [cost_pure] at h1 hm ⊢
      have := Nat.mul_le_mul_right (P + 1) hm
      have : 10 * n ^ 2 + 5 * n + 13 + 4 * n ^ 3 + 2 * n ^ 2 ≤
          (f + 1) * (10 * n ^ 2 + 5 * n + 13 + 4 * n ^ 3 + 2 * n ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · rename_i m hs
      rw [hs] at hm h1
      simp only [cost_pure] at h1 hm ⊢
      have := Nat.mul_le_mul_right (P + 1) hm
      have : 10 * n ^ 2 + 5 * n + 13 + 4 * n ^ 3 + 2 * n ^ 2 ≤
          (f + 1) * (10 * n ^ 2 + 5 * n + 13 + 4 * n ^ 3 + 2 * n ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · rename_i M m hs
      rw [hs] at hm h1
      simp only [cost_bind, cost_tick, cost_pure]
      have := cost_loopPhLGC_le F f (Mᵀ * E * M) (h ᵥ* M) (N - m)
      have e : N = m + (N - m) := by omega
      have e2 : N * (P + 1) = m * (P + 1) + (N - m) * (P + 1) := by
        conv_lhs => rw [e]
        ring
      nlinarith
    · rename_i m hs
      rw [hs] at hm h1
      simp only [cost_pure] at h1 hm ⊢
      have := Nat.mul_le_mul_right (P + 1) hm
      have : 10 * n ^ 2 + 5 * n + 13 + 4 * n ^ 3 + 2 * n ^ 2 ≤
          (f + 1) * (10 * n ^ 2 + 5 * n + 13 + 4 * n ^ 3 + 2 * n ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
      omega

lemma cost_descendPhLRunGC_le (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel N : ℕ) :
    (descendPhLRunGC phC F U h₀ fuel N).cost ≤
      n + 4 * n ^ 3 + 2 * n ^ 2 + (fuel * (10 * n ^ 2 + 5 * n + 13 + 4 * n ^ 3 + 2 * n ^ 2) + N * (P + 1)) := by
  simp only [descendPhLRunGC, cost_bind, cost_tick]
  split_ifs
  · simp
  · have := cost_loopPhLGC_le hP F fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀) N
    omega

end GenericCost

/-- **Every-input operation count of `descendPhK`**: with the fuels `phaseFuel n Z`, `outerFuel n Z`, at most
`420000000 · n⁶ · Z²` unit-cost steps (`1 ≤ n`, `1 ≤ Z`): `≤ 520766 n³ Z²` phases (`phase_total_le`) of
`≤ 800 n³` steps (`Ctx.cost_phaseKC_le`), plus `O(n³)` per frame write. -/
theorem descendPhKC_cost_le {Z : ℕ} (hn : 1 ≤ n) (hZ : 1 ≤ Z) (U : Mat n) (h₀ : Vec n) :
    (descendPhKC (phaseFuel n Z) U h₀ (outerFuel n Z)).cost ≤ 420000000 * n ^ 6 * Z ^ 2 := by
  have hP : ∀ (c : Ctx n) W, (c.phaseKC (phaseFuel n Z) W).cost ≤ 800 * n ^ 3 :=
    fun c W => c.cost_phaseKC_le hn Z W
  have hD := cost_descendPhGC_le hP (phaseFuel n Z) U h₀ (outerFuel n Z)
  unfold descendPhKC
  refine hD.trans ?_
  have hT := phase_total_le (n := n) hn hZ
  have hO := outerFuel_le hn hZ
  set O := outerFuel n Z
  set Ph := (phaseFuel n Z).phases
  have hZ2 : 1 ≤ Z ^ 2 := by nlinarith
  have hZZ : Z ≤ Z ^ 2 := by nlinarith
  have hn36 : n ^ 3 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have hn56 : n ^ 5 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have hX : n ^ 6 ≤ n ^ 6 * Z ^ 2 := Nat.le_mul_of_pos_right _ hZ2
  have p1 : n + 4 * n ^ 3 + 2 * n ^ 2 ≤ 7 * (n ^ 6 * Z ^ 2) := by nlinarith
  have p2 : O * (10 * n ^ 2 + 5 * n + 11 + 4 * n ^ 3 + 2 * n ^ 2) ≤ 1472 * (n ^ 6 * Z ^ 2) := by
    have hq : 10 * n ^ 2 + 5 * n + 11 + 4 * n ^ 3 + 2 * n ^ 2 ≤ 32 * n ^ 3 := by nlinarith
    have h5 : n ^ 5 * Z ≤ n ^ 6 * Z ^ 2 := Nat.mul_le_mul hn56 hZZ
    calc O * (10 * n ^ 2 + 5 * n + 11 + 4 * n ^ 3 + 2 * n ^ 2) ≤ (46 * n ^ 2 * Z) * (32 * n ^ 3) :=
          Nat.mul_le_mul hO hq
      _ = 1472 * (n ^ 5 * Z) := by ring
      _ ≤ 1472 * (n ^ 6 * Z ^ 2) := Nat.mul_le_mul_left _ h5
  have p3 : O * (Ph * (800 * n ^ 3)) ≤ 416612800 * (n ^ 6 * Z ^ 2) := by
    calc O * (Ph * (800 * n ^ 3)) = (O * Ph) * (800 * n ^ 3) := by ring
      _ ≤ (520766 * n ^ 3 * Z ^ 2) * (800 * n ^ 3) := Nat.mul_le_mul_right _ hT
      _ = 416612800 * (n ^ 6 * Z ^ 2) := by ring
  have e : O * (10 * n ^ 2 + 5 * n + 11 + Ph * (800 * n ^ 3) + 4 * n ^ 3 + 2 * n ^ 2) =
      O * (10 * n ^ 2 + 5 * n + 11 + 4 * n ^ 3 + 2 * n ^ 2) + O * (Ph * (800 * n ^ 3)) := by ring
  have e2 : 420000000 * n ^ 6 * Z ^ 2 = 420000000 * (n ^ 6 * Z ^ 2) := by ring
  rw [e, e2]
  omega

/-- **Every-input operation count of `descendPhKL`** with the global phase budget `N = 2^25 n³ Z` of
`descendPhL`: at most `27000000000 · n⁶ · Z` unit-cost steps (`1 ≤ n`, `1 ≤ Z`): `≤ N` phases of `≤ 800 n³` steps
plus `O(n³)` per outer iteration (`≤ outerFuel n Z = O(n² Z)`). -/
theorem descendPhKLC_cost_le {Z : ℕ} (hn : 1 ≤ n) (hZ : 1 ≤ Z) (U : Mat n) (h₀ : Vec n) :
    (descendPhKLC (phaseFuel n Z) U h₀ (outerFuel n Z) (2 ^ 25 * n ^ 3 * Z)).cost ≤ 27000000000 * n ^ 6 * Z := by
  have hP : ∀ (c : Ctx n) W, (c.phaseKC (phaseFuel n Z) W).cost ≤ 800 * n ^ 3 :=
    fun c W => c.cost_phaseKC_le hn Z W
  have hD := cost_descendPhLRunGC_le hP (phaseFuel n Z) U h₀ (outerFuel n Z) (2 ^ 25 * n ^ 3 * Z)
  simp only [descendPhKLC, cost_bind, cost_pure, add_zero]
  refine hD.trans ?_
  have hO := outerFuel_le hn hZ
  set O := outerFuel n Z
  have hn36 : n ^ 3 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have hn56 : n ^ 5 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have hX : n ^ 6 ≤ n ^ 6 * Z := Nat.le_mul_of_pos_right _ hZ
  have p1 : n + 4 * n ^ 3 + 2 * n ^ 2 ≤ 7 * (n ^ 6 * Z) := by nlinarith
  have p2 : O * (10 * n ^ 2 + 5 * n + 13 + 4 * n ^ 3 + 2 * n ^ 2) ≤ 1564 * (n ^ 6 * Z) := by
    have hq : 10 * n ^ 2 + 5 * n + 13 + 4 * n ^ 3 + 2 * n ^ 2 ≤ 34 * n ^ 3 := by nlinarith
    have h5 : n ^ 5 * Z ≤ n ^ 6 * Z := Nat.mul_le_mul_right _ hn56
    calc O * (10 * n ^ 2 + 5 * n + 13 + 4 * n ^ 3 + 2 * n ^ 2) ≤ (46 * n ^ 2 * Z) * (34 * n ^ 3) :=
          Nat.mul_le_mul hO hq
      _ = 1564 * (n ^ 5 * Z) := by ring
      _ ≤ 1564 * (n ^ 6 * Z) := Nat.mul_le_mul_left _ h5
  have p3 : 2 ^ 25 * n ^ 3 * Z * (800 * n ^ 3 + 1) ≤ 26877100032 * (n ^ 6 * Z) := by
    have : 800 * n ^ 3 + 1 ≤ 801 * n ^ 3 := by nlinarith
    calc 2 ^ 25 * n ^ 3 * Z * (800 * n ^ 3 + 1) ≤ 2 ^ 25 * n ^ 3 * Z * (801 * n ^ 3) :=
          Nat.mul_le_mul_left _ this
      _ = 26877100032 * (n ^ 6 * Z) := by ring
  have e2 : 27000000000 * n ^ 6 * Z = 27000000000 * (n ^ 6 * Z) := by ring
  rw [e2]
  omega

end QuiverMutation.SimpleDesc.Phase
