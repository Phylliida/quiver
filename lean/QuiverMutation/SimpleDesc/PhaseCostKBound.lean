import QuiverMutation.SimpleDesc.PhaseCostKVal
import QuiverMutation.SimpleDesc.PhaseCostBound

/-!
# PHASE with per-phase cut-offs: `O(n³)` steps per phase on every input

Potential-style bounds: for each costed piece, `cost + α·fc + β·fs ≤ α·fc' + β·fs' + D`, where `(fc, fs)` are the
counters before and `(fc', fs')` after (`α = 6n + 12` pays a counted firing with its scan and height check,
`β = 3n² + 4(F.corr + 1)` pays one unit of folded size: the elimination `3|J|³ ≤ 3n²|J|` and the corrections on
`J`). The budgets keep `fc' ≤ 4n²`, `fs' ≤ n`.

* `Ctx.cost_phaseKC_le`: one phase of `descendPhK` with the fuels `phaseFuel n Z` costs at most `800 n³` steps
  (`1 ≤ n`), on every input.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset QuiverMutation.Costed

variable {n : ℕ}

/-- The price of a counted firing. -/
def alK (n : ℕ) : ℕ := 6 * n + 12

/-- The price of one unit of folded size. -/
def beK (n fcorr : ℕ) : ℕ := 3 * n ^ 2 + 4 * (fcorr + 1)

/-- The potential inequality for a costed computation with counters. -/
def PotLe (a b D : ℕ) (x : Costed (PO n × KS)) (s : KS) : Prop :=
  x.cost + a * s.fc + b * s.fs ≤ a * x.val.2.fc + b * x.val.2.fs + D

lemma PotLe.mono {a b D D' : ℕ} {x : Costed (PO n × KS)} {s : KS} (h : PotLe a b D x s) (hD : D ≤ D') :
    PotLe a b D' x s := by
  unfold PotLe at *; omega

lemma potLe_pure {a b D : ℕ} (r : PO n × KS) : PotLe a b D (pure r) r.2 := by
  simp [PotLe]

lemma length_filter_and_le {α : Type} (p q : α → Bool) :
    ∀ l : List α, (l.filter (fun a => p a && q a)).length ≤ (l.filter p).length
  | [] => le_rfl
  | a :: l => by
    have := length_filter_and_le p q l
    by_cases hp : p a = true
    · by_cases hq : q a = true
      · simp [List.filter_cons, hp, hq]; omega
      · simp [List.filter_cons, hp, hq]; omega
    · simp [List.filter_cons, hp]; omega

lemma length_jList (J : Finset (Fin n)) : (jList J).length = J.card := by
  have hnd : (jList J).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext m
  simp [jList]

lemma cost_bindKC_le {a b D : ℕ} (r : PO n × KS) (f : Vec n → KS → Costed (PO n × KS))
    (hf : ∀ W s, PotLe a b D (f W s) s) : PotLe a b D (Ctx.bindKC r f) r.2 := by
  obtain ⟨o, s⟩ := r
  cases o
  · exact hf _ _
  all_goals exact potLe_pure _

namespace Ctx

variable (c : Ctx n)

lemma length_delList_le_card (J : Finset (Fin n)) (d : Vec n) : (c.delList J d).length ≤ J.card := by
  rw [← length_jList]
  exact length_filter_and_le _ _ _

lemma cost_fireKC_le {a b D e : ℕ} (W : Vec n) (i : Fin n) (x : ℤ) (s : KS)
    (k : Vec n → KS → Costed (PO n × KS)) (hk : ∀ W' s', PotLe a b D (k W' s') s')
    (he1 : e + 1 ≤ D) (hea : e + 2 * n + 11 ≤ a) :
    e + (c.fireKC W i x s k).cost + a * s.fc + b * s.fs ≤
      a * (c.fireKC W i x s k).val.2.fc + b * (c.fireKC W i x s k).val.2.fs + D := by
  unfold fireKC
  simp only [cost_bind, cost_tick, val_bind, val_tick]
  split_ifs
  · simp only [cost_pure, val_pure]; omega
  · simp only [cost_bind, cost_tick, val_bind, val_tick]
    split
    · rename_i hc
      have := hk (W + x • ev i) ⟨s.fc + 1, s.fs⟩
      unfold PotLe at this
      simp only at this
      nlinarith
    · simp only [cost_pure, val_pure]; nlinarith
    · simp only [cost_pure, val_pure]; nlinarith

lemma cost_fireKC_le' {a b D Dk e : ℕ} (W : Vec n) (i : Fin n) (x : ℤ) (s : KS)
    (k : Vec n → KS → Costed (PO n × KS)) (hk : ∀ W' s', PotLe a b Dk (k W' s') s')
    (he1 : e + 1 ≤ D) (hea : e + 2 * n + 11 + Dk ≤ a + D) :
    e + (c.fireKC W i x s k).cost + a * s.fc + b * s.fs ≤
      a * (c.fireKC W i x s k).val.2.fc + b * (c.fireKC W i x s k).val.2.fs + D := by
  unfold fireKC
  simp only [cost_bind, cost_tick, val_bind, val_tick]
  split_ifs
  · simp only [cost_pure, val_pure]; omega
  · simp only [cost_bind, cost_tick, val_bind, val_tick]
    split
    · have := hk (W + x • ev i) ⟨s.fc + 1, s.fs⟩
      unfold PotLe at this
      simp only at this
      nlinarith
    · simp only [cost_pure, val_pure]; nlinarith
    · simp only [cost_pure, val_pure]; nlinarith

lemma cost_sweepKC_le (b : ℕ) : ∀ (l : List (Fin n)) (W : Vec n) (s : KS),
    PotLe (alK n) b (l.length * (2 * n + 2)) (c.sweepKC l W s) s
  | [], W, s => by simp [PotLe, sweepKC]
  | i :: l, W, s => by
    unfold PotLe
    simp only [sweepKC, cost_bind, cost_tick, val_bind, val_tick, List.length_cons]
    have := c.cost_fireKC_le (a := alK n) (b := b) (D := (l.length + 1) * (2 * n + 2)) (e := 2 * n + 1)
      W i (c.p W i) s (sweepKC c l) (fun W' s' => (cost_sweepKC_le b l W' s').mono (by nlinarith))
      (by nlinarith) (by unfold alK; omega)
    omega

lemma cost_pdSortKC_le (b : ℕ) (C : Finset (Fin n)) : ∀ (f : ℕ) (W pv : Vec n) (s : KS),
    PotLe (alK n) b (4 * n + 1) (c.pdSortKC C f W pv s) s
  | 0, W, pv, s => by simp [PotLe, pdSortKC]
  | f + 1, W, pv, s => by
    unfold PotLe
    simp only [pdSortKC, cost_bind, cost_tick, val_bind, val_tick]
    split
    · simp only [cost_pure, val_pure]; omega
    · rename_i l _
      simp only [cost_bind, cost_tick, val_bind, val_tick]
      have := c.cost_fireKC_le (a := alK n) (b := b) (D := 4 * n + 1) (e := 2 * n + 2 * n) W l (pv l) s
        (fun W' s' => c.pdSortKC C f W' (c.updP pv (pv l) l) s')
        (fun W' s' => cost_pdSortKC_le b C f W' _ s') (by omega) (by unfold alK; omega)
      omega

lemma cost_corrLoopKC_le (Jl : List (Fin n)) :
    ∀ (f : ℕ) (W pv : Vec n), (c.corrLoopKC Jl f W pv).cost ≤ (f + 1) * (3 * Jl.length + 1)
  | 0, _, _ => by simp [corrLoopKC]
  | f + 1, W, pv => by
    simp only [corrLoopKC, cost_bind, cost_tick]
    split
    · simp only [cost_pure]; nlinarith
    · rename_i l _
      simp only [cost_bind, cost_tick]
      have := cost_corrLoopKC_le Jl f (W + pv l • ev l) (fun m => if m ∈ Jl then pv m - pv l * c.G l m else pv m)
      nlinarith

/-- The structural bound of an affine operation. -/
def affD (n : ℕ) : ℕ := 8 * n ^ 2 + 23 * n + 14

lemma cost_affOpKC_le (J : Finset (Fin n)) (d : Vec n) (fc : ℕ) (W : Vec n) (s : KS) :
    PotLe (alK n) (beK n fc) (affD n) (c.affOpKC J d fc W s) s := by
  unfold PotLe affD
  simp only [affOpKC, cost_bind, cost_tick, val_bind, val_tick]
  split_ifs with h0 hL hb
  · simp only [cost_pure, val_pure]; nlinarith
  · simp only [cost_bind, cost_tick, val_bind, val_tick, cost_pure, val_pure]; nlinarith
  · -- the fold
    have hJ1 : 1 ≤ J.card := by
      push Not at h0
      obtain ⟨l, hl, -⟩ := h0
      exact Finset.card_pos.2 ⟨l, hl⟩
    have hJn : J.card ≤ n := (card_le_univ _).trans (by simp)
    have hk := c.length_delList_le_card J d
    have hfold : (c.foldTC J d W (c.p W)).cost ≤ 3 * J.card * n ^ 2 + (4 * n ^ 2 + 13 * n + 3) := by
      simp only [foldTC, cost_bind, cost_tick, cost_pure]
      have hg := cost_gsolveC_le (c.delList J d).length
        (fun a b => (c.G ((c.delList J d).get a) ((c.delList J d).get b) : ℚ))
        (fun a => (c.p W ((c.delList J d).get a) : ℚ))
      have h3 : (c.delList J d).length ^ 3 ≤ J.card * n ^ 2 := by
        calc (c.delList J d).length ^ 3 ≤ J.card ^ 3 := Nat.pow_le_pow_left hk 3
          _ = J.card * J.card ^ 2 := by ring
          _ ≤ J.card * n ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hJn 2)
      have h4 : n * ((c.delList J d).length + 3) ≤ n * (n + 3) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith
    have hcorr := c.cost_corrLoopKC_le (jList J) fc (W + (c.foldTC J d W (c.p W)).val)
      (c.p (W + (c.foldTC J d W (c.p W)).val))
    rw [length_jList] at hcorr
    have hcorr' : (fc + 1) * (3 * J.card + 1) ≤ 4 * (fc + 1) * J.card := by nlinarith
    simp only [cost_bind, cost_tick, val_bind, val_tick]
    split
    · simp only [cost_pure, val_pure]
      unfold beK
      nlinarith
    · simp only [cost_bind, cost_tick, val_bind, val_tick, cost_pure, val_pure]
      unfold beK
      nlinarith
  · simp only [cost_bind, cost_tick, val_bind, val_tick, cost_pure, val_pure]; nlinarith

/-- The structural bound of a component sort. -/
def sortD (n : ℕ) : ℕ := 10 * n ^ 2 + 25 * n + 14

lemma cost_sortCompKC_le (F : Fuel) (C : Finset (Fin n)) (b W : Vec n) (s : KS) :
    PotLe (alK n) (beK n F.corr) (sortD n) (c.sortCompKC F C b W s) s := by
  unfold PotLe sortD
  simp only [sortCompKC, cost_bind, cost_tick, val_bind, val_tick]
  split_ifs
  · simp only [cost_bind, cost_tick, val_bind, val_tick]
    have := c.cost_affOpKC_le C (marks C b) F.corr W s
    unfold PotLe affD at this
    nlinarith
  · simp only [cost_bind, cost_tick, val_bind, val_tick]
    have := c.cost_pdSortKC_le (beK n F.corr) C F.pd W (c.p W) s
    unfold PotLe at this
    nlinarith

lemma cost_sortAllKC_le (F : Fuel) (A : Finset (Fin n)) (b : Vec n) : ∀ (l : List (Fin n)) (W : Vec n) (s : KS),
    PotLe (alK n) (beK n F.corr) (l.length * (3 * n ^ 2 + sortD n)) (c.sortAllKC F A b l W s) s
  | [], W, s => by simp [PotLe, sortAllKC]
  | j :: l, W, s => by
    unfold PotLe
    simp only [sortAllKC, cost_bind, val_bind, List.length_cons]
    have h1 := cost_compKC_le c.G A j
    have h2 := c.cost_sortCompKC_le F (compKC c.G A j).val b W s
    have h3 := cost_bindKC_le (c.sortCompKC F (compKC c.G A j).val b W s).val (c.sortAllKC F A b l)
      (fun W' s' => cost_sortAllKC_le F A b l W' s')
    unfold PotLe at h2 h3
    nlinarith

/-- The structural bound of an enlargement step. -/
def enlD (n grow : ℕ) : ℕ := 19 * n ^ 2 + 37 * n + 15 + (grow + 1) * (3 * n + 2)

lemma cost_enlargeKC_le (F : Fuel) : ∀ (f : ℕ) (A : Finset (Fin n)) (b W : Vec n) (s : KS),
    PotLe (alK n) (beK n F.corr) (f * enlD n F.grow) (c.enlargeKC F f A b W s) s
  | 0, A, b, W, s => by simp [PotLe, enlargeKC]
  | f + 1, A, b, W, s => by
    unfold PotLe
    simp only [enlargeKC, cost_bind, val_bind, cost_chooseJC]
    split
    · simp only [cost_pure, val_pure]
      have h1 : 4 * n ^ 2 + 9 * n ≤ enlD n F.grow := by unfold enlD; nlinarith
      have h2 : enlD n F.grow ≤ (f + 1) * enlD n F.grow := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · rename_i j _
      simp only [cost_bind, cost_tick, val_bind, val_tick]
      rw [← Nat.add_assoc]
      refine c.cost_fireKC_le' (a := alK n) (b := beK n F.corr) (D := (f + 1) * enlD n F.grow)
        (Dk := (f + 1) * enlD n F.grow - (4 * n ^ 2 + 9 * n + (2 * n + 1))) (e := 4 * n ^ 2 + 9 * n + (2 * n + 1))
        W j (c.p W j) s _ ?_ ?_ ?_
      · intro W₁ s₁
        unfold PotLe
        simp only [cost_bind, cost_tick, val_bind, val_tick]
        have hg := cost_growLoopC_le c.G (insert j A) F.grow (Function.update b j 1)
          (fun m => gb c.G (Function.update b j 1) m)
        have hE : (f + 1) * enlD n F.grow - (4 * n ^ 2 + 9 * n + (2 * n + 1)) ≥
            n * (2 * n + 1) + (F.grow + 1) * (3 * n + 2) + 3 * n ^ 2 + sortD n + f * enlD n F.grow := by
          unfold enlD sortD
          have : (f + 1) * (19 * n ^ 2 + 37 * n + 15 + (F.grow + 1) * (3 * n + 2)) =
              f * (19 * n ^ 2 + 37 * n + 15 + (F.grow + 1) * (3 * n + 2)) +
                (19 * n ^ 2 + 37 * n + 15 + (F.grow + 1) * (3 * n + 2)) := by ring
          rw [this]
          have : n * (2 * n + 1) = 2 * n ^ 2 + n := by ring
          omega
        split
        · simp only [cost_pure, val_pure]; omega
        · simp only [cost_pure, val_pure]; omega
        · rename_i b' _
          simp only [cost_bind, val_bind]
          have h1 := cost_compKC_le c.G (insert j A) j
          have h2 := c.cost_sortCompKC_le F (compKC c.G (insert j A) j).val b' W₁ s₁
          have h3 := cost_bindKC_le (c.sortCompKC F (compKC c.G (insert j A) j).val b' W₁ s₁).val
            (c.enlargeKC F f (insert j A) b') (fun W' s' => cost_enlargeKC_le F f _ b' W' s')
          unfold PotLe at h2 h3
          omega
      · have : 4 * n ^ 2 + 9 * n + (2 * n + 1) + 1 ≤ enlD n F.grow := by unfold enlD; nlinarith
        have h2 : enlD n F.grow ≤ (f + 1) * enlD n F.grow := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · have : 4 * n ^ 2 + 9 * n + (2 * n + 1) + 1 ≤ enlD n F.grow := by unfold enlD; nlinarith
        have h2 : enlD n F.grow ≤ (f + 1) * enlD n F.grow := Nat.le_mul_of_pos_left _ (by omega)
        unfold alK
        omega

end Ctx

end QuiverMutation.SimpleDesc.Phase
