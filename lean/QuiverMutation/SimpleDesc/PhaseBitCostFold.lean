import QuiverMutation.SimpleDesc.PhaseBitCostBase

/-!
# PHASE with bit costs: the affine operation (solver, fold, corrections, reflection)

In a call context of a reachable state (`ReachPh`, `choosePair = some (x, y)`, unit diagonal, `|U| ≤ s`,
`|h₀| < 2^Z`) every operand bound recorded by the affine operation `affOpKB` is at most `Vb s n Z`
(`affOpKB_ok`), using PBITS (`phaseBits_state`, `phaseBits_fold`, `phaseBits_fallback`) and PBITS2
(`phaseBits_solve`). The continuing outcome is again a state `TP c W₀ A W'` (from the framework `ElemT`, `elemT_tp`).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ}

/-- The per-phase counters are within their budgets. -/
def KSok (n : ℕ) (s : KS) : Prop := s.fc ≤ fireBud n ∧ s.fs ≤ n

/-- A property of the continuing outcome. -/
def ContP (P : Vec n → KS → Prop) (r : PO n × KS) : Prop := ∀ W' s', r = (.cont W', s') → P W' s'

lemma sum_fin_le {m : ℕ} {f : Fin m → ℕ} {B : ℤ} (h : ∀ i, (f i : ℤ) ≤ B) : ((∑ i, f i : ℕ) : ℤ) ≤ m * B := by
  push_cast
  calc ∑ i, (f i : ℤ) ≤ ∑ _i : Fin m, B := sum_le_sum fun i _ => h i
    _ = m * B := by simp

lemma val_gsolveB (k : ℕ) (M : Fin k → Fin k → ℚ) (r : Fin k → ℚ) : (gsolveB k M r).val = Affine.gsolve k M r := by
  rw [← BC.toC_val, toC_gsolveB, val_gsolveC]

lemma val_corrLoopKB (c : Ctx n) (J : Finset (Fin n)) (f : ℕ) (W pv : Vec n) (hpv : ∀ m ∈ J, pv m = c.p W m) :
    (c.corrLoopKB (jList J) f W pv).val = c.corrLoop J f W := by
  rw [← BC.toC_val, Ctx.toC_corrLoopKB, Ctx.val_corrLoopKC c J f W pv hpv]

lemma val_foldTB (c : Ctx n) (J : Finset (Fin n)) (d W : Vec n) : (c.foldTB J d W (c.p W)).val = c.foldT J d W := by
  rw [← BC.toC_val, Ctx.toC_foldTB, Ctx.val_foldTC]

lemma val_affOpKB (c : Ctx n) (J : Finset (Fin n)) (d : Vec n) (fc : ℕ) (W : Vec n) (sk : KS) :
    (c.affOpKB J d fc W sk).val = c.affOpK J d fc W sk := by
  rw [← BC.toC_val, Ctx.toC_affOpKB, Ctx.val_affOpKC]

/-! ### The solver -/

lemma pivX_le {k : ℕ} {M : Fin (k + 1) → Fin (k + 1) → ℚ} {B : ℤ} (h : ∀ j, RatB (M j 0) B) :
    ((∑ j, hq (M j 0) : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * (2 * B) :=
  sum_fin_le fun j => hq_le (h j)

lemma redX_le {k : ℕ} {M : Fin (k + 1) → Fin (k + 1) → ℚ} {r : Fin (k + 1) → ℚ} {i : Fin (k + 1)} {B : ℤ}
    (hB : 0 ≤ B) (hS : StepB M r i B) :
    (redX M r i : ℤ) ≤ 14 * (((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) * B)) := by
  obtain ⟨S1, S2, S3, -, -, -, -⟩ := hS
  have t1 : ((∑ j, ∑ l, hq (M j l) : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) * (2 * B)) :=
    sum_fin_le fun j => sum_fin_le fun l => hq_le (S1 j l)
  have t2 : ((∑ j, hq (r j) : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * (2 * B) := sum_fin_le fun j => hq_le (S2 j)
  have t3 : ((∑ j : Fin k, (hq (M (i.succAbove j) 0 / M i 0) + hq (M (i.succAbove j) 0 / M i 0 * r i) +
      hq (r (i.succAbove j) - M (i.succAbove j) 0 / M i 0 * r i) +
      ∑ l : Fin k, (hq (M (i.succAbove j) 0 / M i 0 * M i l.succ) +
        hq (M (i.succAbove j) l.succ - M (i.succAbove j) 0 / M i 0 * M i l.succ))) : ℕ) : ℤ) ≤
      (k : ℤ) * (6 * B + (k : ℤ) * (4 * B)) := by
    refine sum_fin_le fun j => ?_
    obtain ⟨a1, a2, a3, a4⟩ := S3 j
    have t4 : ((∑ l : Fin k, (hq (M (i.succAbove j) 0 / M i 0 * M i l.succ) +
        hq (M (i.succAbove j) l.succ - M (i.succAbove j) 0 / M i 0 * M i l.succ)) : ℕ) : ℤ) ≤ (k : ℤ) * (4 * B) :=
      sum_fin_le fun l => by
        have b2 : (hq (M (i.succAbove j) l.succ - M (i.succAbove j) 0 / M i 0 * M i l.succ) : ℤ) ≤ 2 * B :=
          hq_le (a4 l).2
        simp only [Nat.cast_add]; linarith [hq_le (a4 l).1]
    have b3 : (hq (r (i.succAbove j) - M (i.succAbove j) 0 / M i 0 * r i) : ℤ) ≤ 2 * B := hq_le a3
    simp only [Nat.cast_add]
    linarith [hq_le a1, hq_le a2]
  have e : (redX M r i : ℤ) = ((∑ j, ∑ l, hq (M j l) : ℕ) : ℤ) + ((∑ j, hq (r j) : ℕ) : ℤ) +
      ((∑ j : Fin k, (hq (M (i.succAbove j) 0 / M i 0) + hq (M (i.succAbove j) 0 / M i 0 * r i) +
      hq (r (i.succAbove j) - M (i.succAbove j) 0 / M i 0 * r i) +
      ∑ l : Fin k, (hq (M (i.succAbove j) 0 / M i 0 * M i l.succ) +
        hq (M (i.succAbove j) l.succ - M (i.succAbove j) 0 / M i 0 * M i l.succ))) : ℕ) : ℤ) := by
    simp only [redX, Nat.cast_add]
  have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
  rw [e]
  rw [hk1] at t1 t2 ⊢
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hKB : (0 : ℤ) ≤ ((k : ℤ) + 1) * B := by positivity
  nlinarith

lemma backX_le {k : ℕ} {M : Fin (k + 1) → Fin (k + 1) → ℚ} {r : Fin (k + 1) → ℚ} {i : Fin (k + 1)} {B : ℤ}
    (hB : 0 ≤ B) (hS : StepB M r i B) :
    (backX M r i (Affine.gsolve k (redM M i) (redR M r i)) : ℤ) ≤
      14 * (((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) * B)) := by
  obtain ⟨S1, S2, -, S4, S5, S6, -⟩ := hS
  set x' := Affine.gsolve k (redM M i) (redR M r i)
  have t1 : ((∑ j, ∑ l, hq (M j l) : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) * (2 * B)) :=
    sum_fin_le fun j => sum_fin_le fun l => hq_le (S1 j l)
  have t2 : ((∑ j, hq (r j) : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * (2 * B) := sum_fin_le fun j => hq_le (S2 j)
  have t3 : ((∑ l, (hq (x' l) + hq (M i l.succ * x' l)) : ℕ) : ℤ) ≤ (k : ℤ) * (4 * B) :=
    sum_fin_le fun l => by simp only [Nat.cast_add]; linarith [hq_le (S4 l).1, hq_le (S4 l).2]
  have t4 : ((∑ t : Fin (k + 1),
      (hq (∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < t.val), M i l.succ * x' l) +
        hq (r i - ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < t.val), M i l.succ * x' l)) : ℕ) : ℤ) ≤
      ((k + 1 : ℕ) : ℤ) * (4 * B) :=
    sum_fin_le fun t => by
      simp only [Nat.cast_add]
      linarith [hq_le (S5 (Finset.univ.filter (fun l : Fin k => l.val < t.val))).1,
        hq_le (S5 (Finset.univ.filter (fun l : Fin k => l.val < t.val))).2]
  have t5 := hq_le S6
  have e : (backX M r i x' : ℤ) = ((∑ j, ∑ l, hq (M j l) : ℕ) : ℤ) + ((∑ j, hq (r j) : ℕ) : ℤ) +
      ((∑ l, (hq (x' l) + hq (M i l.succ * x' l)) : ℕ) : ℤ) +
      ((∑ t : Fin (k + 1),
      (hq (∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < t.val), M i l.succ * x' l) +
        hq (r i - ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < t.val), M i l.succ * x' l)) : ℕ) : ℤ) +
      (hq ((r i - ∑ l, M i l.succ * x' l) / M i 0) : ℤ) := by
    simp only [backX, Nat.cast_add]
  have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
  rw [e]
  rw [hk1] at t1 t2 t4 ⊢
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hKB : (0 : ℤ) ≤ ((k : ℤ) + 1) * B := by positivity
  nlinarith

/-- `14 (k+1)² lam^2000 ≤ 64 lam^2004` for `k < n`-sized systems. -/
lemma KK_le {s Z : ℕ} (hn : 1 ≤ n) (hZ : 1 ≤ Z) {k : ℕ} (hk : k ≤ n) :
    14 * (((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) * lam s n Z ^ 2000)) ≤ 64 * lam s n Z ^ 2004 := by
  have hnl := n_le_lam (s := s) (n := n) hZ
  have hK : ((k + 1 : ℕ) : ℤ) ≤ 2 * lam s n Z := by
    have h1 : (k : ℤ) ≤ n := by exact_mod_cast hk
    have h2 : (1 : ℤ) ≤ n := by exact_mod_cast hn
    push_cast; linarith
  have hK0 : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by positivity
  have hL := lam_two (s := s) hn hZ
  have h0 : (0 : ℤ) ≤ lam s n Z ^ 2000 := le_of_lt (pow_pos (lam_pos hn hZ) _)
  have h1 : ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) * lam s n Z ^ 2000) ≤
      (2 * lam s n Z) * ((2 * lam s n Z) * lam s n Z ^ 2000) :=
    mul_le_mul hK (mul_le_mul_of_nonneg_right hK h0) (by positivity) (by positivity)
  have e : (2 * lam s n Z) * ((2 * lam s n Z) * lam s n Z ^ 2000) = 4 * lam s n Z ^ 2002 := by ring
  have h2 : lam s n Z ^ 2002 ≤ lam s n Z ^ 2004 := pow_le_L4 hn hZ (by norm_num)
  have h3 : (0 : ℤ) ≤ lam s n Z ^ 2004 := le_of_lt (pow_pos (lam_pos hn hZ) _)
  linarith

lemma fOfW_foldW (c : Ctx n) (J : Finset (Fin n)) (d W : Vec n) : c.fOfW J d W (c.foldW J d W) = c.fvec J d W := by
  funext l
  simp only [Ctx.fOfW, Ctx.fvec, Ctx.foldW]
  split <;> rename_i h <;> simp only [h]

section Reach

variable {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
  (hZ : ∀ j, |h₀ j| < 2 ^ Z) {τ : ℕ} {c : Ctx n} (hR : ReachPh (phaseFuel n Z) U h₀ τ c.E c.h) {x : Fin n}
  (hc : choosePair c.E c.h = some (x, c.y))
include hU hs hZ hR hc

/-- The call context of a reachable state is bounded. -/
lemma reach_CB : CB s Z c := by
  obtain ⟨hn, hZ1⟩ := reach_pos hU hs hZ hR c.y
  obtain ⟨-, hh, hE, -⟩ := phaseBits_outer hU hs hZ hR
  refine ⟨hn, hZ1, fun a b => (hE a b).2, fun j => ?_⟩
  have h1 := twoZ_le_lam (s := s) (n := n) (Z := Z) hn
  rw [abs_of_pos (hh j).1]
  exact le_bitV hn hZ1 (k := 1) (by norm_num) (by rw [pow_one]; linarith [(hh j).2])

/-- The framework of a reachable call context. -/
lemma reach_elem : CtxOK c ∧ ElemT c (phaseFuel n Z) (TP c) (TR c) (QC c) := by
  obtain ⟨⟨Mt, hFi⟩, -, -, -⟩ := hR.bounds hU (phaseFuel_ok n Z) hZ hs
  exact ⟨ctxOK_of_frame hU hFi hc, elemT_tp hU hFi hc (phaseFuel_ok n Z).corr⟩

/-- Magnitudes at a state of the call. -/
lemma tp_mag {W₀ W : Vec n} {A : Finset (Fin n)} (hP : TP c W₀ A W) :
    (nrmZ W : ℤ) ≤ lam s n Z ^ 2004 ∧ (nrmZ (c.p W) : ℤ) ≤ lam s n Z ^ 2004 ∧
    ∀ i, ((c.p W i).natAbs : ℤ) ≤ lam s n Z ^ 2004 ∧ (nrmZ (c.fire W i) : ℤ) ≤ lam s n Z ^ 2004 := by
  have hcb := reach_CB hU hs hZ hR hc
  obtain ⟨h1, h2, -, h4⟩ := phaseBits_state hU hs hZ hR hc hP
  exact ⟨hcb.vec h1, hcb.vec h2, fun i => ⟨natAbs_le_L4 hcb.n1 hcb.Z1 (h2 i), hcb.vec (h4 i).1⟩⟩

variable {W₀ W : Vec n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n}
  (hP : TP c W₀ A W) (hgi : GI c A b) (hj : j ∈ A) (haff : ∀ l ∈ comp c.G A j, gb c.G b l = 0)
include hP hgi hj haff

/-- **The solver**: every level of the fold's `gsolveB` records operands `≤ Vb`. -/
lemma gsolveB_ok {J : Finset (Fin n)} (hJ : J = comp c.G A j) {d : Vec n} (hd : d = Ctx.marks J b) :
    ∀ (k' : ℕ) (M : Fin k' → Fin k' → ℚ) (r : Fin k' → ℚ),
      GLevel (fun a a' => (c.G ((c.delList J d).get a) ((c.delList J d).get a') : ℚ))
        (fun a => (c.p W ((c.delList J d).get a) : ℚ)) k' M r → k' ≤ n → (gsolveB k' M r).mx ≤ Vb s n Z
  | 0, _, _, _, _ => by simp [gsolveB]
  | k' + 1, M, r, hl, hk => by
    have hcb := reach_CB hU hs hZ hR hc
    have hn := hcb.n1
    have hZ1 := hcb.Z1
    obtain ⟨⟨i0, hi0⟩, hSB⟩ := phaseBits_solve hU hs hZ hR hc hP hgi hj haff hJ hd hl
    have hS := hSB i0 hi0
    rw [bitV_eq] at hS
    have hB0 : (0 : ℤ) ≤ lam s n Z ^ 2000 := le_of_lt (pow_pos (lam_pos hn hZ1) _)
    have hKK := KK_le (s := s) hn hZ1 (k := k') (by omega)
    simp only [gsolveB, BC.mx_bind, mx_btick]
    refine max_le (le_Vb hn hZ1 ?_) ?_
    · have h1 := pivX_le (k := k') (fun j => hS.1 j 0)
      have h2 : ((k' + 1 : ℕ) : ℤ) * (2 * lam s n Z ^ 2000) ≤
          14 * (((k' + 1 : ℕ) : ℤ) * (((k' + 1 : ℕ) : ℤ) * lam s n Z ^ 2000)) := by
        have h1' : (1 : ℤ) ≤ ((k' + 1 : ℕ) : ℤ) := by push_cast; linarith [(Nat.cast_nonneg k' : (0 : ℤ) ≤ k')]
        have : (0 : ℤ) ≤ ((k' + 1 : ℕ) : ℤ) * lam s n Z ^ 2000 := by positivity
        nlinarith
      linarith
    · rw [hi0]
      simp only [BC.mx_bind, mx_btick, BC.mx_pure]
      refine max_le (le_Vb hn hZ1 (le_trans (redX_le hB0 hS) hKK)) (max_le ?_ (max_le ?_ (Nat.zero_le _)))
      · exact gsolveB_ok hJ hd k' _ _ (GLevel.step hl hi0) (by omega)
      · rw [val_gsolveB]
        exact le_Vb hn hZ1 (le_trans (backX_le hB0 hS) hKK)

/-- **The fold's translation** `foldTB`: operands `≤ Vb`. -/
lemma foldTB_ok {J : Finset (Fin n)} (hJ : J = comp c.G A j) {d : Vec n} (hd : d = Ctx.marks J b)
    (hL : 0 < c.lev J d W) : (c.foldTB J d W (c.p W)).mx ≤ Vb s n Z := by
  have hcb := reach_CB hU hs hZ hR hc
  have hn := hcb.n1
  have hZ1 := hcb.Z1
  have hdR : Range6 d := hd ▸ marks_range hgi.range J
  obtain ⟨hlev, -, hw, hf, -, -, -, -, hcc, -⟩ := phaseBits_fold hU hs hZ hR hc hP hgi hj haff hJ hd hL
  obtain ⟨-, hpW, -⟩ := tp_mag hU hs hZ hR hc hP
  have hlen : (c.delList J d).length ≤ n := (List.length_filter_le _ _).trans (by simp)
  have hL4 : (0 : ℤ) ≤ lam s n Z ^ 2004 := le_of_lt (pow_pos (lam_pos hn hZ1) _)
  simp only [Ctx.foldTB, BC.mx_bind, mx_btick, BC.mx_pure]
  refine max_le (opX_le_Vb hn hZ1 ?_) (max_le (gsolveB_ok hU hs hZ hR hc hP hgi hj haff hJ hd _ _ _
    GLevel.refl hlen) (max_le ?_ (Nat.zero_le _)))
  · push_cast; linarith [hcb.range hdR, n_le_L4 (s := s) hn hZ1]
  · rw [val_gsolveB]
    show c.foldX J d W (c.p W) (c.foldW J d W) ≤ Vb s n Z
    unfold Ctx.foldX
    rw [fOfW_foldW]
    refine opX_add_le_Vb hn hZ1 ?_ ?_
    · push_cast
      linarith [hcb.cmag, hcb.vec hf, hcb.range hdR, V_le_L4 hn hZ1 hlev, V_le_L4 hn hZ1 hcc]
    · have h1 : ((∑ a, (hq (c.foldW J d W a) + hq (c.foldW J d W a / (c.lev J d W : ℚ)) +
          hq (c.foldW J d W a / (c.lev J d W : ℚ) + 1 / 2)) : ℕ) : ℤ) ≤
          ((c.delList J d).length : ℤ) * (6 * bitV s n Z) := by
        refine sum_fin_le fun a => ?_
        obtain ⟨-, w2, w3, w4, w5, w6, w7⟩ := hw a
        simp only [Nat.cast_add]
        linarith [hq_le (q := c.foldW J d W a) ⟨w2, w3⟩,
          hq_le (q := c.foldW J d W a / (c.lev J d W : ℚ)) ⟨w4, w5⟩,
          hq_le (q := c.foldW J d W a / (c.lev J d W : ℚ) + 1 / 2) ⟨w6, w7⟩]
      have h2 : ((c.delList J d).length : ℤ) ≤ lam s n Z := by
        have := n_le_lam (s := s) (n := n) hZ1
        have : ((c.delList J d).length : ℤ) ≤ n := by exact_mod_cast hlen
        linarith
      rw [bitV_eq] at h1
      have h0 : (0 : ℤ) ≤ lam s n Z ^ 2000 := le_of_lt (pow_pos (lam_pos hn hZ1) _)
      have h3 : ((c.delList J d).length : ℤ) * (6 * lam s n Z ^ 2000) ≤ lam s n Z * (6 * lam s n Z ^ 2000) :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
      have e : lam s n Z * (6 * lam s n Z ^ 2000) = 6 * lam s n Z ^ 2001 := by ring
      have h4 : lam s n Z ^ 2001 ≤ lam s n Z ^ 2004 := pow_le_L4 hn hZ1 (by norm_num)
      linarith

/-- **The corrections** `corrLoopKB` from the fold's translation: operands `≤ Vb`. -/
lemma corrLoopKB_ok {J : Finset (Fin n)} (hJ : J = comp c.G A j) {d : Vec n} (hd : d = Ctx.marks J b)
    (hL : 0 < c.lev J d W) :
    ∀ (f i : ℕ) (W' pv : Vec n), CorrReach c J (W + c.foldT J d W) i W' → i + f ≤ (phaseFuel n Z).corr →
      (∀ m ∈ J, pv m = c.p W' m) → (c.corrLoopKB (jList J) f W' pv).mx ≤ Vb s n Z
  | 0, _, _, _, _, _, _ => by simp [Ctx.corrLoopKB]
  | f + 1, i, W', pv, hRc, hi, hpv => by
    have hcb := reach_CB hU hs hZ hR hc
    have hn := hcb.n1
    have hZ1 := hcb.Z1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hCR, -⟩ := phaseBits_fold hU hs hZ hR hc hP hgi hj haff hJ hd hL
    obtain ⟨hW', hpW', -⟩ := hCR i W' (by omega) hRc
    have hL4 : (0 : ℤ) ≤ lam s n Z ^ 2004 := le_of_lt (pow_pos (lam_pos hn hZ1) _)
    have hV0 : (0 : ℤ) ≤ bitV s n Z := by rw [bitV_eq]; exact le_of_lt (pow_pos (lam_pos hn hZ1) _)
    have hnL : (nrmL (jList J) pv : ℤ) ≤ lam s n Z ^ 2004 := by
      have h1 := nrmL_le (v := pv) (B := bitV s n Z) hV0 (jList J)
        (fun m hm => by rw [hpv m (mem_jList.1 hm)]; exact hpW' m)
      have h2 : ((jList J).length : ℤ) ≤ lam s n Z := by
        have : ((jList J).length : ℤ) ≤ n := by exact_mod_cast length_jList_le J
        linarith [n_le_lam (s := s) (n := n) hZ1]
      have h3 : ((jList J).length : ℤ) * bitV s n Z ≤ lam s n Z * bitV s n Z := mul_le_mul_of_nonneg_right h2 hV0
      have e : lam s n Z * bitV s n Z = lam s n Z ^ 2001 := by rw [bitV_eq]; ring
      have h4 : lam s n Z ^ 2001 ≤ lam s n Z ^ 2004 := pow_le_L4 hn hZ1 (by norm_num)
      linarith
    simp only [Ctx.corrLoopKB, BC.mx_bind, mx_btick]
    refine max_le (opX_le_Vb hn hZ1 (by push_cast; linarith [n_le_L4 (s := s) hn hZ1])) ?_
    rcases hfd : (jList J).find? (fun l => decide (0 < pv l)) with _ | l
    · simp
    · have hlJ : l ∈ J := mem_jList.1 (List.mem_of_find?_eq_some hfd)
      have hpos : 0 < pv l := by simpa using List.find?_some hfd
      simp only [BC.mx_bind, mx_btick]
      refine max_le (opX_le_Vb hn hZ1 (by push_cast; linarith [hcb.cmag, hcb.vec hW'])) ?_
      have e : W' + pv l • ev l = c.fire W' l := by rw [hpv l hlJ]; rfl
      rw [e]
      refine corrLoopKB_ok hJ hd hL f (i + 1) _ _ (hRc.succ hlJ (by rw [← hpv l hlJ]; exact hpos)) (by omega)
        fun m hm => ?_
      rw [if_pos (mem_jList.2 hm), hpv m hm, hpv l hlJ, p_fire]

/-- **The affine operation** `affOpKB` on the component of `j` (marks of `b`): operands `≤ Vb`, and a continuing
outcome is a state of the call with counters within budget. -/
lemma affOpKB_ok (sk : KS) (hks : KSok n sk) :
    (c.affOpKB (comp c.G A j) (Ctx.marks (comp c.G A j) b) (phaseFuel n Z).corr W sk).mx ≤ Vb s n Z ∧
    ContP (fun W' s' => TP c W₀ A W' ∧ KSok n s')
      (c.affOpKB (comp c.G A j) (Ctx.marks (comp c.G A j) b) (phaseFuel n Z).corr W sk).val := by
  have hcb := reach_CB hU hs hZ hR hc
  have hn := hcb.n1
  have hZ1 := hcb.Z1
  obtain ⟨-, hE⟩ := reach_elem hU hs hZ hR hc
  have hT := hE.aff W₀ A b W j hP hgi hj haff
  set J := comp c.G A j with hJ
  set d := Ctx.marks J b with hd
  have hdR : Range6 d := marks_range hgi.range J
  obtain ⟨hW, hpW, -⟩ := tp_mag hU hs hZ hR hc hP
  have hL4 : (0 : ℤ) ≤ lam s n Z ^ 2004 := le_of_lt (pow_pos (lam_pos hn hZ1) _)
  have hnL := n_le_L4 (s := s) hn hZ1
  constructor
  · simp only [Ctx.affOpKB, BC.mx_bind, mx_btick]
    refine max_le (opX_le_Vb hn hZ1 (by push_cast; linarith [hcb.cmag])) ?_
    by_cases h1 : ∀ l ∈ J, c.p W l ≤ 0
    · rw [if_pos h1]; simp
    · rw [if_neg h1]
      simp only [BC.mx_bind, mx_btick]
      refine max_le (opX_le_Vb hn hZ1 (by push_cast; linarith [hcb.cmag, hcb.range hdR])) ?_
      by_cases h2 : 0 < c.lev J d W
      · rw [if_pos h2]
        simp only [BC.mx_bind, mx_btick]
        refine max_le (opX_le_Vb hn hZ1 ?_) ?_
        · have : (sk.fs : ℤ) ≤ n := by exact_mod_cast hks.2
          push_cast; linarith
        by_cases h3 : n < sk.fs + J.card
        · rw [if_pos h3]; simp
        · rw [if_neg h3]
          obtain ⟨-, -, -, -, -, -, -, -, -, hT', -, -, hCL⟩ :=
            phaseBits_fold hU hs hZ hR hc hP hgi hj haff hJ hd h2
          simp only [BC.mx_bind, mx_btick]
          refine max_le (foldTB_ok hU hs hZ hR hc hP hgi hj haff hJ hd h2) ?_
          rw [val_foldTB]
          refine max_le (opX_le_Vb hn hZ1 ?_) (max_le (corrLoopKB_ok hU hs hZ hR hc hP hgi hj haff hJ hd h2
            _ 0 _ _ CorrReach.zero (by omega) (fun _ _ => rfl)) ?_)
          · push_cast; linarith [hcb.cmag, hcb.vec (fun l => (hT' l).1)]
          · rw [val_corrLoopKB c J _ _ _ (fun _ _ => rfl)]
            rcases hr : c.corrLoop J (phaseFuel n Z).corr (W + c.foldT J d W) with _ | W'
            · simp
            · obtain ⟨hW', -, -⟩ := hCL W' hr
              simp only [BC.mx_bind, mx_btick, BC.mx_pure]
              exact max_le (opX_le_Vb hn hZ1 (by push_cast; linarith [hcb.cmag, hcb.vec hW'])) (Nat.zero_le _)
      · rw [if_neg h2]
        simp only [BC.mx_bind, mx_btick, BC.mx_pure]
        refine max_le (opX_le_Vb hn hZ1 ?_) (Nat.zero_le _)
        obtain ⟨-, -, f3, f4, f5, f6, -, -⟩ := phaseBits_fallback hU hs hZ hR hc hP hdR (c.reflI J W)
          (g := ∑ l ∈ J, d l * c.h l) (k := c.reflK J d W) (β := c.reflB J d W) (a := c.reflA J d W)
          rfl rfl rfl rfl
        push_cast
        linarith [hcb.cmag, hcb.range hdR, hcb.vec f4, hcb.vec f6, V_le_L4 hn hZ1 f3, V_le_L4 hn hZ1 f5]
  · intro W' s' hr
    rw [val_affOpKB] at hr
    unfold Ctx.affOpK at hr
    by_cases h1 : ∀ l ∈ J, c.p W l ≤ 0
    · rw [if_pos h1] at hr
      simp only [Prod.mk.injEq, PO.cont.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨hP, hks⟩
    · rw [if_neg h1] at hr
      by_cases h2 : 0 < c.lev J d W
      · rw [if_pos h2] at hr
        by_cases h3 : n < sk.fs + J.card
        · rw [if_pos h3] at hr; simp at hr
        · rw [if_neg h3] at hr
          have hm := congrArg Prod.fst hr
          have hs' := congrArg Prod.snd hr
          simp only at hm hs'
          have ha : c.affOp J d (phaseFuel n Z).corr W = .cont W' := by
            unfold Ctx.affOp; rw [if_neg h1, if_pos h2]; exact hm
          rw [ha] at hT
          simp only [TOk, SortedP] at hT
          refine ⟨hT.1, ?_⟩
          rw [← hs']
          exact ⟨hks.1, by simp only; omega⟩
      · rw [if_neg h2] at hr
        simp only [Prod.mk.injEq] at hr
        obtain ⟨ha, rfl⟩ := hr
        rw [ha] at hT
        simp only [TOk, SortedP] at hT
        exact ⟨hT.1, hks⟩

end Reach

end QuiverMutation.SimpleDesc.Phase
