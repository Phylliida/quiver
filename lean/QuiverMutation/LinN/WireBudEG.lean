import QuiverMutation.LinN.WireSegEG

/-!
# Theorem N, n⁵ form: the discounted witness budgets along a run

`docs/lean-ug/LINN-BLUEPRINT.md`, assembly step F (wiring). `budN ℓ : BudData (coreN …) ℓ (resetsN … ℓ) (segN … ℓ)`:

* the discount `QN ℓ`: multiplied by `2·h_old/h_new` (heights of `ℓ`) at each exceptional step of `ℓ`
  (`ExN`, the Euclidean steps on `ℓ`); `sum_logQ`: `Σ_ℓ log₂ Q_ℓ(T) ≤ 2·#non-calm + nX`;
* the budget `UN ℓ R t = U_{K_R}(γ_ℓ(t))`, computed with the roots `σ₀` of the reset end (frozen on the validity
  interval) and the witness `vK`;
* `U_end` from `UK_end_le` on the `KRun` of the phase (`krunN`); `U_step` from the fold-firing step (`P_K` of a pivot
  in `K` is `≤ −1`, of a lower pivot outside `K` is `≤ 0`) and the Euclidean steps (`UK_move`, after
  `Lin28.pot_step`: sign reversal `×2`, compression `×(k+1) ≤ h_old/h_new`); `U_nonneg` from `UK_ge_wired`.
-/

namespace QuiverMutation.LinN

open Finset Lin28 Matrix Kac Accel

set_option linter.unusedSectionVars false

variable {n : ℕ} {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n} {hmin : ℝ}

/-! ### Pattern charges of pivots -/

section PK

variable {σ : Fin n → Vec n} {G : Matrix (Fin n) (Fin n) ℤ} {K : Finset (Fin n)} {v : Fin n → ℤ}

lemma PK_member (hS : IsCartanLike (cartan B)) (hPat : PatOK G K v) (hR : PatRoots B φ σ G K) {i : Fin n}
    (hi : i ∈ K) : PK K v (pairs B σ (σ i)) ≤ -1 := by
  have hcol := hPat.wit.col i hi
  unfold PK UGCharge.L pairs
  calc ∑ k ∈ K, v k * bil (cartan B) (σ i) (σ k) = ∑ k ∈ K, v k * G k i :=
        sum_congr rfl fun k hk => by rw [hR.gram k hk i hi, bil_comm hS]
    _ ≤ -1 := hcol

lemma PK_obtuse (hPat : PatOK G K v) {x : Vec n} (hx : ∀ k ∈ K, bil (cartan B) x (σ k) ≤ 0) :
    PK K v (pairs B σ x) ≤ 0 := by
  unfold PK UGCharge.L pairs
  refine sum_nonpos fun k hk => ?_
  have := hPat.wit.pos k hk
  have := hx k hk
  nlinarith

lemma PK_pivot (hS : IsCartanLike (cartan B)) (hPat : PatOK G K v) (hR : PatRoots B φ σ G K) {x : Vec n}
    {i : Fin n} (hxi : i ∈ K → x = σ i) (hob : i ∉ K → ∀ k ∈ K, bil (cartan B) x (σ k) ≤ 0) :
    PK K v (pairs B σ x) ≤ 0 := by
  by_cases hi : i ∈ K
  · rw [hxi hi]; have := PK_member hS hPat hR hi; omega
  · exact PK_obtuse hPat (hob hi)

lemma PK_sub_smul (K : Finset (Fin n)) (v : Fin n → ℤ) (σ : Fin n → Vec n) (y x : Vec n) (a : ℤ) :
    PK K v (pairs B σ (y - a • x)) = PK K v (pairs B σ y) - a * PK K v (pairs B σ x) := by
  rw [PK_pairs, PK_pairs, PK_pairs, bil_sub_smul_left]

end PK

/-! ### The witness budget across a Euclidean step -/

section Move

variable (hs : Setting B φ w0 hmin)

include hs in
/-- **The witness budget across a Euclidean step on `ℓ`** (after `Lin28.pot_step`): with the pivot obtuse to the
lower positions of the taller root, `U_K(γ_ℓ') ≤ 2 (h_ℓ/h_ℓ') U_K(γ_ℓ)`. -/
theorem UK_move {c c' : CfgN B φ} {i j ℓ : Fin n} (hmv : MoveStep c.base c'.base i j) (hℓ : ℓ = i ∨ ℓ = j)
    (hob : ∀ k, bin hmin c.st k < bin hmin c.st j → k ≠ i → pr c.st i k ≤ 0)
    {K : Finset (Fin n)} {v : Fin n → ℤ} {σ₀ : Fin n → Vec n} {G : Matrix (Fin n) (Fin n) ℤ}
    (hPat : PatOK G K v) (hR : PatRoots B φ σ₀ G K) (hK : K.Nonempty)
    (hfix : ∀ k ∈ K, c.st.1 k = σ₀ k) (hlow : ∀ k ∈ K, bin hmin c.st k < bin hmin c.st ℓ) :
    (UK (PK K v (pairs B σ₀ (c'.st.1 ℓ))) : ℝ) ≤
      2 * (ev φ (c.st.1 ℓ) / ev φ (c'.st.1 ℓ)) * UK (PK K v (pairs B σ₀ (c.st.1 ℓ))) := by
  have hS := isCartanLike_cartan hs.skew
  set Γ := c.st with hΓ
  have htall : ∀ k ∈ K, ev φ (σ₀ k) ≤ ev φ (Γ.1 ℓ) := fun k hk => by
    rw [← hfix k hk]; exact (bin_lt_ht hs Γ (hlow k hk)).le
  have hU0 : (4621 : ℝ) ≤ UK (PK K v (pairs B σ₀ (Γ.1 ℓ))) := by
    exact_mod_cast UK_ge_wired hs.skew hs.w hs.pos hPat hR hK (Γ.2.pos ℓ) htall fun k _ => rfl
  have hr1 : 1 ≤ ev φ (Γ.1 ℓ) / ev φ (c'.st.1 ℓ) := by
    rw [one_le_div (Lin28.ev_pos _ ℓ)]; exact move_ht_le hs hmv ℓ
  have hfinal : ∀ U' : ℤ, ((U' : ℝ) ≤ UK (PK K v (pairs B σ₀ (Γ.1 ℓ))) ∨
      (U' : ℝ) ≤ 2 * UK (PK K v (pairs B σ₀ (Γ.1 ℓ))) ∨
      (U' : ℝ) ≤ ev φ (Γ.1 ℓ) / ev φ (c'.st.1 ℓ) * UK (PK K v (pairs B σ₀ (Γ.1 ℓ)))) →
      (U' : ℝ) ≤ 2 * (ev φ (Γ.1 ℓ) / ev φ (c'.st.1 ℓ)) * UK (PK K v (pairs B σ₀ (Γ.1 ℓ))) := by
    intro U' h
    rcases h with h | h | h <;> nlinarith
  apply hfinal
  obtain ⟨⟨hij, hp, hlt⟩, -, hst⟩ := hmv
  change 0 < bil (cartan B) (Γ.1 i) (Γ.1 j) at hp
  change ev φ (Γ.1 i) < ev φ (Γ.1 j) at hlt
  change c'.st.1 = moveV Γ i j at hst
  have hxP := Γ.2.pos i
  have hyP := Γ.2.pos j
  have hne : Γ.1 i ≠ Γ.1 j := ne_of_unimod Γ.2.unimod hij
  have hα : 0 < bil (cartan B) (Γ.1 j) (Γ.1 i) := by rw [bil_comm hS]; exact hp
  -- `P_K` of the pivot, when `ℓ` is the taller root
  have hPx : j = ℓ → PK K v (pairs B σ₀ (Γ.1 i)) ≤ 0 := by
    intro hjℓ
    refine PK_pivot hS hPat hR (i := i) (fun hiK => hfix i hiK) fun hiK k hk => ?_
    rw [← hfix k hk]
    exact hob k (hjℓ ▸ hlow k hk) (fun h' => hiK (h' ▸ hk))
  by_cases hℓj : ℓ = j
  · have hc' : c'.st.1 ℓ = (macroNew B φ (Γ.1 i) (Γ.1 j)).2 := by rw [hst, hℓj, moveV_snd]
    have hPx' := hPx hℓj.symm
    rw [hℓj] at hc' htall ⊢
    by_cases hd : bil (cartan B) (Γ.1 j) (Γ.1 i) = 2 ∧ ev φ (Γ.1 j) < 2 * ev φ (Γ.1 i)
    · -- compression, the tall position
      right; right
      have hm : macroNew B φ (Γ.1 i) (Γ.1 j) = (Γ.1 i - divK φ (Γ.1 i) (Γ.1 j) • (Γ.1 j - Γ.1 i),
          (Γ.1 j - Γ.1 i) - (Γ.1 i - divK φ (Γ.1 i) (Γ.1 j) • (Γ.1 j - Γ.1 i))) := by
        unfold macroNew; rw [if_pos hd]
      rw [hm] at hc'
      have hc := compression_height hxP.2 hlt hd.2
      simp only at hc
      obtain ⟨-, -, -, hk1, hratio⟩ := hc
      have hk1' : (1 : ℤ) ≤ divK φ (Γ.1 i) (Γ.1 j) := by unfold divK; rw [ev_sub']; exact hk1
      have hk0 : (0 : ℤ) ≤ divK φ (Γ.1 i) (Γ.1 j) := by omega
      have hevb : ev φ (c'.st.1 j) = (divK φ (Γ.1 i) (Γ.1 j) + 1) * (ev φ (Γ.1 j) - ev φ (Γ.1 i)) -
          ev φ (Γ.1 i) := by
        rw [hc']; simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]; ring
      have hkδ : ((divK φ (Γ.1 i) (Γ.1 j) : ℝ) + 1) * ((divK φ (Γ.1 i) (Γ.1 j) + 1) *
          (ev φ (Γ.1 j) - ev φ (Γ.1 i)) - ev φ (Γ.1 i)) ≤ ev φ (Γ.1 j) := by
        unfold divK; rw [ev_sub']; exact hratio
      have hr : (divK φ (Γ.1 i) (Γ.1 j) : ℝ) + 1 ≤ ev φ (Γ.1 j) / ev φ (c'.st.1 j) := by
        rw [le_div_iff₀ (Lin28.ev_pos _ j), hevb]; exact hkδ
      have hlin : PK K v (pairs B σ₀ (c'.st.1 j)) =
          (divK φ (Γ.1 i) (Γ.1 j) + 1) * PK K v (pairs B σ₀ (Γ.1 j)) -
            (divK φ (Γ.1 i) (Γ.1 j) + 2) * PK K v (pairs B σ₀ (Γ.1 i)) := by
        rw [hc', PK_pairs, PK_pairs, PK_pairs]
        simp only [bil, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
      have key := UK_compression_tall (Py := PK K v (pairs B σ₀ (Γ.1 j))) hk0 hPx'
      rw [← hlin] at key
      have hU0' : (0 : ℝ) ≤ UK (PK K v (pairs B σ₀ (Γ.1 j))) := by rw [← hℓj]; linarith
      have key' : (UK (PK K v (pairs B σ₀ (c'.st.1 j))) : ℝ) ≤
          ((divK φ (Γ.1 i) (Γ.1 j) : ℝ) + 1) * UK (PK K v (pairs B σ₀ (Γ.1 j))) := by exact_mod_cast key
      calc (UK (PK K v (pairs B σ₀ (c'.st.1 j))) : ℝ)
          ≤ ((divK φ (Γ.1 i) (Γ.1 j) : ℝ) + 1) * UK (PK K v (pairs B σ₀ (Γ.1 j))) := key'
        _ ≤ ev φ (Γ.1 j) / ev φ (c'.st.1 j) * UK (PK K v (pairs B σ₀ (Γ.1 j))) :=
            mul_le_mul_of_nonneg_right hr hU0'
    · have hm : macroNew B φ (Γ.1 i) (Γ.1 j) =
          (Γ.1 i, normPos φ (Γ.1 j - bil (cartan B) (Γ.1 j) (Γ.1 i) • Γ.1 i)) := by
        unfold macroNew; rw [if_neg hd]
      rw [hm] at hc'
      have hev : ev φ (Γ.1 j - bil (cartan B) (Γ.1 j) (Γ.1 i) • Γ.1 i) =
          ev φ (Γ.1 j) - bil (cartan B) (Γ.1 j) (Γ.1 i) * ev φ (Γ.1 i) := by
        simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]
      by_cases hneg : ev φ (Γ.1 j - bil (cartan B) (Γ.1 j) (Γ.1 i) • Γ.1 i) < 0
      · -- sign reversal
        right; left
        have hc'' : c'.st.1 j = bil (cartan B) (Γ.1 j) (Γ.1 i) • Γ.1 i - Γ.1 j := by
          rw [hc']; unfold normPos; rw [if_pos hneg, neg_sub]
        have hα3 : 3 ≤ bil (cartan B) (Γ.1 j) (Γ.1 i) := by
          by_contra h3
          have : bil (cartan B) (Γ.1 j) (Γ.1 i) = 1 ∨ bil (cartan B) (Γ.1 j) (Γ.1 i) = 2 := by omega
          rcases this with h1 | h2
          · rw [hev, h1] at hneg; push_cast at hneg; linarith
          · rw [hev, h2] at hneg; push_cast at hneg; exact hd ⟨h2, by linarith⟩
        have hpos' : 0 < ev φ (bil (cartan B) (Γ.1 j) (Γ.1 i) • Γ.1 i - Γ.1 j) := by
          rw [← hc'']; exact Lin28.ev_pos _ j
        have key := UK_sign_reversal_wired hs.skew hs.w hs.pos hPat hR hK hxP hyP hne hα3 hlt hpos' htall
        rw [← hc''] at key
        exact_mod_cast key
      · -- a plain move: `P_K` does not decrease
        left
        have hc'' : c'.st.1 j = Γ.1 j - bil (cartan B) (Γ.1 j) (Γ.1 i) • Γ.1 i := by
          rw [hc']; unfold normPos; rw [if_neg hneg]
        have hmono : PK K v (pairs B σ₀ (Γ.1 j)) ≤ PK K v (pairs B σ₀ (c'.st.1 j)) := by
          rw [hc'', PK_sub_smul]; nlinarith
        have : UK (PK K v (pairs B σ₀ (c'.st.1 j))) ≤ UK (PK K v (pairs B σ₀ (Γ.1 j))) := by
          unfold UK; omega
        exact_mod_cast this
  · have hℓi : ℓ = i := hℓ.resolve_right hℓj
    have hc' : c'.st.1 ℓ = (macroNew B φ (Γ.1 i) (Γ.1 j)).1 := by rw [hst, hℓi, moveV_fst _ hij]
    rw [hℓi] at hc' htall ⊢
    left
    by_cases hd : bil (cartan B) (Γ.1 j) (Γ.1 i) = 2 ∧ ev φ (Γ.1 j) < 2 * ev φ (Γ.1 i)
    · -- compression, the short position
      have hm : (macroNew B φ (Γ.1 i) (Γ.1 j)).1 = Γ.1 i - divK φ (Γ.1 i) (Γ.1 j) • (Γ.1 j - Γ.1 i) := by
        unfold macroNew; rw [if_pos hd]
      rw [hm] at hc'
      have hk0 : (0 : ℤ) ≤ divK φ (Γ.1 i) (Γ.1 j) := by
        unfold divK
        exact Int.floor_nonneg.2 (div_nonneg hxP.2.le (by rw [ev_sub']; linarith))
      have key := UK_compression_short_wired hs.skew hs.w hs.pos hPat hR hK hxP hyP hne hd.1 hlt hk0
      rw [← hc'] at key
      exact_mod_cast key
    · have hm : (macroNew B φ (Γ.1 i) (Γ.1 j)).1 = Γ.1 i := by unfold macroNew; rw [if_neg hd]
      rw [hm] at hc'
      rw [hc']

end Move

/-! ### Exceptional steps: the pivot is obtuse to the lower bins -/

section ExCases

variable (hs : Setting B φ w0 hmin) {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T)

include hs hrun in
lemma ExN_cases {ℓ : Fin n} {x : ℕ} (hx : x ∈ ExN hmin g T ℓ) :
    ∃ i j, MoveStep (g x).base (g (x + 1)).base i j ∧ (ℓ = i ∨ ℓ = j) ∧
      ∀ k, bin hmin (g x).st k < bin hmin (g x).st j → k ≠ i → pr (g x).st i k ≤ 0 := by
  classical
  obtain ⟨hxT, hch, hnf⟩ := by simpa only [ExN, mem_filter, mem_range] using hx
  rcases hrun x hxT with ⟨hfr, hb, hth, hst, -⟩ | ⟨hcl, hnoBad, hij, hbij, hp, hlt, hth, hst, -⟩ | ⟨hf⟩
  · refine ⟨_, _, Lin28.blocked_move (c := (g x).base) (c' := (g (x + 1)).base) hs hb hth hst, ?_,
      fun k hk hki => clean_obtuse hs _ hfr.2.1 hb.1 hk (Ne.symm hki)⟩
    by_contra hc; push Not at hc
    exact hch ((congrFun hst ℓ).trans (moveV_of_ne _ hc.1 hc.2))
  · refine ⟨_, _, ⟨⟨hij, hp, hlt⟩, hth, hst⟩, ?_, fun k hk hki => ?_⟩
    · by_contra hc; push Not at hc
      exact hch ((congrFun hst ℓ).trans (moveV_of_ne _ hc.1 hc.2))
    · by_contra hpos; push Not at hpos
      exact hnoBad _ hbij ⟨k, hbij ▸ hk, hpos⟩
  · rename_i y σ k
    by_cases hy : y = ℓ
    · exact absurd ⟨k, σ, hy ▸ hf⟩ hnf
    · exact absurd (fold_other hs hf (Ne.symm hy)) hch

include hs in
/-- A firing of `ℓ` changes `ℓ`. -/
lemma fires_change {ℓ σ : Fin n} {x : ℕ} (hf : FiresAt hmin g ℓ σ x) : (g (x + 1)).st.1 ℓ ≠ (g x).st.1 ℓ := by
  obtain ⟨-, -, hp, -, hupd, -⟩ := firesAt_data hs hf
  intro he
  rw [hupd] at he
  have h0 : pr (g x).st ℓ σ • (g x).st.1 σ = 0 := by
    have := congrArg (fun z => (g x).st.1 ℓ - z) he; simpa using this
  rcases smul_eq_zero.1 h0 with h | h
  · omega
  · have := bil_self_two hs (g x).st σ
    rw [h] at this; simp [bil] at this

end ExCases

/-! ### The discount -/

section Q

variable {g : ℕ → CfgN B φ} {T : ℕ}

open Classical in
/-- The discount factor of step `t`: `2 h_ℓ(t)/h_ℓ(t+1)` at an exceptional step of `ℓ`, else `1`. -/
noncomputable def cN (hmin : ℝ) (g : ℕ → CfgN B φ) (T : ℕ) (ℓ : Fin n) (t : ℕ) : ℝ :=
  if t ∈ ExN hmin g T ℓ then 2 * (ev φ ((g t).st.1 ℓ) / ev φ ((g (t + 1)).st.1 ℓ)) else 1

/-- **The discount** `Q_ℓ`. -/
noncomputable def QN (hmin : ℝ) (g : ℕ → CfgN B φ) (T : ℕ) (ℓ : Fin n) : ℕ → ℝ
  | 0 => 1
  | t + 1 => QN hmin g T ℓ t * cN hmin g T ℓ t

lemma cN_pos (ℓ : Fin n) (t : ℕ) : 0 < cN hmin g T ℓ t := by
  unfold cN; split_ifs
  · exact mul_pos two_pos (div_pos (Lin28.ev_pos _ _) (Lin28.ev_pos _ _))
  · exact one_pos

variable (hs : Setting B φ w0 hmin) (hrun : RunN hmin g T)

include hs hrun in
lemma cN_ge (ℓ : Fin n) (t : ℕ) : 1 ≤ cN hmin g T ℓ t := by
  classical
  unfold cN; split_ifs with h
  · have hT := mem_range.1 (mem_filter.1 h).1
    have h1 : 1 ≤ ev φ ((g t).st.1 ℓ) / ev φ ((g (t + 1)).st.1 ℓ) := by
      rw [one_le_div (Lin28.ev_pos _ _)]; exact step_ht_leN hs (hrun t hT) ℓ
    linarith
  · exact le_rfl

lemma QN_pos (ℓ : Fin n) : ∀ t, 0 < QN hmin g T ℓ t
  | 0 => one_pos
  | t + 1 => mul_pos (QN_pos ℓ t) (cN_pos ℓ t)

include hs hrun in
lemma QN_mono (ℓ : Fin n) (t : ℕ) : QN hmin g T ℓ t ≤ QN hmin g T ℓ (t + 1) := by
  show QN hmin g T ℓ t ≤ QN hmin g T ℓ t * cN hmin g T ℓ t
  have := QN_pos (g := g) (T := T) (hmin := hmin) ℓ t
  have := cN_ge hs hrun ℓ t
  nlinarith

lemma QN_quiet (ℓ : Fin n) (t : ℕ) (ht : t ∉ ExN hmin g T ℓ) : QN hmin g T ℓ (t + 1) = QN hmin g T ℓ t := by
  show QN hmin g T ℓ t * cN hmin g T ℓ t = _
  unfold cN; rw [if_neg ht, mul_one]

lemma logb_QN (ℓ : Fin n) : ∀ t, Real.logb 2 (QN hmin g T ℓ t) = ∑ x ∈ range t, Real.logb 2 (cN hmin g T ℓ x)
  | 0 => by simp [QN]
  | t + 1 => by
    rw [sum_range_succ, ← logb_QN ℓ t]
    show Real.logb 2 (QN hmin g T ℓ t * cN hmin g T ℓ t) = _
    rw [Real.logb_mul (QN_pos ℓ t).ne' (cN_pos ℓ t).ne']

end Q

/-! ### The witness budgets of the completed resets -/

section Bud

variable (hs : Setting B φ w0 hmin) {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T) (h0 : (g 0).cur = none)
  {H0 : ℝ} (hH0 : ∀ k, ev φ ((g 0).st.1 k) ≤ H0) (hn : 1 ≤ n)

include hs hrun h0 in
lemma roots_R {ℓ : Fin n} {R : ℕ} (hR : R ∈ RsN hmin g T ℓ) {k : Fin n} (hk : k ∈ resetPat hmin g ℓ (R - 1)) :
    (g R).st.1 k = (g (phStart hmin g ℓ (R - 1))).st.1 k := by
  have hd := rdN hs hrun h0 hR
  have hR1 := (mem_RsN.1 hR).1
  have hr := hd.rt; have hsr := hd.sr
  exact hd.fix R (by omega) (by omega) k (mem_low.2 (patt_low hs hrun h0 hR hk))

include hs hrun h0 in
/-- On the phase, the pattern roots are those of the reset end, and the pattern lies in lower bins. -/
lemma phase_roots {ℓ : Fin n} {R : ℕ} (hR : R ∈ RsN hmin g T ℓ) {u : ℕ} (h1 : phStart hmin g ℓ (R - 1) ≤ u)
    (h2 : u ≤ R) {k : Fin n} (hk : k ∈ resetPat hmin g ℓ (R - 1)) :
    (g u).st.1 k = (g R).st.1 k ∧ bin hmin (g u).st k < bin hmin (g u).st ℓ := by
  have hd := rdN hs hrun h0 hR
  have hR1 := (mem_RsN.1 hR).1
  have hkl := patt_low hs hrun h0 hR hk
  refine ⟨by rw [roots_R hs hrun h0 hR hk]; exact hd.fix u h1 (by omega) k (mem_low.2 hkl), ?_⟩
  rw [hd.bins u h1 (by omega) k, hd.bins u h1 (by omega) ℓ]; exact hkl

include hs hrun h0 in
lemma patOK_R {ℓ : Fin n} {R : ℕ} (hR : R ∈ RsN hmin g T ℓ) :
    PatOK (gK (g R).st (resetPat hmin g ℓ (R - 1))) (resetPat hmin g ℓ (R - 1))
      (vK (g R).st (resetPat hmin g ℓ (R - 1))) := by
  have hd := rdN hs hrun h0 hR
  have hR1 := (mem_RsN.1 hR).1
  set K := resetPat hmin g ℓ (R - 1)
  obtain ⟨v, hv⟩ := hd.patt.2.2.2.2.1
  have heq : ∀ i ∈ K, ∀ j ∈ K, gramF (g (lastRound hmin g ℓ (R - 1))).st i j = gramF (g R).st i j := by
    intro i hi j hj
    unfold gramF pr; rw [patt_roots hs hrun h0 hR hi, patt_roots hs hrun h0 hR hj]
  have hw : ∃ v, UGCharge.Witness (gramF (g R).st) K v 231 :=
    ⟨v, ⟨hv.pos, hv.le, fun j hj => by
      rw [sum_congr rfl fun i hi => by rw [← heq i hi j hj]]; exact hv.col j hj⟩⟩
  refine patOK_vK hs hd.patt.2.2.2.1 hw fun i hi j hj hij => ?_
  have hs1 : phStart hmin g ℓ (R - 1) ≤ R - 1 := by have := hd.sr; have := hd.rt; omega
  obtain ⟨ei, hli⟩ := phase_roots hs hrun h0 hR hs1 (by omega) hi
  obtain ⟨ej, hlj⟩ := phase_roots hs hrun h0 hR hs1 (by omega) hj
  obtain ⟨⟨k, σ, hf⟩, -⟩ := hd.calm (R - 1) hs1 le_rfl
  have := clean_obtuse hs _ hf.1.2.1 hli hlj hij
  unfold pr at this ⊢
  rw [← ei, ← ej]; exact this

lemma patRoots_R (ℓ : Fin n) (R : ℕ) :
    PatRoots B φ (g R).st.1 (gK (g R).st (resetPat hmin g ℓ (R - 1))) (resetPat hmin g ℓ (R - 1)) :=
  ⟨fun i _ => (g R).st.2.pos i, fun i hi j hj => by simp [gK, hi, hj, pr]⟩

/-- **The witness budget** of the reset ending at `R`, at time `t`. -/
noncomputable def UN (hmin : ℝ) (g : ℕ → CfgN B φ) (ℓ : Fin n) (R t : ℕ) : ℝ :=
  (UK (PK (resetPat hmin g ℓ (R - 1)) (vK (g R).st (resetPat hmin g ℓ (R - 1)))
    (pairs B (g R).st.1 ((g t).st.1 ℓ))) : ℝ)

open Classical in
/-- The pattern node fired by `ℓ` at step `u`, if any. -/
noncomputable def jjN (hmin : ℝ) (g : ℕ → CfgN B φ) (ℓ : Fin n) (K : Finset (Fin n)) (u : ℕ) : Option (Fin n) :=
  if h : ∃ σ ∈ K, FiresAt hmin g ℓ σ u then some (Classical.choose h) else none

open Classical in
/-- The amplitude of step `u` (`1` if `ℓ` does not fire). -/
noncomputable def aaN (hmin : ℝ) (g : ℕ → CfgN B φ) (ℓ : Fin n) (u : ℕ) : ℤ :=
  if ∃ σ, FiresAt hmin g ℓ σ u then ampN hmin g ℓ u else 1

include hs in
lemma jjN_eq {ℓ : Fin n} {K : Finset (Fin n)} {u : ℕ} {σ : Fin n} :
    jjN hmin g ℓ K u = some σ ↔ σ ∈ K ∧ FiresAt hmin g ℓ σ u := by
  classical
  unfold jjN
  constructor
  · intro h
    split_ifs at h with hex
    cases h; exact Classical.choose_spec hex
  · rintro ⟨hσ, hf⟩
    have hex : ∃ σ ∈ K, FiresAt hmin g ℓ σ u := ⟨σ, hσ, hf⟩
    rw [dif_pos hex, firesAt_unique hs (Classical.choose_spec hex).2 hf]

include hs in
lemma Tamp_eq {ℓ : Fin n} {K : Finset (Fin n)} {i : Fin n} (hi : i ∈ K) (a b : ℕ) :
    Tamp (jjN hmin g ℓ K) (aaN hmin g ℓ) i a b = ampSum (firedN hmin g ℓ) (ampN hmin g ℓ) i a b := by
  classical
  unfold Tamp ampSum
  refine sum_congr rfl fun u _ => ?_
  by_cases hf : FiresAt hmin g ℓ i u
  · rw [if_pos ((jjN_eq hs).2 ⟨hi, hf⟩), if_pos ((firedN_eq hs).2 hf)]
    unfold aaN; rw [if_pos ⟨i, hf⟩]
  · rw [if_neg (fun h => hf ((jjN_eq hs).1 h).2), if_neg (fun h => hf ((firedN_eq hs).1 h))]

include hs hrun h0 in
/-- **The phase of a completed reset, seen from its pattern, is a `KRun`.** -/
theorem krunN {ℓ : Fin n} {R : ℕ} (hR : R ∈ RsN hmin g T ℓ) :
    KRun (fun i j => bil (cartan B) ((g R).st.1 i) ((g R).st.1 j)) (resetPat hmin g ℓ (R - 1))
      (fun u => pairs B (g R).st.1 ((g u).st.1 ℓ)) (jjN hmin g ℓ (resetPat hmin g ℓ (R - 1))) (aaN hmin g ℓ)
      (phStart hmin g ℓ (R - 1)) R := by
  classical
  have hS := isCartanLike_cartan hs.skew
  have hd := rdN hs hrun h0 hR
  have hR1 := (mem_RsN.1 hR).1
  set K := resetPat hmin g ℓ (R - 1)
  set σ₀ := (g R).st.1
  refine ⟨fun u h1 h2 => ?_, fun u h1 h2 j hj => ?_, fun u h1 h2 hj => ?_⟩
  · unfold aaN
    split_ifs with hex
    · obtain ⟨σ, hf⟩ := hex
      rw [ampN_eq hs hf]; exact (firesAt_data hs hf).2.2.1
    · exact one_pos
  · obtain ⟨hjK, hf⟩ := (jjN_eq hs).1 hj
    have hfr := (phase_roots hs hrun h0 hR h1 h2.le hjK).1
    obtain ⟨-, -, -, -, hupd, -⟩ := firesAt_data hs hf
    have haa : aaN hmin g ℓ u = pr (g u).st ℓ j := by
      unfold aaN; rw [if_pos ⟨j, hf⟩, ampN_eq hs hf]
    refine ⟨hjK, ?_, ?_⟩
    · rw [haa]; unfold pairs pr; rw [hfr]
    · funext i
      unfold pairs UGCharge.fire
      rw [hupd, bil_sub_smul_left, hfr]
      unfold pr; rw [hfr, bil_comm hS (σ₀ j) (σ₀ i)]; ring
  · by_cases hex : ∃ σ, FiresAt hmin g ℓ σ u
    · obtain ⟨τ, hf⟩ := hex
      have hτK : τ ∉ K := fun h => by rw [(jjN_eq hs).2 ⟨h, hf⟩] at hj; exact absurd hj (by simp)
      obtain ⟨hfrl, hτl, -, -, hupd, -⟩ := firesAt_data hs hf
      refine ⟨fun i => bil (cartan B) ((g u).st.1 τ) (σ₀ i), fun i hi => ?_, ?_⟩
      · obtain ⟨e, hlow⟩ := phase_roots hs hrun h0 hR h1 h2.le hi
        change bil (cartan B) ((g u).st.1 τ) ((g R).st.1 i) ≤ 0
        rw [← e]
        exact clean_obtuse hs _ hfrl.2.1 (mem_low.1 hτl) hlow (fun h => hτK (h ▸ hi))
      · funext i
        unfold aaN; rw [if_pos ⟨τ, hf⟩, ampN_eq hs hf]
        unfold pairs
        rw [hupd, bil_sub_smul_left]
        simp
    · refine ⟨0, fun i _ => le_rfl, ?_⟩
      obtain ⟨⟨k, σ, hf⟩, -⟩ := hd.calm u h1 (by omega)
      have hk : k = .round := by
        by_contra hk; exact hex ⟨σ, k, hk, hf⟩
      subst hk
      funext i
      simp [fold_round hf]

open Classical in
/-- **The budget data of `ℓ`.** -/
noncomputable def budN (ℓ : Fin n) :
    BudData (coreN hs hrun hH0 hn) ℓ (resetsN hs hrun h0 hH0 hn ℓ) (segN hs hrun h0 hH0 hn ℓ) where
  Q := QN hmin g T ℓ
  Q_pos := QN_pos ℓ
  Q_mono := QN_mono hs hrun ℓ
  Q_quiet := fun t ht => QN_quiet ℓ t ht
  U := UN hmin g ℓ
  U_end := fun R hR j hj hmax => by
    change j ∈ resetPat hmin g ℓ (R - 1) at hj
    change R ∈ RsN hmin g T ℓ at hR
    have hd := rdN hs hrun h0 hR
    have hP' := patOK_congr (G' := fun i j => bil (cartan B) ((g R).st.1 i) ((g R).st.1 j))
      (fun i hi j hj => by simp [gK, hi, hj, pr]) (patOK_R hs hrun h0 hR)
    have hfire : ∀ i ∈ resetPat hmin g ℓ (R - 1), ∃ t, phStart hmin g ℓ (R - 1) ≤ t ∧ t < R ∧
        jjN hmin g ℓ (resetPat hmin g ℓ (R - 1)) t = some i := by
      intro i hi
      obtain ⟨x, h1, h2, hf⟩ := (segN hs hrun h0 hH0 hn ℓ).pat_fired R hR i hi
      exact ⟨x, h1, h2, (jjN_eq hs).2 ⟨hi, (firedN_eq hs).1 hf⟩⟩
    have key := UK_end_le hP' (krunN hs hrun h0 hR) hfire hj (fun i hi => by
      rw [Tamp_eq hs hi, Tamp_eq hs hj]; exact hmax i hi)
    rw [Tamp_eq hs hj] at key
    show (UK _ : ℝ) ≤ 9240 * (ampSum (firedN hmin g ℓ) (ampN hmin g ℓ) j (phStart hmin g ℓ (R - 1)) R : ℝ)
    exact_mod_cast key
  U_step := fun R hR j hj t hRt htT hv => by
    change j ∈ resetPat hmin g ℓ (R - 1) at hj
    change R ∈ RsN hmin g T ℓ at hR
    have hS := isCartanLike_cartan hs.skew
    have hPat := patOK_R hs hrun h0 hR
    have hRt' := patRoots_R (g := g) (hmin := hmin) ℓ R
    have hK := (rdN hs hrun h0 hR).patt.2.2.1
    have hfixt : ∀ k ∈ (resetPat hmin g ℓ (R - 1)), (g t).st.1 k = (g R).st.1 k := fun k hk => by
      rw [roots_R hs hrun h0 hR hk]; exact (hv k hk).1
    have hfixt1 : ∀ k ∈ (resetPat hmin g ℓ (R - 1)), (g (t + 1)).st.1 k = (g R).st.1 k := fun k hk => by
      rw [roots_R hs hrun h0 hR hk]; exact (hv k hk).2.1
    have hlowt : ∀ k ∈ (resetPat hmin g ℓ (R - 1)), bin hmin (g t).st k < bin hmin (g t).st ℓ := fun k hk => (hv k hk).2.2.1
    have hU0 : (4621 : ℝ) ≤ UN hmin g ℓ R t := by
      have htall : ∀ k ∈ (resetPat hmin g ℓ (R - 1)), ev φ ((g R).st.1 k) ≤ ev φ ((g t).st.1 ℓ) := fun k hk => by
        rw [← hfixt k hk]; exact (bin_lt_ht hs _ (hlowt k hk)).le
      unfold UN
      exact_mod_cast UK_ge_wired hs.skew hs.w hs.pos hPat hRt' hK ((g t).st.2.pos ℓ) htall
        (p := pairs B (g R).st.1 ((g t).st.1 ℓ)) fun k _ => rfl
    refine disc_step (QN_pos ℓ t) (cN_ge hs hrun ℓ t) ?_ (by show _ * _ = _; ring)
    by_cases hEx : t ∈ ExN hmin g T ℓ
    · -- a Euclidean step on `ℓ`: no firing, discount `2 h/h'`
      have hnf : ¬ ∃ σ, FiresAt hmin g ℓ σ t := by
        rintro ⟨σ, k, hk, hf⟩; exact (mem_filter.1 hEx).2.2 ⟨k, σ, hf⟩
      have ha : (if (segN hs hrun h0 hH0 hn ℓ).fired t = some j then
          ((segN hs hrun h0 hH0 hn ℓ).amp t : ℝ) else 0) = 0 := by
        rw [if_neg]; intro h; exact hnf ⟨j, (firedN_eq hs).1 h⟩
      rw [ha, add_zero]
      obtain ⟨i', j', hmv, hℓ, hob⟩ := ExN_cases hs hrun hEx
      have := UK_move hs (c := g t) (c' := g (t + 1)) hmv hℓ hob hPat hRt' hK hfixt hlowt
      unfold cN; rw [if_pos hEx]
      exact this
    · unfold cN; rw [if_neg hEx, one_mul]
      by_cases hch : (g (t + 1)).st.1 ℓ = (g t).st.1 ℓ
      · have ha : (if (segN hs hrun h0 hH0 hn ℓ).fired t = some j then
            ((segN hs hrun h0 hH0 hn ℓ).amp t : ℝ) else 0) = 0 := by
          rw [if_neg]; intro h; exact fires_change hs ((firedN_eq hs).1 h) hch
        rw [ha, add_zero]
        unfold UN; rw [hch]
      · obtain ⟨σ, hf⟩ := fires_of_change hs htT hEx hch
        obtain ⟨hfrl, hσl, hp, -, hupd, -⟩ := firesAt_data hs hf
        have hamp : (segN hs hrun h0 hH0 hn ℓ).amp t = pr (g t).st ℓ σ := ampN_eq hs hf
        have hlin : PK (resetPat hmin g ℓ (R - 1)) (vK (g R).st (resetPat hmin g ℓ (R - 1))) (pairs B (g R).st.1 ((g (t + 1)).st.1 ℓ)) =
            PK (resetPat hmin g ℓ (R - 1)) (vK (g R).st (resetPat hmin g ℓ (R - 1))) (pairs B (g R).st.1 ((g t).st.1 ℓ)) - pr (g t).st ℓ σ * PK (resetPat hmin g ℓ (R - 1)) (vK (g R).st (resetPat hmin g ℓ (R - 1))) (pairs B (g R).st.1 ((g t).st.1 σ)) := by
          rw [hupd, PK_sub_smul]
        by_cases hσK : σ ∈ (resetPat hmin g ℓ (R - 1))
        · have hPσ := PK_member hS hPat hRt' hσK
          rw [← hfixt σ hσK] at hPσ
          have hU : UK (PK (resetPat hmin g ℓ (R - 1)) (vK (g R).st (resetPat hmin g ℓ (R - 1))) (pairs B (g R).st.1 ((g (t + 1)).st.1 ℓ))) + pr (g t).st ℓ σ ≤
              UK (PK (resetPat hmin g ℓ (R - 1)) (vK (g R).st (resetPat hmin g ℓ (R - 1))) (pairs B (g R).st.1 ((g t).st.1 ℓ))) := by
            unfold UK; rw [hlin]; nlinarith
          have ha : (if (segN hs hrun h0 hH0 hn ℓ).fired t = some j then
              ((segN hs hrun h0 hH0 hn ℓ).amp t : ℝ) else 0) ≤ (pr (g t).st ℓ σ : ℝ) := by
            split_ifs
            · rw [hamp]
            · exact_mod_cast hp.le
          have : (UN hmin g ℓ R (t + 1)) + (pr (g t).st ℓ σ : ℝ) ≤ UN hmin g ℓ R t := by
            unfold UN; exact_mod_cast hU
          linarith
        · have hPσ : PK (resetPat hmin g ℓ (R - 1)) (vK (g R).st (resetPat hmin g ℓ (R - 1))) (pairs B (g R).st.1 ((g t).st.1 σ)) ≤ 0 := by
            refine PK_obtuse hPat fun k hk => ?_
            rw [← hfixt k hk]
            exact clean_obtuse hs _ hfrl.2.1 (mem_low.1 hσl) (hlowt k hk) (fun h => hσK (h ▸ hk))
          have ha : (if (segN hs hrun h0 hH0 hn ℓ).fired t = some j then
              ((segN hs hrun h0 hH0 hn ℓ).amp t : ℝ) else 0) = 0 := by
            rw [if_neg]; intro h
            have := (firedN_eq hs).1 h
            rw [firesAt_unique hs hf this] at hσK; exact hσK hj
          rw [ha, add_zero]
          have hU : UK (PK (resetPat hmin g ℓ (R - 1)) (vK (g R).st (resetPat hmin g ℓ (R - 1))) (pairs B (g R).st.1 ((g (t + 1)).st.1 ℓ))) ≤ UK (PK (resetPat hmin g ℓ (R - 1)) (vK (g R).st (resetPat hmin g ℓ (R - 1))) (pairs B (g R).st.1 ((g t).st.1 ℓ))) := by
            unfold UK; rw [hlin]; nlinarith
          unfold UN; exact_mod_cast hU
  U_nonneg := fun R hR t hRt htT hv => by
    change R ∈ RsN hmin g T ℓ at hR
    set K := resetPat hmin g ℓ (R - 1)
    have hPat := patOK_R hs hrun h0 hR
    have hK := (rdN hs hrun h0 hR).patt.2.2.1
    have htall : ∀ k ∈ K, ev φ ((g R).st.1 k) ≤ ev φ ((g t).st.1 ℓ) := fun k hk => by
      have e : (g t).st.1 k = (g (phStart hmin g ℓ (R - 1))).st.1 k := (hv k hk).1
      have hb : bin hmin (g t).st k < bin hmin (g t).st ℓ := (hv k hk).2
      rw [roots_R hs hrun h0 hR hk, ← e]; exact (bin_lt_ht hs _ hb).le
    have := UK_ge_wired hs.skew hs.w hs.pos hPat (patRoots_R ℓ R) hK ((g t).st.2.pos ℓ) htall
      (p := pairs B (g R).st.1 ((g t).st.1 ℓ)) fun k _ => rfl
    unfold UN
    have h' : (4621 : ℝ) ≤ (UK (PK (resetPat hmin g ℓ (R - 1)) (vK (g R).st (resetPat hmin g ℓ (R - 1)))
        (pairs B (g R).st.1 ((g t).st.1 ℓ))) : ℝ) := by exact_mod_cast this
    linarith

lemma budN_Q (ℓ : Fin n) : (budN hs hrun h0 hH0 hn ℓ).Q = QN hmin g T ℓ := rfl

include hs hrun in
/-- **The summed discounts**: `Σ_ℓ log₂(Q_ℓ(T)/Q_ℓ(0)) ≤ 2·#non-calm + nX`. -/
theorem sum_logQ :
    ∑ ℓ, (Real.logb 2 (QN hmin g T ℓ T) - Real.logb 2 (QN hmin g T ℓ 0)) ≤
      2 * ((NCN hmin g T).card : ℝ) + n * (coreN hs hrun hH0 hn).X := by
  classical
  set C := coreN hs hrun hH0 hn
  have hpos : ∀ ℓ, Real.logb 2 (QN hmin g T ℓ T) - Real.logb 2 (QN hmin g T ℓ 0) ≤
      ((ExN hmin g T ℓ).card : ℝ) + (C.fpos ℓ 0 - C.fpos ℓ T) := by
    intro ℓ
    have h0' : Real.logb 2 (QN hmin g T ℓ 0) = 0 := by simp [QN]
    rw [h0', sub_zero, logb_QN]
    have hstep : ∀ x ∈ range T, Real.logb 2 (cN hmin g T ℓ x) ≤
        (if x ∈ ExN hmin g T ℓ then (1 : ℝ) else 0) + (C.fpos ℓ x - C.fpos ℓ (x + 1)) := by
      intro x hx
      have hxT := mem_range.1 hx
      have e := C.fpos_sub (t := x) (t' := x + 1) (show x + 1 ≤ C.T from hxT) (Nat.le_succ x) ℓ
      unfold cN
      split_ifs with h
      · rw [Real.logb_mul two_ne_zero (div_pos (Lin28.ev_pos _ _) (Lin28.ev_pos _ _)).ne',
          Real.logb_self_eq_one one_lt_two, e]
        exact le_rfl
      · simp only [Real.logb_one, zero_add]
        linarith [C.fpos_anti ℓ x]
    refine (sum_le_sum hstep).trans (le_of_eq ?_)
    rw [sum_add_distrib, Finset.sum_boole, sum_range_telescope (C.fpos ℓ) T]
    have hf : (range T).filter (fun x => x ∈ ExN hmin g T ℓ) = ExN hmin g T ℓ := by
      ext x; simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨-, h⟩; exact h
      · intro h; exact ⟨(mem_range.1 (mem_filter.1 h).1), h⟩
    rw [hf]
  calc ∑ ℓ, (Real.logb 2 (QN hmin g T ℓ T) - Real.logb 2 (QN hmin g T ℓ 0))
      ≤ ∑ ℓ, (((ExN hmin g T ℓ).card : ℝ) + (C.fpos ℓ 0 - C.fpos ℓ T)) := sum_le_sum fun ℓ _ => hpos ℓ
    _ = ((∑ ℓ, (ExN hmin g T ℓ).card : ℕ) : ℝ) + (C.L 0 - C.L C.T) := by
        rw [sum_add_distrib, show (∑ ℓ, (C.fpos ℓ 0 - C.fpos ℓ T)) = C.L 0 - C.L C.T from C.sum_fpos]
        push_cast; rfl
    _ ≤ 2 * ((NCN hmin g T).card : ℝ) + n * C.X := by
        have h1 : ((∑ ℓ, (ExN hmin g T ℓ).card : ℕ) : ℝ) ≤ 2 * ((NCN hmin g T).card : ℝ) := by
          exact_mod_cast sum_ExN_le hs hrun
        have h2 := C.L_zero_le
        have h3 := C.L_nonneg le_rfl
        simp only [Fintype.card_fin] at h2
        linarith

end Bud

end QuiverMutation.LinN
