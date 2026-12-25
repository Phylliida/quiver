import QuiverMutation.SimpleDesc.EvictBitsOrcBMain

/-!
# LEVICT bit costs: the instrumented step-5 oracle records `≤ 2^(10000·bitE)` (headline)

**`mx_sortBlockC2B`**: at a step-5 call of a reachable state (the hypotheses available at the call sites of the
costed rule), every operand bound recorded by `sortBlockC2B` is `≤ 2^(10000·(size s + n²Z²))`. With
`toC_sortBlockC2B` (`EvictBitsOrcBVal.lean`), `sortBlockC2B` is the costed oracle `sortBlockC2` with operand bounds.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

variable {n : ℕ}

section Call

variable {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
  (hZ : ∀ j, |h₀ j| < 2 ^ Z) {F : EvFuel}
include hU hs hZ

variable {τ : ℕ} {c : Ctx n} (hR : ReachEv F U h₀ τ c.E c.h) {x : Fin n}
  (hc : choosePair c.E c.h = some (x, c.y)) {A : Finset (Fin n)} {b : Vec n} (hgi : GI c A b) {j : Fin n}
  (hj : j ∈ A) {W pv : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)}
  (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv) (hP : ∀ V B, StP c V B W) {hY : ℤ} (hhY : hY = c.ht W)
include hR hc hgi hj hB hP hhY

/-- **The local fold** records `≤ 2^(10000·bitE)`. -/
lemma mx_foldTLB (hFc : F.corr ≤ 96 * n ^ 2 + 1) (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0)
    (hL : 0 < c.lev (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W) :
    (foldTLB c Cl (Ctx.marks (Phase.comp c.G A j) b) pv).mx ≤ 2 ^ (10000 * bitE s n Z) := by
  obtain ⟨hmag, -, hlen, hL2, hn, -, -, -, hnL, -⟩ := call_mag hU hs hZ hR hc hgi hB hP hhY
  have hdel := delL_eq (c := c) hB.nodup hB.mem (Ctx.marks (Phase.comp c.G A j) b)
  have hd6 := nrmL_le (l := Cl) (v := Ctx.marks (Phase.comp c.G A j) b) (B := 6) fun m _ => by
    have := marks_range hgi.range (Phase.comp c.G A j) m
    rw [abs_of_nonneg this.1]; exact this.2
  have hlen' : (Cl.length : ℤ) ≤ n := by exact_mod_cast hlen
  unfold foldTLB
  simp only [BC.mx_bind, mx_btick, BC.mx_pure]
  refine max_le ?_ (max_le ?_ (max_le ?_ (Nat.zero_le _)))
  · refine opX_le_V hL2 (k := 380) (by norm_num) ?_
    have h1 : (n : ℤ) ≤ lamE s n Z := hnL
    have h2 : 7 * lamE s n Z ≤ lamE s n Z ^ 380 := by
      have h8 : (8 : ℤ) ≤ lamE s n Z ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL2 3)
      have : (8 : ℤ) * lamE s n Z ≤ lamE s n Z ^ 3 * lamE s n Z := mul_le_mul_of_nonneg_right h8 (by linarith)
      have e : lamE s n Z ^ 3 * lamE s n Z = lamE s n Z ^ 4 := by ring
      have : lamE s n Z ^ 4 ≤ lamE s n Z ^ 380 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    push_cast; nlinarith
  · exact toV hL2 (k := 2020) (by norm_num) (mx_gsolveF hU hs hZ hR hc hgi hj hB hP hhY haff _ hdel)
  · exact toV hL2 (k := 8100) (by norm_num)
      (foldLX_le hU hs hZ hR hc hgi hj hB hP hhY hFc haff hL _ hdel _ (val_gsolveBO _ _ _))

/-- **`sortBlockCXB`** records `≤ 2^(10000·bitE)`. -/
theorem mx_sortBlockCXB (hFc : F.corr ≤ 96 * n ^ 2 + 1) :
    (sortBlockCXB c F (Phase.comp c.G A j) b W Cl nb pv hY).mx ≤ 2 ^ (10000 * bitE s n Z) := by
  obtain ⟨hmag, hpvK, hlen, hL2, hn, hZ1, hK0, hKl, hnL, hK⟩ := call_mag hU hs hZ hR hc hgi hB hP hhY
  have hI : ∀ a, a ≤ c.cmag + nrmZ b + nrmL Cl pv + nrmZ W + hY.natAbs + Cl.length →
      opX a ≤ 2 ^ (10000 * bitE s n Z) := fun a ha =>
    opX_le_V hL2 (k := 380) (by norm_num) (le_trans (Nat.cast_le.2 ha) hmag)
  have hcm := n_le_cmag c
  unfold sortBlockCXB
  simp only [BC.mx_bind, mx_btick]
  refine max_le (hI _ (by omega)) ?_
  rcases Cl with _ | ⟨d₀, rest⟩
  · simp
  dsimp only
  by_cases h1 : ((d₀ :: rest).all fun l => decide (gbL c nb b l = 0)) = true
  · rw [if_pos h1]
    have haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0 :=
      of_decide_eq_true (by rw [← gbtest_eq hgi hj hB]; exact h1)
    simp only [BC.mx_bind, mx_btick]
    refine max_le (hI _ (by omega)) ?_
    by_cases h2 : ((d₀ :: rest).all fun l => decide (pv l ≤ 0)) = true
    · rw [if_pos h2]; simp
    · rw [if_neg h2]
      have hpos : ¬ ∀ l ∈ Phase.comp c.G A j, c.p W l ≤ 0 := fun hall => h2 (by
        rw [List.all_eq_true]; intro l hl
        simp only [decide_eq_true_eq]; rw [hB.pv l ((hB.mem l).1 hl)]; exact hall l ((hB.mem l).1 hl))
      simp only [BC.mx_bind, mx_btick]
      refine max_le (hI _ (by omega)) ?_
      by_cases h3 : 0 < -(((d₀ :: rest).map fun l => Ctx.marks (Phase.comp c.G A j) b l * pv l).sum)
      · rw [if_pos h3]
        have hL : 0 < c.lev (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W := by
          rw [← levL_eq hB.nodup hB.mem hB.pv]; exact h3
        simp only [BC.mx_bind]
        refine max_le (mx_affModelsB2 hU hs hZ hR hc hgi hj hB hP hhY d₀) ?_
        split
        · simp
        · simp only [BC.mx_bind, mx_btick]
          have ht : (foldTLB c (d₀ :: rest) (Ctx.marks (Phase.comp c.G A j) b) pv).val =
              c.foldT (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W := by
            rw [← BC.toC_val, toC_foldTLB, foldTLC_val hB.nodup hB.mem hB.pv]
          refine max_le (mx_foldTLB hU hs hZ hR hc hgi hj hB hP hhY hFc haff hL) (max_le ?_ ?_)
          · obtain ⟨-, -, -, -, -, -, -, -, -, hT, -⟩ :=
              evBits_fold hU hs hZ hFc hR hc (hP W ∅) hgi hj haff rfl rfl hL
            have hTn := nrmZ_le (v := (foldTLB c (d₀ :: rest) (Ctx.marks (Phase.comp c.G A j) b) pv).val)
              (fun l => by rw [ht]; exact (hT l).1)
            rw [bitV_eq] at hTn
            have ha : ((c.cmag + nrmZ W + nrmL (d₀ :: rest) pv : ℕ) : ℤ) ≤ lamE s n Z ^ 380 :=
              le_trans (Nat.cast_le.2 (by omega)) hmag
            obtain ⟨hb, -⟩ := fold_arith hL2 hnL ha (l := 0) (by positivity) hTn (cc := 0) (by positivity)
              (dd := 0) (by positivity) (S := 0) (by positivity)
            exact opX_le_V hL2 (k := 2005) (by norm_num) (by push_cast at hb ⊢; linarith)
          · exact toV hL2 (k := 8100) (by norm_num)
              (mx_corrLB_aff hU hs hZ hR hc hgi hj hB hP hhY hFc haff hL ht _ (min_le_left _ _))
      · rw [if_neg h3]
        simp only [BC.mx_bind, mx_btick, BC.mx_pure]
        exact max_le (toV hL2 (k := 8100) (by norm_num) (reflLX_le hU hs hZ hR hc hgi hj hB hP hhY hpos))
          (Nat.zero_le _)
  · rw [if_neg h1]
    have hpd : ¬ ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0 := by
      intro h; apply h1; rw [gbtest_eq hgi hj hB]; exact decide_eq_true h
    simp only [BC.mx_bind]
    refine max_le (mx_pdModelsB hU hs hZ hR hc hgi hj hB hP hhY d₀) ?_
    split
    · simp
    · exact toV hL2 (k := 8100) (by norm_num) (mx_corrLB_pd hU hs hZ hR hc hgi hj hB hP hhY hpd _)

end Call

/-- **Bits of the instrumented step-5 oracle** (`LEVICT-PROOF.md` §8.2): at a step-5 call of a reachable state
(`StP` state `W`, block data `BlkOK` of the component `C = comp G A j`), every operand bound recorded by
`sortBlockC2B` is `≤ 2^(10000·(size s + n²Z²))`. (`hn`, `hZ1`, `hc`, `hFc'`, `hFpd` are not needed.) -/
theorem mx_sortBlockC2B {s Z : ℕ} {U : Mat n} {h₀ : Vec n} {F : EvFuel} {τ : ℕ} {c : Ctx n} {x : Fin n}
    {A : Finset (Fin n)} {b : Vec n} {j : Fin n} {W pv : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)}
    {hY : ℤ} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) (hZ : ∀ j, |h₀ j| < 2 ^ Z) (_hn : 1 ≤ n)
    (_hZ1 : 1 ≤ Z) (hR : ReachEv F U h₀ τ c.E c.h) (hcp : choosePair c.E c.h = some (x, c.y)) (_hc : CtxOK c)
    (hgi : GI c A b) (hj : j ∈ A) (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv)
    (hP : ∀ (V : Vec n) (B : Finset (Fin n)), StP c V B W) (hhY : hY = c.ht W) (hFc : F.corr ≤ 96 * n ^ 2 + 1)
    (_hFc' : 96 * n ^ 2 < F.corr) (_hFpd : 4 * n ^ 2 < F.pd) :
    (sortBlockC2B c F (Phase.comp c.G A j) b W Cl nb pv hY).mx ≤ 2 ^ (10000 * bitE s n Z) := by
  have hB' := reorderL_blk hB b
  obtain ⟨hmag, -, -, hL2, -⟩ := call_mag hU hs hZ hR hcp hgi hB hP hhY
  have hcm := n_le_cmag c
  unfold sortBlockC2B
  simp only [BC.mx_bind, mx_btick]
  exact max_le (opX_le_V hL2 (k := 380) (by norm_num) (le_trans (Nat.cast_le.2 (by omega)) hmag))
    (mx_sortBlockCXB hU hs hZ hR hcp hgi hj hB' hP hhY hFc)

end QuiverMutation.SimpleDesc.EvictSort5
