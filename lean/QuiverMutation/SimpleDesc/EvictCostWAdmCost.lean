import QuiverMutation.SimpleDesc.EvictCostWAdm

/-!
# LEVB3 costs: steps 4–5 with the refined oracle, operation counts

* `sortCW_cost`: step 5 costs at most `40n + 10 + 3K(n + 1) + K(⌊log₂ n⌋ + 1)·inc` (`inc` the incidence of the
  step: `|C|` for a large continuing fold, else `0`), plus `XS` when the step **ends the call**: an oracle failure,
  a failed check of a fold, or the worklist replay (a continuing replay ended where it started: `rp_cont`,
  `rp_eq_corr`). The oracle's `O(m)` bounds need the situation of Lemma 6.5 (the entrant `x` was just fired from
  `W₀`, every other label of `A'` was nonpositive at `W₀`).
* `admCW_cost`: steps 4–5.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

/-- Extra cost of a step 5 that ends the call: the oracle on a large block, the list `toL C` and the replay. -/
def XS (O : Orc) (n : ℕ) : ℕ := O.K * (n * (Nat.log 2 n + 1) + 1) + 161 * n ^ 2 + 3 * n + 3

lemma chk_cont_hcheck {c : Ctx n} {W W' : Vec n} (h : c.chk W = .cont W') : hcheck c.H (c.ht W) = .cont := by
  unfold Ctx.chk at h
  rcases hh : hcheck c.H (c.ht W) with _ | ε | _ <;> rw [hh] at h <;> simp_all

section Cost

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hFr : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hcp : choosePair c.E c.h = some (x₀, c.y))
include hU hFr hcp

/-- **Step 5, cost.** -/
theorem sortCW_cost (O : Orc) {F : EvFuel} (hF : 4 * n ^ 2 < F.pd ∧ 96 * n ^ 2 < F.corr)
    {A' : Finset (Fin n)} {x : Fin n} (hx : x ∈ A') {b g W1 : Vec n} (hgi : GI c A' b)
    (hg : ∀ l ∈ A', g l = gb c.G b l) {hY1 : ℤ} (hhY : hY1 = c.ht W1) {D3 : Dat n} (hD : DI c W1 A' D3)
    {W₀ : Vec n} (hW0 : W1 = c.fire W₀ x) (hx0 : 0 < c.p W₀ x) (hle0 : ∀ l ∈ A', l ≠ x → c.p W₀ l ≤ 0) :
    (sortCW O c F A' x b g W1 hY1 D3).cost ≤ 40 * n + 10 + 3 * (O.K * (n + 1)) +
      O.K * (Nat.log 2 n + 1) * (sortCW O c F A' x b g W1 hY1 D3).val.2 +
      tailCost (poCont (sortCW O c F A' x b g W1 hY1 D3).val.1) (XS O n) := by
  have hc := ctxOK_of_frame hU hFr hcp
  have hpsd := psd_of_GI hc hgi
  have hAS := hgi.ok.inS
  have hlen4 : ∀ u ∈ A', D3.len u ≤ 4 := fun u hu => by
    rw [len_eq_card hD.pk u]; exact deg_le_four hc hAS hpsd hu
  obtain ⟨hb1, hb2, hb3⟩ := bfs_comp hD.pk hx
  set C := Phase.comp c.G A' x with hC
  have hCA : C ⊆ A' := Phase.comp_subset c.G A' hx
  have hxC : x ∈ C := Phase.self_mem_comp c.G A' x
  have hCn : C.card ≤ n := (card_le_univ _).trans (by simp)
  have hpv : ∀ j ∈ C, pvC c A' C D3 j = c.p W1 j := fun j hj => by
    simp only [pvC, if_pos hj]; exact pval_eq hD j
  have hnbr : ∀ j ∈ C, ∀ l, l ∈ D3.rl j ↔ (l ∈ C ∧ l ≠ j ∧ c.G j l ≠ 0) := fun j hj l => by
    rw [mem_rl hD.pk]
    constructor
    · rintro ⟨hlA, hlj, hG⟩
      exact ⟨Phase.comp_closed c.G A' hj hlA (by rwa [c.gsym]), hlj, hG⟩
    · rintro ⟨hlC, hlj, hG⟩; exact ⟨hCA hlC, hlj, hG⟩
  set r := (bfs D3 (2 * n + 1) [x] {x} [x]).val with hr
  have hr1 : r.1 = C := hb1
  have hB : EvictSort5.BlkOK c C W1 r.2 D3.rl (pvC c A' C D3) :=
    ⟨hb2, fun l => by rw [← List.mem_toFinset, hb3], hnbr, fun j _ => rl_nodup hD.pk j, hpv⟩
  have hle0C : ∀ l ∈ C, l ≠ x → c.p W₀ l ≤ 0 := fun l hl hlx => hle0 l (hCA hl) hlx
  -- the oracle's bounds
  have hK1 : ∀ F' hY', (O.sort c F' C b W1 r.2 D3.rl (pvC c A' C D3) hY').cost ≤
      O.K * (n * (Nat.log 2 n + 1) + 1) := fun F' hY' =>
    (O.sort_cost hc hgi hx hB F' hY').trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (log_mono_mul hCn) 1))
  have hKm : O.K * (C.card + 1) ≤ O.K * (n + 1) := Nat.mul_le_mul_left _ (by omega)
  -- the BFS and the pairings
  have hbfs := bfs_cost D3 (fun u => rl_nodup hD.pk u) (2 * n + 1) [x] {x} [x]
  rw [← hr, hr1] at hbfs
  have hsumC : ∀ f : Fin n → ℕ, (∀ u ∈ C, f u ≤ 13) → ∑ u ∈ C, f u ≤ 13 * n := fun f hf => by
    calc ∑ u ∈ C, f u ≤ ∑ _u ∈ C, 13 := Finset.sum_le_sum hf
      _ = 13 * C.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 13 * n := by omega
  have hbfs' : (bfs D3 (2 * n + 1) [x] {x} [x]).cost ≤ 13 * n := by
    refine hbfs.trans ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [Finset.sdiff_singleton_eq_erase, Finset.add_sum_erase C (fun u => 2 * D3.len u + 2) hxC]
    exact hsumC _ (fun u hu => by have := hlen4 u (hCA hu); omega)
  have hpvc : (r.2.map fun j => 2 * D3.len j + 5).sum ≤ 13 * n := by
    rw [← List.sum_toFinset _ hb2, hb3]
    exact hsumC _ (fun u hu => by have := hlen4 u (hCA hu); omega)
  have hlenr : r.2.length = C.card := by rw [← List.toFinset_card_of_nodup hb2, hb3]
  have hlev := levL_eq hb2 hb3 b W1 (pval c A' D3) (fun l _ => pval_eq hD l)
  simp only [sortCW, cost_bind, cost_tick, val_bind, val_tick, ← hr, hr1]
  rw [hlev]
  simp only [show (fun j => if j ∈ C then pval c A' D3 j else 0) = pvC c A' C D3 from rfl]
  generalize hcs : (O.sort c F C b W1 r.2 D3.rl (pvC c A' C D3) hY1) = os
  have hK1' : os.cost ≤ O.K * (n * (Nat.log 2 n + 1) + 1) := by rw [← hcs]; exact hK1 F hY1
  have hXS : O.K * (n * (Nat.log 2 n + 1) + 1) + 161 * n ^ 2 + 3 * n + 3 = XS O n := rfl
  by_cases h1 : ∀ l ∈ C, g l = 0
  · have h1' : ∀ l ∈ C, gb c.G b l = 0 := fun l hl => by rw [← hg l (hCA hl)]; exact h1 l hl
    rw [if_pos h1]
    by_cases h2 : ∀ l ∈ C, pval c A' D3 l ≤ 0
    · rw [if_pos h2]
      simp only [cost_pure, val_pure, poCont, tailCost, if_true]
      omega
    rw [if_neg h2]
    have h2' : ¬ ∀ l ∈ C, c.p W1 l ≤ 0 := fun h => h2 fun l hl => by rw [pval_eq hD]; exact h l hl
    simp only [cost_bind, val_bind]
    by_cases h3 : 0 < c.lev C (Ctx.marks C b) W1
    · rcases ho : os.val with _ | W2
      · simp only [cost_pure, val_pure, poCont, tailCost, Bool.false_eq_true, if_false]
        omega
      · simp only [cost_bind, cost_tick, val_bind, val_tick]
        rcases hh : hcheck c.H (c.ht W2) with _ | ε | _
        · simp only [cost_bind, cost_tick, cost_pure, val_bind, val_tick, val_pure, if_pos h3]
          have hlc : (O.large c C b W1 r.2 D3.rl (pvC c A' C D3)).cost ≤
              O.K * (C.card + 1) := O.large_cost hc hgi hx hB h1'
          rw [O.large_val hc hgi hx hB h1', ← hC]
          simp only [poCont, tailCost, if_true, add_zero]
          by_cases h4 : IsLarge c C (Ctx.marks C b) W1
          · simp only [h4, decide_true, if_true]
            have hos : os.cost ≤ O.K * (C.card * (Nat.log 2 C.card + 1) + 1) := by
              rw [← hcs]; exact O.sort_cost hc hgi hx hB F hY1
            have hlog : C.card * (Nat.log 2 C.card + 1) ≤ (Nat.log 2 n + 1) * C.card := by
              rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.log_mono_right hCn) 1)
            have : O.K * (C.card * (Nat.log 2 C.card + 1) + 1) ≤ O.K * (Nat.log 2 n + 1) * C.card + O.K := by
              rw [mul_add, mul_one, mul_assoc]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hlog) _
            have hK0 : O.K ≤ O.K * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
            rw [hlenr]
            omega
          · simp only [h4, decide_false, Bool.false_eq_true, if_false, mul_zero, add_zero]
            have hos : os.cost ≤ O.K * (C.card + 1) := by
              rw [← hcs]
              exact O.sort_cost_small hc hgi hx hB h4 hW0 hx0 hle0C F hY1
            omega
        all_goals
          simp only [cost_pure, val_pure, poCont, tailCost, Bool.false_eq_true, if_false, mul_zero, add_zero]
          omega
    · have hos : os.cost ≤ O.K * (C.card + 1) := by
        rw [← hcs]; exact O.sort_cost_lev hc hgi hx hB h1' h3 F hY1
      rcases ho : os.val with _ | W2
      · simp only [cost_pure, val_pure, poCont, tailCost, Bool.false_eq_true, if_false]
        omega
      · simp only [cost_bind, cost_tick, val_bind, val_tick]
        rcases hh : hcheck c.H (c.ht W2) with _ | ε | _
        · simp only [cost_bind, cost_tick, cost_pure, val_bind, val_tick, val_pure, if_neg h3, poCont, tailCost,
            if_true, mul_zero, add_zero]
          omega
        all_goals
          simp only [cost_pure, val_pure, poCont, tailCost, Bool.false_eq_true, if_false, mul_zero, add_zero]
          omega
  · rw [if_neg h1]
    have h1' : ¬ ∀ l ∈ C, gb c.G b l = 0 := fun h => h1 fun l hl => by rw [hg l (hCA hl)]; exact h l hl
    simp only [cost_bind, val_bind]
    have hos : os.cost ≤ O.K * (C.card + 1) := by
      rw [← hcs]; exact O.sort_cost_pd hc hgi hx hB h1' hW0 hx0 hle0C F hY1
    have hval : os.val = EvictSort5.bulkJ c F C b W1 := by
      rw [← hcs]; exact O.sort_val hU hFr hcp hgi hx hB hhY hF
    have hbk : EvictSort5.bulkJ c F C b W1 = c.corrLoop C F.pd W1 := by
      unfold EvictSort5.bulkJ; rw [if_neg h1']
    rcases ho : os.val with _ | W2
    · simp only [cost_pure, val_pure, poCont, tailCost, Bool.false_eq_true, if_false, mul_zero, add_zero]
      omega
    · simp only [cost_bind, cost_tick, val_bind, val_tick]
      rcases hh : hcheck c.H (c.ht W2) with _ | ε | _
      · simp only [cost_pure, val_pure, poCont, tailCost, if_true, mul_zero, add_zero]
        omega
      all_goals
        simp only [cost_bind, cost_tick, cost_pure, val_bind, val_tick, val_pure, mul_zero, add_zero]
        have hnb : ∀ l ∈ C, (D3.rl l).insertionSort (· ≤ ·) = nbL c C l := fun l hl =>
          isort_nbL (rl_nodup hD.pk l) (hnbr l hl)
        have hnb4 : ∀ l ∈ C, ((D3.rl l).insertionSort (· ≤ ·)).length ≤ 4 := fun l hl => by
          rw [List.length_insertionSort, rl_length]; exact hlen4 l (hCA hl)
        have hrv := repC_val hnb (n * F.pd) W1 (pvC c A' C D3) hY1 (toL C) hpv hhY
        have htoL : (toL C).length ≤ n := by rw [toL_length]; exact hCn
        have hcl : c.corrLoop C F.pd W1 = some W2 := by rw [← hbk, ← hval, ho]
        by_cases hcont : poCont (repC c C (fun l => (D3.rl l).insertionSort (· ≤ ·)) (n * F.pd) W1
            (pvC c A' C D3) hY1 (toL C)).val = true
        · -- a continuing replay ended where it started
          rw [tailCost, if_pos hcont]
          obtain ⟨W'', hW''⟩ : ∃ W'', (repC c C (fun l => (D3.rl l).insertionSort (· ≤ ·)) (n * F.pd) W1
              (pvC c A' C D3) hY1 (toL C)).val = .cont W'' := by
            revert hcont
            rcases (repC c C (fun l => (D3.rl l).insertionSort (· ≤ ·)) (n * F.pd) W1 (pvC c A' C D3) hY1
              (toL C)).val with W'' | _ | _ | _ | _ <;> simp [poCont]
          rw [hrv] at hW''
          have hrp : RP c C W1 (.cont W'') := by
            have := pdRepW_ok.play c C F.pd W1
            simp only [pdRepW] at this
            rwa [hW''] at this
          obtain ⟨hset, hW1 | hck⟩ := rp_cont hrp W'' rfl
          · subst hW1
            have hle : ∀ u ∈ C, c.p W'' u ≤ 0 := hset (fun l _ => hc.diag l)
            have := repC_cost_settled (fun l => (D3.rl l).insertionSort (· ≤ ·)) hpv hle (n * F.pd) hY1 (toL C)
            omega
          · exfalso
            have hCS : ∀ l ∈ C, c.inS l := fun l hl => hAS l (hCA hl)
            have heq := rp_eq_corr hc hCS (pd_of_GI hc hgi hx h1') (comp_cutConn' c.gsym hx) hrp hcl
            subst heq
            rw [chk_cont_hcheck hck] at hh
            cases hh
        · rw [tailCost, if_neg hcont]
          have hCS : ∀ l ∈ C, c.inS l := fun l hl => hAS l (hCA hl)
          have hpl := playLt_pd (hc.gcmJ hCS) (pd_of_GI hc hgi hx h1') W1
          have hrc := repC_cost hnb hnb4 (n * F.pd) W1 (pvC c A' C D3) hY1 (toL C) _ hpv hpl
          have hsq : 40 * (4 * C.card ^ 2) ≤ 160 * n ^ 2 := by
            have := Nat.pow_le_pow_left hCn 2; omega
          omega

/-- The tail of an admission (after the height check of the firing), cost. -/
theorem admTailW_cost (O : Orc) {F : EvFuel} (hF : 4 * n ^ 2 < F.pd ∧ 96 * n ^ 2 < F.corr) {s : St n}
    {snap srv : Finset (Fin n)} {x : Fin n} {A : Finset (Fin n)} (hxA : x ∉ A) {b g : Vec n}
    (hgi : GI c (insert x A) b) (hg : ∀ l ∈ insert x A, g l = gb c.G b l) {D1 : Dat n} (hD : DI c s.W A D1)
    {hY : ℤ} (hhY : hY = c.ht s.W) (hxp : 0 < c.p s.W x) (hAle : ∀ l ∈ A, c.p s.W l ≤ 0) (v : HC) :
    (admTailW O c F s snap srv x A b g D1 hY v).cost ≤ 42 * n + 12 + 3 * (O.K * (n + 1)) +
      O.K * (Nat.log 2 n + 1) * (admTailW O c F s snap srv x A b g D1 hY v).val.2.2.2 +
      tailCost (srNext (admTailW O c F s snap srv x A b g D1 hY v).val.1) (XS O n) := by
  have hD2 := hD.ins hxA
  have hht : c.ht (s.W + pval c (insert x A) (D1.ins c x) x • ev x) =
      hY - pval c (insert x A) (D1.ins c x) x * c.h x := by rw [ht_fire, hhY]
  have ha : pval c (insert x A) (D1.ins c x) x = c.p s.W x := pval_eq hD2 x
  have hfire : s.W + pval c (insert x A) (D1.ins c x) x • ev x = c.fire s.W x := by rw [ha]; rfl
  have hle : ∀ l ∈ insert x A, l ≠ x → c.p s.W l ≤ 0 := fun l hl hlx =>
    hAle l ((mem_insert.1 hl).resolve_left hlx)
  cases v with
  | stop ε => simp only [admTailW, cost_pure]; omega
  | rej => simp only [admTailW, cost_pure]; omega
  | cont =>
    simp only [admTailW, cost_bind, val_bind]
    set W1 := s.W + pval c (insert x A) (D1.ins c x) x • ev x with hW1
    have hD3 : DI c W1 (insert x A) ((D1.ins c x).addW s.W W1) := hD2.addW fun l hl => by
      have hlx : l ≠ x := fun e => hl (e ▸ mem_insert_self _ _)
      simp [hW1, ev, Pi.single_apply, hlx]
    have hs := sortCW_cost hU hFr hcp O hF (mem_insert_self x A) hgi hg hht.symm hD3 hfire hxp hle
    generalize (sortCW O c F (insert x A) x b g W1 (hY - pval c (insert x A) (D1.ins c x) x * c.h x)
      ((D1.ins c x).addW s.W W1)) = q at hs ⊢
    rcases q with ⟨⟨v, i⟩, k⟩
    simp only at hs ⊢
    cases v with
    | cont W' =>
      simp only [poCont, tailCost, if_true] at hs
      simp only [cost_bind, cost_tick, cost_pure, val_bind, val_pure, srNext, tailCost, if_true]
      omega
    | stop W' ε =>
      simp only [poCont, tailCost, Bool.false_eq_true, if_false] at hs
      simp only [cost_pure, val_pure, srNext, tailCost, Bool.false_eq_true, if_false]
      omega
    | reset W' A'' =>
      simp only [poCont, tailCost, Bool.false_eq_true, if_false] at hs
      simp only [cost_pure, val_pure, srNext, tailCost, Bool.false_eq_true, if_false]
      omega
    | rej =>
      simp only [poCont, tailCost, Bool.false_eq_true, if_false] at hs
      simp only [cost_pure, val_pure, srNext, tailCost, Bool.false_eq_true, if_false]
      omega
    | oof =>
      simp only [poCont, tailCost, Bool.false_eq_true, if_false] at hs
      simp only [cost_pure, val_pure, srNext, tailCost, Bool.false_eq_true, if_false]
      omega

/-- **Steps 4–5, cost** (the entrant `x` positive, the residents `A` nonpositive at `s.W`). -/
theorem admCW_cost (O : Orc) {F : EvFuel} (hF : 4 * n ^ 2 < F.pd ∧ 96 * n ^ 2 < F.corr) {s : St n}
    {snap srv : Finset (Fin n)} {x : Fin n} {A : Finset (Fin n)} (hxA : x ∉ A) {b g : Vec n}
    (hgi : GI c (insert x A) b) (hg : ∀ l ∈ insert x A, g l = gb c.G b l) {D1 : Dat n} (hD : DI c s.W A D1)
    {hY : ℤ} (hhY : hY = c.ht s.W) (hxp : 0 < c.p s.W x) (hAle : ∀ l ∈ A, c.p s.W l ≤ 0) :
    (admCW O c F s snap srv x A b g D1 hY).cost ≤ 50 * n + 30 + 3 * (O.K * (n + 1)) +
      O.K * (Nat.log 2 n + 1) * (admCW O c F s snap srv x A b g D1 hY).val.2.2.2 +
      tailCost (srNext (admCW O c F s snap srv x A b g D1 hY).val.1) (XS O n) := by
  have hc := ctxOK_of_frame hU hFr hcp
  have hD2 := hD.ins hxA
  have hlx : (D1.ins c x).len x ≤ 4 := by
    rw [len_eq_card hD2.pk x]
    exact deg_le_four hc hgi.ok.inS (psd_of_GI hc hgi) (mem_insert_self x A)
  have ht := admTailW_cost hU hFr hcp O hF (snap := snap) (srv := srv) hxA hgi hg hD hhY hxp hAle
    (hcheck c.H (hY - pval c (insert x A) (D1.ins c x) x * c.h x))
  simp only [admCW, cost_bind, cost_tick, val_bind, val_tick]
  omega

end Cost

end QuiverMutation.SimpleDesc.Evict
