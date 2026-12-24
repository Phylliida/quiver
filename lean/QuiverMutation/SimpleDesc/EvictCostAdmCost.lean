import QuiverMutation.SimpleDesc.EvictCostAdm

/-!
# LEVICT costs: steps 4–5, operation counts

* `sortC_cost`: step 5 costs at most `30n + 10 + sort5K·(n(⌊log₂ n⌋ + 1) + 1)`, plus `F.pd·(5⌈log₂ n⌉ + 23)` for the
  replay — which is paid only when the step **ends the call** (a replay that continues made no firing,
  `pdSort_cont`).
* `admC_cost`: steps 4–5 cost at most `40n + 30 + sort5K·(n(⌊log₂ n⌋ + 1) + 1)`, plus the replay term when the
  admission ends the call.
The oracle's cost theorem (`EvictSort5.sortBlockC_cost`) needs its identification hypothesis `IdOK`; it enters here
through `IdAll c` (to be discharged by LEVICT4c's lemma).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

/-- The identification hypothesis of the oracle's cost theorem, for every block of a context. -/
def IdAll (c : Ctx n) : Prop := ∀ (A : Finset (Fin n)) (b : Vec n) (j : Fin n) (W : Vec n) (Cl : List (Fin n))
    (nb : Fin n → List (Fin n)) (pv : Vec n), GI c A b → j ∈ A →
    EvictSort5.BlkOK c (Phase.comp c.G A j) W Cl nb pv → EvictSort5.IdOK c (Phase.comp c.G A j) b Cl nb pv

/-- `0` for a continuing outcome, else `X`. -/
def tailCost (b : Bool) (X : ℕ) : ℕ := if b then 0 else X

/-- A continuing step-5 outcome. -/
def poCont : PO n → Bool
  | .cont _ => true
  | _ => false

/-- A continuing selection outcome. -/
def srNext : SR n → Bool
  | .next _ => true
  | _ => false

lemma replayC_none (c : Ctx n) (nb : Fin n → List (Fin n)) (ps : Fin n → ℕ) (k : ℕ) (W pv : Vec n) (hY : ℤ)
    (t : TT n) (h : t.mn = none) : (replayC c nb ps (k + 1) W pv hY t).cost = 1 := by
  simp [replayC, h]

lemma ri_mn {c : Ctx n} {C : Finset (Fin n)} {ps : Fin n → ℕ} {W pv : Vec n} {hY : ℤ} {t : TT n}
    (hI : RI c C ps W pv hY t) :
    t.mn = (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l)) := by
  rw [TT.mn_eq t hI.wf, hI.ls, find?_map_pair, toL, find?_filter_eq']
  refine find?_congr' _ fun l _ => ?_
  by_cases hl : l ∈ C
  · simp [hl, hI.pv l hl]
  · simp [hl]

lemma log_mono_mul {m n : ℕ} (h : m ≤ n) : m * (Nat.log 2 m + 1) ≤ n * (Nat.log 2 n + 1) :=
  Nat.mul_le_mul h (Nat.add_le_add_right (Nat.log_mono_right h) 1)

section Cost

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hFr : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hcp : choosePair c.E c.h = some (x₀, c.y))
include hU hFr hcp

/-- **Step 5, cost.** -/
theorem sortC_cost (hid : IdAll c) {F : EvFuel} (hF : 4 * n ^ 2 < F.pd ∧ 96 * n ^ 2 < F.corr)
    {A' : Finset (Fin n)} {x : Fin n} (hx : x ∈ A') {b g W1 : Vec n} (hgi : GI c A' b)
    (hg : ∀ l ∈ A', g l = gb c.G b l) {hY1 : ℤ} (hhY : hY1 = c.ht W1) {D3 : Dat n} (hD : DI c W1 A' D3) :
    (sortC c F A' x b g W1 hY1 D3).cost ≤ 30 * n + 10 + EvictSort5.sort5K * (n * (Nat.log 2 n + 1) + 1) +
      tailCost (poCont (sortC c F A' x b g W1 hY1 D3).val) (F.pd * (5 * Nat.clog 2 n + 23)) := by
  have hc := ctxOK_of_frame hU hFr hcp
  have hpsd := psd_of_GI hc hgi
  have hAS := hgi.ok.inS
  have hlen : ∀ u ∈ A', D3.len u ≤ 4 := fun u hu => by
    rw [len_eq_card hD.pk u]; exact deg_le_four hc hAS hpsd hu
  obtain ⟨hb1, hb2, hb3⟩ := bfs_comp hD.pk hx
  set C := Phase.comp c.G A' x with hC
  have hCA : C ⊆ A' := Phase.comp_subset c.G A' hx
  have hxC : x ∈ C := Phase.self_mem_comp c.G A' x
  have hCn : C.card ≤ n := (card_le_univ _).trans (by simp)
  have hpv : ∀ j ∈ C, (fun j => if j ∈ C then pval c A' D3 j else 0) j = c.p W1 j := fun j hj => by
    simp only [if_pos hj]; exact pval_eq hD j
  have hnbr : ∀ j ∈ C, ∀ l, l ∈ D3.rl j ↔ (l ∈ C ∧ l ≠ j ∧ c.G j l ≠ 0) := fun j hj l => by
    rw [mem_rl hD.pk]
    constructor
    · rintro ⟨hlA, hlj, hG⟩
      exact ⟨Phase.comp_closed c.G A' hj hlA (by rwa [c.gsym]), hlj, hG⟩
    · rintro ⟨hlC, hlj, hG⟩; exact ⟨hCA hlC, hlj, hG⟩
  set r := (bfs D3 (2 * n + 1) [x] {x} [x]).val with hr
  have hr1 : r.1 = C := hb1
  have hB : EvictSort5.BlkOK c C W1 r.2 D3.rl (fun j => if j ∈ C then pval c A' D3 j else 0) :=
    ⟨hb2, fun l => by rw [← List.mem_toFinset, hb3], hnbr, fun j _ => rl_nodup hD.pk j, hpv⟩
  have horc := EvictSort5.sortBlockC_val hU hFr hcp hgi hx hB hhY hF
  have hoc := EvictSort5.sortBlockC_cost hc hgi hx hB (hid A' b x W1 _ _ _ hgi hx hB) F hY1
  have hoc' : (EvictSort5.sortBlockC c F C b W1 r.2 D3.rl (fun j => if j ∈ C then pval c A' D3 j else 0) hY1).cost
      ≤ EvictSort5.sort5K * (n * (Nat.log 2 n + 1) + 1) :=
    hoc.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (log_mono_mul hCn) 1))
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
    exact hsumC _ (fun u hu => by have := hlen u (hCA hu); omega)
  have hpvc : (r.2.map fun j => 2 * D3.len j + 5).sum ≤ 13 * n := by
    rw [← List.sum_toFinset _ hb2, hb3]
    exact hsumC _ (fun u hu => by have := hlen u (hCA hu); omega)
  have hlenr : r.2.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hb2, hb3]; exact hCn
  have hpd1 : 1 ≤ F.pd := by have := hF.1; nlinarith
  simp only [sortC, cost_bind, cost_tick, val_bind, val_tick, ← hr, hr1]
  by_cases h1 : ∀ l ∈ C, g l = 0
  · rw [if_pos h1]
    by_cases h2 : ∀ l ∈ C, pval c A' D3 l ≤ 0
    · rw [if_pos h2]; (try simp only [cost_pure, val_pure, poCont, tailCost, if_true]); nlinarith
    rw [if_neg h2]
    (try simp only [cost_bind, val_bind])
    rcases ho : (EvictSort5.sortBlockC c F C b W1 r.2 D3.rl (fun j => if j ∈ C then pval c A' D3 j else 0)
      hY1).val with _ | W2
    · (try simp only [cost_pure, val_pure, poCont, tailCost, Bool.false_eq_true, if_false]); nlinarith
    · (try simp only [cost_bind, cost_tick, cost_pure, val_bind, val_tick, val_pure])
      have : 0 ≤ tailCost (poCont (c.chk W2)) (F.pd * (5 * Nat.clog 2 n + 23)) := Nat.zero_le _
      nlinarith
  · rw [if_neg h1]
    (try simp only [cost_bind, val_bind])
    rcases ho : (EvictSort5.sortBlockC c F C b W1 r.2 D3.rl (fun j => if j ∈ C then pval c A' D3 j else 0)
      hY1).val with _ | W2
    · (try simp only [cost_pure, val_pure, poCont, tailCost, Bool.false_eq_true, if_false]); nlinarith
    · (try simp only [cost_bind, cost_tick, val_bind, val_tick])
      rcases hh : hcheck c.H (c.ht W2) with _ | ε | _
      · (try simp only [cost_pure, val_pure, poCont, tailCost, if_true]); nlinarith
      all_goals
        (try simp only [cost_bind, cost_tick, val_bind, val_tick])
        set pvC : Vec n := fun j => if j ∈ C then pval c A' D3 j else 0
        set t := build (fun u => decide (0 < pvC u)) (toL C)
        obtain ⟨bl, bw, bd⟩ := build_spec (fun u => decide (0 < pvC u)) (toL C).length (toL C) le_rfl
        have hnb : NbOK c C (fun j => if j ∈ C then D3.rl j else []) := fun j hj => by
          simp only [if_pos hj]; exact ⟨rl_nodup hD.pk j, hnbr j hj⟩
        have hRI : RI c C (fun u => (toL C).idxOf u) W1 pvC hY1 t := ⟨bw, bl, fun u _ => rfl, hpv, hhY⟩
        have hrv := replayC_val hnb F.pd W1 pvC hY1 t hRI
        have hnb4 : ∀ j, (if j ∈ C then D3.rl j else []).length ≤ 4 := fun j => by
          split_ifs with hj
          · rw [rl_length]; exact hlen j (hCA hj)
          · simp
        have htoL : (toL C).length ≤ n := by
          have := (toL_nodup C).length_le_card; simpa using this
        have hD' : t.depth ≤ Nat.clog 2 n := bd.trans (Nat.clog_mono_right 2 htoL)
        have hrc := replayC_cost c (fun j => if j ∈ C then D3.rl j else []) hnb4 (fun u => (toL C).idxOf u)
          (Nat.clog 2 n) F.pd W1 pvC hY1 t bw hD'
        by_cases hcont : poCont (replayC c (fun j => if j ∈ C then D3.rl j else []) (fun u => (toL C).idxOf u)
            F.pd W1 pvC hY1 t).val = true
        · -- a continuing replay made no firing
          rw [tailCost, if_pos hcont]
          obtain ⟨W'', hW''⟩ : ∃ W'', (replayC c (fun j => if j ∈ C then D3.rl j else [])
              (fun u => (toL C).idxOf u) F.pd W1 pvC hY1 t).val = .cont W'' := by
            revert hcont
            rcases (replayC c (fun j => if j ∈ C then D3.rl j else []) (fun u => (toL C).idxOf u) F.pd W1 pvC
              hY1 t).val with W'' | _ | _ | _ | _ <;> simp [poCont]
          rw [hrv] at hW''
          obtain ⟨k, hk⟩ : ∃ k, F.pd = k + 1 := ⟨F.pd - 1, by omega⟩
          rw [hk] at hW''
          rcases pdSort_cont c C k W1 W'' hW'' with h0 | ⟨hc1, hc2⟩
          · have hmn : t.mn = none := by rw [ri_mn hRI]; exact h0
            have := replayC_none c (fun j => if j ∈ C then D3.rl j else []) (fun u => (toL C).idxOf u) k W1 pvC
              hY1 t hmn
            rw [hk, this]; omega
          · exfalso
            have hbk : EvictSort5.bulkJ c F C b W1 = c.corrLoop C F.pd W1 := by
              unfold EvictSort5.bulkJ; rw [if_neg (fun h => h1 (fun l hl => by rw [hg l (hCA hl)]; exact h l hl))]
            have hW : W2 = W'' := by
              have := ho.symm.trans horc
              rw [hbk, hk, hc2] at this
              exact Option.some.inj this
            rw [hW, hc1] at hh
            cases hh
        · rw [tailCost, if_neg hcont]; omega

/-- The tail of an admission (after the height check of the firing), cost. -/
theorem admTail_cost (hid : IdAll c) {F : EvFuel} (hF : 4 * n ^ 2 < F.pd ∧ 96 * n ^ 2 < F.corr) {s : St n}
    {snap srv : Finset (Fin n)} {x : Fin n} {A : Finset (Fin n)} (hxA : x ∉ A) {b g : Vec n}
    (hgi : GI c (insert x A) b) (hg : ∀ l ∈ insert x A, g l = gb c.G b l) {D1 : Dat n} (hD : DI c s.W A D1)
    {hY : ℤ} (hhY : hY = c.ht s.W) (v : HC) :
    (admTail c F s snap srv x A b g D1 hY v).cost ≤ 32 * n + 12 + EvictSort5.sort5K * (n * (Nat.log 2 n + 1) + 1) +
      tailCost (srNext (admTail c F s snap srv x A b g D1 hY v).val.1) (F.pd * (5 * Nat.clog 2 n + 23)) := by
  have hD2 := hD.ins hxA
  have hht : c.ht (s.W + pval c (insert x A) (D1.ins c x) x • ev x) =
      hY - pval c (insert x A) (D1.ins c x) x * c.h x := by rw [ht_fire, hhY]
  cases v with
  | stop ε => simp only [admTail, cost_pure]; omega
  | rej => simp only [admTail, cost_pure]; omega
  | cont =>
    simp only [admTail, cost_bind, val_bind]
    set W1 := s.W + pval c (insert x A) (D1.ins c x) x • ev x with hW1
    have hD3 : DI c W1 (insert x A) ((D1.ins c x).addW s.W W1) := hD2.addW fun l hl => by
      have hlx : l ≠ x := fun e => hl (e ▸ mem_insert_self _ _)
      simp [hW1, ev, Pi.single_apply, hlx]
    have hs := sortC_cost hU hFr hcp hid hF (mem_insert_self x A) hgi hg hht.symm hD3
    generalize (sortC c F (insert x A) x b g W1 (hY - pval c (insert x A) (D1.ins c x) x * c.h x)
      ((D1.ins c x).addW s.W W1)) = q at hs ⊢
    rcases q with ⟨v, k⟩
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

/-- **Steps 4–5, cost.** -/
theorem admC_cost (hid : IdAll c) {F : EvFuel} (hF : 4 * n ^ 2 < F.pd ∧ 96 * n ^ 2 < F.corr) {s : St n}
    {snap srv : Finset (Fin n)} {x : Fin n} {A : Finset (Fin n)} (hxA : x ∉ A) {b g : Vec n}
    (hgi : GI c (insert x A) b) (hg : ∀ l ∈ insert x A, g l = gb c.G b l) {D1 : Dat n} (hD : DI c s.W A D1)
    {hY : ℤ} (hhY : hY = c.ht s.W) :
    (admC c F s snap srv x A b g D1 hY).cost ≤ 40 * n + 30 + EvictSort5.sort5K * (n * (Nat.log 2 n + 1) + 1) +
      tailCost (srNext (admC c F s snap srv x A b g D1 hY).val.1) (F.pd * (5 * Nat.clog 2 n + 23)) := by
  have hc := ctxOK_of_frame hU hFr hcp
  have hD2 := hD.ins hxA
  have hlx : (D1.ins c x).len x ≤ 4 := by
    rw [len_eq_card hD2.pk x]
    exact deg_le_four hc hgi.ok.inS (psd_of_GI hc hgi) (mem_insert_self x A)
  have ht := admTail_cost hU hFr hcp hid hF (snap := snap) (srv := srv) hxA hgi hg hD hhY
    (hcheck c.H (hY - pval c (insert x A) (D1.ins c x) x * c.h x))
  simp only [admC, cost_bind, cost_tick, val_bind, val_tick]
  omega

end Cost

end QuiverMutation.SimpleDesc.Evict
