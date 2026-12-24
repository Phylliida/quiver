import QuiverMutation.SimpleDesc.EvictCostAdmCost

/-!
# LEVICT costs: one selection step with the event and admission budgets

`selC c F Ne Na s D hY` performs one step of LEVICT3's budgeted selection loop `evLoopL`: exhaustion and the entrant
(`entC`), pruning (`pruneC`), the budget test (`Ne < #events ∨ Na < 1`: the call rejects), and steps 4–5 (`admC`).
* `selC_val`: `none` exactly when the budgets are exceeded; otherwise the outcome is `sel c F s` with the counts
  `selCnt c F s`, and a continuing step yields the data invariant for the next selection state.
* `selC_cost`: a continuing step costs at most `[block start] n(2n + 5) + 8200(n + 1)(e + 1) + K` (`e` its events,
  `K` the oracle bound); a step that ends the call (or is rejected by the budgets) at most `Xend` more.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

/-- **One budgeted selection step, costed.** -/
def selC (c : Ctx n) (F : EvFuel) (Ne Na : ℕ) (s : St n) (D : Dat n) (hY : ℤ) :
    Costed (Option (SR n) × (ℕ × ℕ) × Dat n × ℤ) := do
  let e ← entC c s D
  match e.1 with
  | none => pure (some (.stop s.W 1), (0, 0), D, hY)
  | some x => do
    let p ← pruneC c x F.prune s.A D
    match p.1 with
    | .oof => pure (some .oof, (0, 0), p.2.2, hY)
    | .ok A b evs => do
      tick 2
      if Ne < evs.length ∨ Na < 1 then pure (none, (0, 0), p.2.2, hY)
      else do
        let r ← admC c F s e.2.1 e.2.2 x A b p.2.1 p.2.2 hY
        pure (some r.1, (evs.length, 1), r.2.1, r.2.2)

lemma pruneC_it_le (c : Ctx n) (x : Fin n) : ∀ (k : ℕ) (A : Finset (Fin n)) (D : Dat n),
    pruneIt k (pruneC c x k A D).val.1 ≤ k
  | 0, _, _ => by simp [pruneC, pruneIt]
  | k + 1, A, D => by
    simp only [pruneC, val_bind]
    rcases (growT c (adjP c D x) (insert x A)).val with ⟨b, g⟩ | _ | _
    · simp [pruneIt]
    · simp only [val_bind, val_tick]
      have ih := pruneC_it_le c x k (A \ (witR c.G (adjP c D x) (n + 1) {x} (toL A)).val)
        (evictL c D (toL ((witR c.G (adjP c D x) (n + 1) {x} (toL A)).val.erase x)))
      rcases hres : (pruneC c x k (A \ (witR c.G (adjP c D x) (n + 1) {x} (toL A)).val)
        (evictL c D (toL ((witR c.G (adjP c D x) (n + 1) {x} (toL A)).val.erase x)))).val with
        ⟨⟨A', b, evs⟩ | _, g, D'⟩ <;> rw [hres] at ih <;> simp only [pruneIt, List.length_cons] at ih ⊢ <;> omega
    · simp [pruneIt]

section Spec

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hFr : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hcp : choosePair c.E c.h = some (x₀, c.y))
include hU hFr hcp

/-- **One budgeted selection step, value.** -/
theorem selC_val {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.least) (Ne Na : ℕ) {s : St n} (hI : CI U Mt c s) {D : Dat n}
    (hD : DI c s.W s.A D) (hR : D.R = s.R) {hY : ℤ} (hhY : hY = c.ht s.W) :
    ((selC c F Ne Na s D hY).val.1 = none ↔ (Ne < evN c F s ∨ Na < admN c F s)) ∧
      (∀ r, (selC c F Ne Na s D hY).val.1 = some r → r = sel c F s ∧ (selC c F Ne Na s D hY).val.2.1 = selCnt c F s) ∧
      (∀ s', (selC c F Ne Na s D hY).val.1 = some (.next s') →
        DI c s'.W s'.A (selC c F Ne Na s D hY).val.2.2.1 ∧ (selC c F Ne Na s D hY).val.2.2.1.R = s'.R ∧
        (selC c F Ne Na s D hY).val.2.2.2 = c.ht s'.W) := by
  have hc := ctxOK_of_frame hU hFr hcp
  obtain ⟨he1, he2, he3⟩ := entC_spec hc hD
  obtain ⟨hFg, hFpd, hFc, hFp⟩ := hF
  simp only [selC, val_bind]
  rcases hx : (entC c s D).val.1 with _ | x
  · -- exhausted
    have hex : ∀ j, c.inS j → c.p s.W j ≤ 0 := he2.1 hx
    have hsel : sel c F s = .stop s.W 1 := by unfold sel; rw [if_pos hex]
    have hev : evN c F s = 0 := by unfold evN; rw [if_pos hex]
    have had : admN c F s = 0 := by unfold admN; rw [if_pos hex]
    simp only [val_pure, hev, had, Nat.not_lt_zero, or_self, iff_false, reduceCtorEq, not_false_eq_true,
      true_and]
    refine ⟨fun r hr => ?_, fun s' hs' => by simp at hs'⟩
    simp only [Option.some.injEq] at hr
    exact ⟨by rw [← hr, hsel], by simp [selCnt, hev, had]⟩
  · have hxe : x = entOf c s := he3 x hx
    have hnex : ¬ ∀ j, c.inS j → c.p s.W j ≤ 0 := fun h => by
      have := he2.2 h; rw [hx] at this; cases this
    obtain ⟨hxS, hxp⟩ := entrant_spec c s.A (snapOf c s) (srvOf s) s.W hnex
    rw [← entOf, ← hxe] at hxS hxp
    have hxA : x ∉ s.A := fun h => by have := hI.sorted x h; omega
    obtain ⟨hp1, hp2⟩ := pruneC_spec hc hFg hxS (W := s.W) F.prune s.A D hxA hI.bi.inS hI.psd hD
    have hsel : sel c F s = admitStep c F s (snapOf c s) (srvOf s) x := by
      rw [hxe]; unfold sel; rw [if_neg hnex]; rfl
    have hev : evN c F s = match prune c F x F.prune s.A with | .ok _ _ evs => evs.length | .oof => 0 := by
      unfold evN; rw [if_neg hnex, ← hxe]
      generalize prune c F x F.prune s.A = P; cases P <;> rfl
    have had : admN c F s = match prune c F x F.prune s.A with | .ok _ _ _ => 1 | .oof => 0 := by
      unfold admN; rw [if_neg hnex, ← hxe]
      generalize prune c F x F.prune s.A = P; cases P <;> rfl
    rw [he1]
    simp only [val_bind]
    rcases hpr : (pruneC c x F.prune s.A D).val with ⟨⟨A, b, evs⟩ | _, g, D'⟩
    · rw [hpr] at hp1 hp2
      simp only at hp1 hp2 ⊢
      have hev' : evN c F s = evs.length := by rw [hev, ← hp1]
      have had' : admN c F s = 1 := by rw [had, ← hp1]
      obtain ⟨j1, j2, j3, j4, -, j6⟩ := hp2 A b evs rfl
      simp only [val_bind, val_tick]
      by_cases hlim : Ne < evs.length ∨ Na < 1
      · rw [if_pos hlim]
        simp only [val_pure, hev', had', hlim, iff_true, reduceCtorEq, false_imp_iff, implies_true, and_true]
        (try exact fun _ h => by simp at h)
      · rw [if_neg hlim]
        simp only [val_bind, val_pure, hev', had', hlim, iff_false, reduceCtorEq, not_false_eq_true, true_and]
        have hxA' : x ∉ A := fun h => hxA (j4 h)
        have hR' : ∀ l, D'.R l = if l ∈ A then s.R l else 0 := fun l => by rw [j6 l, hR]
        obtain ⟨a1, a2⟩ := admC_val hU hFr hcp ⟨hFpd, hFc⟩ hrep (snap := snapOf c s) (srv := srvOf s) hxA' j1 j2 j3 hR'
          hhY
        refine ⟨fun r hr => ?_, fun s' hs' => a2 s' (Option.some.inj hs')⟩
        simp only [Option.some.injEq] at hr
        refine ⟨?_, by simp [selCnt, hev', had']⟩
        rw [← hr, a1, hsel]
        unfold admitStep
        rw [← hp1]
        rfl
    · rw [hpr] at hp1
      simp only at hp1 ⊢
      have hev' : evN c F s = 0 := by rw [hev, ← hp1]
      have had' : admN c F s = 0 := by rw [had, ← hp1]
      simp only [val_pure, hev', had', Nat.not_lt_zero, or_self, iff_false, reduceCtorEq, not_false_eq_true,
        true_and]
      refine ⟨fun r hr => ?_, fun s' hs' => by simp at hs'⟩
      simp only [Option.some.injEq] at hr
      refine ⟨?_, by simp [selCnt, hev', had']⟩
      rw [← hr, hsel]; unfold admitStep; rw [← hp1]

end Spec

/-- A continuing budgeted step. -/
def selNext : Option (SR n) → Bool
  | some (.next _) => true
  | _ => false

/-- Extra cost of a step that ends the call: exhaustion, a pruning without fuel, a budget rejection (all events of the
step), the replay. -/
def Xend (n : ℕ) (F : EvFuel) : ℕ :=
  8000 * (n + 1) * (F.prune + 1) + n * (5 * n + 8) + F.pd * (5 * Nat.clog 2 n + 23) + 100 * (n + 1)

section Cost

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hFr : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hcp : choosePair c.E c.h = some (x₀, c.y))
include hU hFr hcp

/-- **One budgeted selection step, cost.** -/
theorem selC_cost (hid : IdAll c) {F : EvFuel} (hF : AdmGood F n) (Ne Na : ℕ) {s : St n} (hI : CI U Mt c s)
    {D : Dat n} (hD : DI c s.W s.A D) (hR : D.R = s.R) {hY : ℤ} (hhY : hY = c.ht s.W) :
    (selC c F Ne Na s D hY).cost ≤ (if s.k % n = 0 then n * (2 * n + 5) else 0) +
      8200 * (n + 1) * ((selC c F Ne Na s D hY).val.2.1.1 + 1) + EvictSort5.sort5K * (n * (Nat.log 2 n + 1) + 1) +
      tailCost (selNext (selC c F Ne Na s D hY).val.1) (Xend n F) := by
  have hc := ctxOK_of_frame hU hFr hcp
  have hsnapI : ∀ j ∈ s.snap, j ∉ s.srv → c.inS j → 0 < c.p s.W j := fun j hj hjs _ => (hI.snapI j hj hjs).2.2
  have hec := entC_cost hc hD hsnapI
  obtain ⟨he1, he2, he3⟩ := entC_spec hc hD
  obtain ⟨hFg, hFpd, hFc, hFp⟩ := hF
  generalize hB : (if s.k % n = 0 then n * (2 * n + 5) else 0) = Bk at hec ⊢
  generalize hK : EvictSort5.sort5K * (n * (Nat.log 2 n + 1) + 1) = K
  have hXe : n * (5 * n + 8) + 8000 * (n + 1) * (F.prune + 1) + F.pd * (5 * Nat.clog 2 n + 23) + 100 * (n + 1) ≤
      Xend n F := by unfold Xend; omega
  simp only [selC, cost_bind, val_bind]
  rcases hx : (entC c s D).val.1 with _ | x
  · rw [hx] at hec
    simp only [cost_pure, val_pure, selNext, tailCost, Bool.false_eq_true, if_false, zero_add, mul_one,
      add_zero] at hec ⊢
    have hec1 : (entC c s D).cost ≤ Bk + (5 * n + 3) + n * (5 * n + 8) :=
      le_trans hec (Nat.add_le_add_left (le_refl (n * (5 * n + 8))) _)
    clear hec
    omega
  · rw [hx] at hec
    simp only at hec
    have hxe : x = entOf c s := he3 x hx
    have hnex : ¬ ∀ j, c.inS j → c.p s.W j ≤ 0 := fun h => by
      have := he2.2 h; rw [hx] at this; cases this
    obtain ⟨hxS, hxp⟩ := entrant_spec c s.A (snapOf c s) (srvOf s) s.W hnex
    rw [← entOf, ← hxe] at hxS hxp
    have hxA : x ∉ s.A := fun h => by have := hI.sorted x h; omega
    obtain ⟨-, hp2⟩ := pruneC_spec hc hFg hxS (W := s.W) F.prune s.A D hxA hI.bi.inS hI.psd hD
    have hpc := pruneC_cost hc hFg hxS (W := s.W) F.prune s.A D hxA hI.bi.inS hI.psd hD
    have hpit := pruneC_it_le c x F.prune s.A D
    have hnbrn : c.nbr s.A x ≤ n := (card_le_univ _).trans (by simp)
    have hec2 : (entC c s D).cost ≤ Bk + (5 * n + 3) + n * (5 * n + 8) :=
      le_trans hec (Nat.add_le_add_left (Nat.mul_le_mul_left n (by omega : 5 * c.nbr s.A x + 6 ≤ 5 * n + 8)) _)
    rw [he1]
    simp only [cost_bind, val_bind]
    rcases hpr : (pruneC c x F.prune s.A D).val with ⟨⟨A, b, evs⟩ | _, g, D'⟩ <;> rw [hpr] at hpc hpit <;>
      simp only [pruneIt] at hpc hpit
    · obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hp2 A b evs (by rw [hpr])
      simp only [hpr, cost_bind, cost_tick, val_bind, val_tick]
      have hP7 : (evs.length + 1) * (8000 * (n + 1)) ≤ 8000 * (n + 1) * (F.prune + 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      by_cases hlim : Ne < evs.length ∨ Na < 1
      · rw [if_pos hlim]
        simp only [cost_pure, val_pure, selNext, tailCost, Bool.false_eq_true, if_false, zero_add, mul_one,
          add_zero]
        clear hec
        omega
      · rw [if_neg hlim]
        simp only [cost_bind, cost_pure, val_bind, val_pure, add_zero]
        have hxA' : x ∉ A := fun h => hxA (j4 h)
        have hac := admC_cost hU hFr hcp hid ⟨hFpd, hFc⟩ (snap := snapOf c s) (srv := srvOf s) hxA' j1 j2 j3 hhY
        rw [hK] at hac
        try simp only [hpr] at hac
        -- resident neighbours of the entrant: at most four left, at most nine evicted per event
        have hdeg : c.nbr s.A x ≤ 4 + 9 * evs.length := by
          have h4 : ((insert x A).filter fun i => i ≠ x ∧ c.G x i ≠ 0).card ≤ 4 :=
            deg_le_four hc j1.ok.inS (psd_of_GI hc j1) (mem_insert_self x A)
          have hsub : s.A.filter (fun m => c.G x m ≠ 0) ⊆
              ((insert x A).filter fun i => i ≠ x ∧ c.G x i ≠ 0) ∪ (s.A \ A) := by
            intro m hm
            rw [mem_filter] at hm
            by_cases hmA : m ∈ A
            · exact mem_union_left _ (mem_filter.2 ⟨mem_insert_of_mem hmA,
                fun e => hxA (e ▸ hm.1), hm.2⟩)
            · exact mem_union_right _ (mem_sdiff.2 ⟨hm.1, hmA⟩)
          have := (card_le_card hsub).trans (card_union_le _ _)
          unfold Ctx.nbr; omega
        have hec3 : (entC c s D).cost ≤ Bk + (5 * n + 3) + n * (26 + 45 * evs.length) :=
          le_trans hec (Nat.add_le_add_left (Nat.mul_le_mul_left n
            (by omega : 5 * c.nbr s.A x + 6 ≤ 26 + 45 * evs.length)) _)
        have e1 : n * (26 + 45 * evs.length) = 26 * n + 45 * (n * evs.length) := by ring
        have e2 : (evs.length + 1) * (8000 * (n + 1)) = 8000 * (n * evs.length) + 8000 * n + 8000 * evs.length +
          8000 := by ring
        have e3 : 8200 * (n + 1) * (evs.length + 1) = 8200 * (n * evs.length) + 8200 * n + 8200 * evs.length +
          8200 := by ring
        generalize hr : (admC c F s (snapOf c s) (srvOf s) x A b g D' hY) = r at hac ⊢
        rcases r with ⟨⟨v, D'', hY''⟩, k⟩
        simp only at hac ⊢
        cases v with
        | next s' =>
          simp only [srNext, tailCost, if_true, selNext, add_zero] at hac ⊢
          clear hec hec2
          omega
        | stop W ε =>
          simp only [srNext, tailCost, Bool.false_eq_true, if_false, selNext] at hac ⊢
          clear hec hec3
          omega
        | rej =>
          simp only [srNext, tailCost, Bool.false_eq_true, if_false, selNext] at hac ⊢
          clear hec hec3
          omega
        | oof =>
          simp only [srNext, tailCost, Bool.false_eq_true, if_false, selNext] at hac ⊢
          clear hec hec3
          omega
    · simp only [cost_pure, val_pure, selNext, tailCost, Bool.false_eq_true, if_false, zero_add, mul_one,
        add_zero]
      have hP7 : F.prune * (8000 * (n + 1)) ≤ 8000 * (n + 1) * (F.prune + 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      clear hec
      omega

end Cost

end QuiverMutation.SimpleDesc.Evict
