import QuiverMutation.SimpleDesc.EvictCostComp

/-!
# LEVICT costs: pruning (step 3)

`pruneC` computes LEVICT's `prune c F x k A` with the call data: the PSD test of `A ∪ {x}` is the worklist growth
`growT` over the adjacency lists `adjP` (`growT_eq`), the eviction set is computed by top-down rounds
(`witR_witnessSet`), and each eviction updates the data (`Dat.evict`: one column scan).

* `pruneC_spec`: same outcome as `prune`; on `ok` the growth invariant of `A' ∪ {x}` with the maintained `G b`, the
  data invariant for `A'`, `A' ⊆ A`, at most `9` evictions per event, and the residence totals zeroed off `A'`.
* `pruneC_cost`: at most `8000 (n + 1)` steps per iteration (an event or the final test), using that residents have
  at most four resident neighbours (`deg_le_four`) and the eviction set has at most ten labels.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

/-- Evict the listed residents. -/
def evictL (c : Ctx n) : Dat n → List (Fin n) → Dat n
  | D, [] => D
  | D, i :: is => evictL c (D.evict c i) is

lemma DI.evictL {c : Ctx n} {W : Vec n} : ∀ (is : List (Fin n)) (A : Finset (Fin n)) (D : Dat n), DI c W A D →
    is.Nodup → (∀ i ∈ is, i ∈ A) →
    DI c W (A \ is.toFinset) (Evict.evictL c D is) ∧
      ∀ l, (Evict.evictL c D is).R l = if l ∈ is then 0 else D.R l
  | [], A, D, h, _, _ => by simpa [Evict.evictL] using h
  | i :: is, A, D, h, hnd, hA => by
    have hnd' := List.nodup_cons.1 hnd
    have h1 := h.evict (hA i (List.mem_cons_self ..))
    obtain ⟨h2, h3⟩ := DI.evictL is (A.erase i) (D.evict c i) h1 hnd'.2 (fun j hj => mem_erase.2
      ⟨fun e => hnd'.1 (e ▸ hj), hA j (List.mem_cons_of_mem _ hj)⟩)
    have e : A.erase i \ is.toFinset = A \ (i :: is).toFinset := by
      ext l; simp only [mem_sdiff, mem_erase, List.mem_toFinset, List.mem_cons, not_or]; tauto
    refine ⟨by rw [← e]; exact h2, fun l => ?_⟩
    simp only [Evict.evictL, h3 l, List.mem_cons]
    by_cases hl : l ∈ is
    · simp [hl]
    · by_cases hli : l = i
      · subst hli; simp [Dat.evict]
      · simp [hl, hli, Dat.evict, Function.update_of_ne hli]

/-- **Costed pruning**: the test (`growT`), the eviction set (`witR`), the evictions (`n` for the list and `6n + 1` per
evicted label). Returns the outcome, the maintained `G b` on `A' ∪ {x}`, and the data. -/
def pruneC (c : Ctx n) (x : Fin n) : ℕ → Finset (Fin n) → Dat n → Costed (PR n × Vec n × Dat n)
  | 0, _, D => pure (.oof, 0, D)
  | k + 1, A, D => do
    let r ← growT c (adjP c D x) (insert x A)
    match r with
    | .ok b g => pure (.ok A b [], g, D)
    | .oof => pure (.oof, 0, D)
    | .indef => do
      let K ← witR c.G (adjP c D x) (n + 1) {x} (toL A)
      tick (n + (K.erase x).card * (6 * n + 1))
      let res ← pruneC c x k (A \ K) (evictL c D (toL (K.erase x)))
      match res with
      | (.ok A' b evs, g, D') => pure (.ok A' b (K.erase x :: evs), g, D')
      | (.oof, g, D') => pure (.oof, g, D')

section Spec

variable {c : Ctx n} (hc : CtxOK c) {F : EvFuel} (hF : 6 * n < F.grow) {x : Fin n} (hx : c.inS x)
include hc hF hx

/-- **Pruning, value**: `pruneC` returns `prune`'s outcome, with the growth invariant, maintained `G b`, data
invariant, and residence totals zeroed off the final residents. -/
theorem pruneC_spec {W : Vec n} : ∀ (k : ℕ) (A : Finset (Fin n)) (D : Dat n), x ∉ A → (∀ l ∈ A, c.inS l) →
    UGStrategy.PSDon c.G A → DI c W A D →
    (pruneC c x k A D).val.1 = prune c F x k A ∧
      ∀ A' b evs, (pruneC c x k A D).val.1 = .ok A' b evs →
        GI c (insert x A') b ∧ (∀ l ∈ insert x A', (pruneC c x k A D).val.2.1 l = gb c.G b l) ∧
        DI c W A' (pruneC c x k A D).val.2.2 ∧ A' ⊆ A ∧ (A \ A').card ≤ 9 * evs.length ∧
        (∀ l, (pruneC c x k A D).val.2.2.R l = if l ∈ A' then D.R l else 0)
  | 0, A, D, _, _, _, _ => by simp [pruneC, prune]
  | k + 1, A, D, hxA, hAS, hpsd, hD => by
    have hPS : ∀ l ∈ insert x A, c.inS l := fun l hl => by
      rcases mem_insert.1 hl with rfl | hl; exacts [hx, hAS l hl]
    have hadj := adjP_ok hD.pk hxA
    have hgt := growT_eq hc hF hPS hadj
    obtain ⟨i1, -, i3⟩ := insL_spec hc (adj := adjP c D x) (toL (insert x A)) ∅ 0 0 (GI.empty c) (by simp)
      (fun i hi => hPS i (mem_toL.1 hi)) (toL_nodup _) (by simp) (by simpa [toL_toFinset] using hadj)
    simp only [empty_union, toL_toFinset] at i1
    simp only [pruneC, val_bind, prune]
    rcases hr : (growT c (adjP c D x) (insert x A)).val with ⟨b, g⟩ | _ | _ <;> rw [hr] at hgt <;>
      simp only [WO.toGO] at hgt <;> rw [← hgt]
    · refine ⟨rfl, fun A' b' evs h => ?_⟩
      simp only [val_pure, PR.ok.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h1 h2 h3
      obtain ⟨hgi, hgv⟩ := i1 b g hr
      refine ⟨hgi, hgv, hD, subset_refl _, by simp, fun l => ?_⟩
      simp only [val_pure]
      by_cases hlA : l ∈ A
      · rw [if_pos hlA]
      · rw [if_neg hlA, hD.R0 l hlA]
    · -- indefinite: an event
      have hnp : ¬ UGStrategy.PSDon c.G (insert x A) := (test_indef_iff hc hF hPS).1 (by rw [← hgt]; rfl)
      have hK := witR_witnessSet hc hF hx hAS hxA hadj hnp
      obtain ⟨hxK, hKs, -, -, -, hK10, -, hKA⟩ := witnessSet_spec hc hF hx hAS hpsd hnp
      simp only [val_bind, val_tick]
      rw [hK]
      set K := witnessSet c F x A
      have hlist : (toL (K.erase x)).Nodup := toL_nodup _
      have hlA : ∀ i ∈ toL (K.erase x), i ∈ A := fun i hi => hKA (mem_toL.1 hi)
      obtain ⟨hD1, hR1⟩ := DI.evictL (toL (K.erase x)) A D hD hlist hlA
      have e : A \ (toL (K.erase x)).toFinset = A \ K := by
        rw [toL_toFinset]; ext l; by_cases hl : l = x
        · subst hl; simp [hxA]
        · simp [hl]
      rw [e] at hD1
      have hsub : A \ K ⊆ A := sdiff_subset
      obtain ⟨ih1, ih2⟩ := pruneC_spec k (A \ K) (evictL c D (toL (K.erase x))) (fun h => hxA (hsub h))
        (fun l hl => hAS l (hsub hl)) (psd_mono hsub hpsd) hD1
      rcases hres : (pruneC c x k (A \ K) (evictL c D (toL (K.erase x)))).val with ⟨⟨A', b, evs⟩ | _, g, D'⟩
      · rw [hres] at ih1 ih2
        simp only [val_pure]
        rw [← ih1]
        refine ⟨rfl, fun A'' b' evs' h => ?_⟩
        simp only [PR.ok.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        subst h1 h2 h3
        obtain ⟨j1, j2, j3, j4, j5, j6⟩ := ih2 A' b evs rfl
        refine ⟨j1, j2, j3, j4.trans hsub, ?_, fun l => ?_⟩
        · have hcardK : (K.erase x).card ≤ 9 := by
            rw [card_erase_of_mem hxK]; omega
          have hsplit : A \ A' ⊆ (A \ (A \ K)) ∪ ((A \ K) \ A') := by
            intro l hl
            by_cases h : l ∈ A \ K
            · exact mem_union_right _ (mem_sdiff.2 ⟨h, (mem_sdiff.1 hl).2⟩)
            · exact mem_union_left _ (mem_sdiff.2 ⟨(mem_sdiff.1 hl).1, h⟩)
          have hAK : A \ (A \ K) ⊆ K.erase x := fun l hl => by
            simp only [mem_sdiff, not_and, not_not] at hl
            exact mem_erase.2 ⟨fun e => hxA (e ▸ hl.1), hl.2 hl.1⟩
          have := (card_le_card hsplit).trans (card_union_le _ _)
          have := card_le_card hAK
          simp only [List.length_cons]
          omega
        · rw [j6 l, hR1 l]
          by_cases hl : l ∈ A'
          · have hlK : l ∉ toL (K.erase x) := fun h => by
              have := (mem_sdiff.1 (j4 hl)).2
              exact this (mem_of_mem_erase (mem_toL.1 h))
            simp [hl, hlK]
          · simp [hl]
      · rw [hres] at ih1
        simp only [val_pure]
        rw [← ih1]
        exact ⟨rfl, fun _ _ _ h => by simp at h⟩
    · exact absurd hr i3

end Spec

/-- Iterations of a pruning outcome (fuel `k`). -/
def pruneIt (k : ℕ) : PR n → ℕ
  | .ok _ _ evs => evs.length + 1
  | .oof => k

/-- The adjacency data of `A ∪ {x}` is `O(n)`: residents have at most four resident neighbours. -/
lemma Dw_adjP_le {c : Ctx n} (hc : CtxOK c) {x : Fin n} {A : Finset (Fin n)} {D : Dat n} (hpk : PK c A D)
    (hxA : x ∉ A) (hAS : ∀ l ∈ A, c.inS l) (hpsd : UGStrategy.PSDon c.G A) :
    Dw (adjP c D x) (insert x A) ≤ 250 * (n + 1) := by
  unfold Dw
  rw [sum_insert hxA]
  have hA : ∀ l ∈ A, 34 * (adjP c D x l).length + 34 ≤ 204 := fun l hl => by
    have h1 := adjP_length c D x l
    have h2 : D.len l ≤ 4 := by rw [len_eq_card hpk l]; exact deg_le_four hc hAS hpsd hl
    omega
  have hx : 34 * (adjP c D x x).length + 34 ≤ 34 * (n + 2) := by
    have h1 := adjP_length c D x x
    have h2 : D.len x ≤ n := by rw [len_eq_card hpk x]; exact (card_le_univ _).trans (by simp)
    omega
  have hsum : ∑ l ∈ A, (34 * (adjP c D x l).length + 34) ≤ ∑ _l ∈ A, 204 := Finset.sum_le_sum hA
  have hcard : A.card ≤ n := (card_le_univ _).trans (by simp)
  simp only [sum_const, smul_eq_mul] at hsum
  nlinarith

section Cost

variable {c : Ctx n} (hc : CtxOK c) {F : EvFuel} (hF : 6 * n < F.grow) {x : Fin n} (hx : c.inS x)
include hc hF hx

/-- **Pruning, cost**: at most `8000 (n + 1)` per iteration. -/
theorem pruneC_cost {W : Vec n} : ∀ (k : ℕ) (A : Finset (Fin n)) (D : Dat n), x ∉ A → (∀ l ∈ A, c.inS l) →
    UGStrategy.PSDon c.G A → DI c W A D →
    (pruneC c x k A D).cost ≤ pruneIt k (pruneC c x k A D).val.1 * (8000 * (n + 1))
  | 0, A, D, _, _, _, _ => by simp [pruneC]
  | k + 1, A, D, hxA, hAS, hpsd, hD => by
    have hPS : ∀ l ∈ insert x A, c.inS l := fun l hl => by
      rcases mem_insert.1 hl with rfl | hl; exacts [hx, hAS l hl]
    have hadj := adjP_ok hD.pk hxA
    have hgt := growT_eq hc hF hPS hadj
    have hDw := Dw_adjP_le hc hD.pk hxA hAS hpsd
    have hT := insL_cost c.G (adjP c D x) (toL (insert x A)) ∅ 0 0 (by simp) (toL_nodup _) (by simp)
    rw [sum_map_eq_Dw _ (toL_nodup _), toL_toFinset] at hT
    simp only [Ψg, sum_empty, zero_add] at hT
    have hT' : (growT c (adjP c D x) (insert x A)).cost ≤ 250 * (n + 1) := hT.trans hDw
    simp only [pruneC, val_bind, cost_bind]
    rcases hr : (growT c (adjP c D x) (insert x A)).val with ⟨b, g⟩ | _ | _ <;> rw [hr] at hgt <;>
      simp only [WO.toGO] at hgt
    · simp only [cost_pure, pruneIt, List.length_nil, zero_add, one_mul, add_zero]
      exact le_trans hT' (Nat.mul_le_mul_right (n + 1) (by norm_num))
    · have hnp : ¬ UGStrategy.PSDon c.G (insert x A) := (test_indef_iff hc hF hPS).1 (by rw [← hgt]; rfl)
      have hK := witR_witnessSet hc hF hx hAS hxA hadj hnp
      obtain ⟨hxK, -, -, -, -, hK10, -, hKA⟩ := witnessSet_spec hc hF hx hAS hpsd hnp
      have hW := witR_cost hc (adj := adjP c D x) (n + 1) {x} (toL A) (singleton_nonempty x) (by simpa using hx)
        (fun l hl => hAS l (mem_toL.1 hl)) (toL_nodup A)
        (fun l hl hlx => hxA (by rw [mem_singleton.1 hlx] at hl; exact mem_toL.1 hl))
        (by rw [show ({x} : Finset (Fin n)) ∪ (toL A).toFinset = insert x A by rw [toL_toFinset]; rfl]; exact hadj)
      rw [hK, show ({x} : Finset (Fin n)) ∪ (toL A).toFinset = insert x A by rw [toL_toFinset]; rfl,
        card_singleton] at hW
      simp only [val_bind, val_tick, cost_bind, cost_tick]
      rw [hK]
      set K := witnessSet c F x A
      have hcardK : (K.erase x).card ≤ 9 := by rw [card_erase_of_mem hxK]; omega
      have hlist : (toL (K.erase x)).Nodup := toL_nodup _
      have hlA : ∀ i ∈ toL (K.erase x), i ∈ A := fun i hi => hKA (mem_toL.1 hi)
      obtain ⟨hD1, -⟩ := DI.evictL (toL (K.erase x)) A D hD hlist hlA
      have e : A \ (toL (K.erase x)).toFinset = A \ K := by
        rw [toL_toFinset]; ext l; by_cases hl : l = x
        · subst hl; simp [hxA]
        · simp [hl]
      rw [e] at hD1
      have hsub : A \ K ⊆ A := sdiff_subset
      have ih := pruneC_cost k (A \ K) (evictL c D (toL (K.erase x))) (fun h => hxA (hsub h))
        (fun l hl => hAS l (hsub hl)) (psd_mono hsub hpsd) hD1
      have hWc : (witR c.G (adjP c D x) (n + 1) {x} (toL A)).cost ≤ 7500 * (n + 1) := by
        refine hW.trans ?_
        have : K.card + 1 - 1 ≤ 10 := by omega
        calc (K.card + 1 - 1) * (3 * Dw (adjP c D x) (insert x A)) ≤ 10 * (3 * (250 * (n + 1))) :=
              Nat.mul_le_mul this (by omega)
          _ = 7500 * (n + 1) := by ring
      have hev : (K.erase x).card * (6 * n + 1) ≤ 9 * (6 * n + 1) := Nat.mul_le_mul_right _ hcardK
      rcases hres : (pruneC c x k (A \ K) (evictL c D (toL (K.erase x)))).val with ⟨⟨A', b, evs⟩ | _, g, D'⟩ <;>
        rw [hres] at ih <;> simp only [pruneIt] at ih <;> simp only [val_pure, cost_pure, pruneIt, List.length_cons]
      · nlinarith
      · nlinarith
    · simp only [val_pure, cost_pure, pruneIt]
      have := hgt.symm
      exact absurd this (test_spec hc hF hPS).2.1

end Cost

end QuiverMutation.SimpleDesc.Evict
