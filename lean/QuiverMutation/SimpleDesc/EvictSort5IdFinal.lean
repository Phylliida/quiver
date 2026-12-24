import QuiverMutation.SimpleDesc.EvictSort5IdClass
import QuiverMutation.SimpleDesc.EvictSort5Final

/-!
# LEVICT step 5: the identification hypothesis holds on every block of a run

**`idOK_of_block`**: on a component `C = comp G A j` of a run (`CtxOK`, `GI`, `j ∈ A`) with correct block data
(`BlkOK`), the identification hypothesis `IdOK` of the cost bounds holds: if `|C| ≥ 10`, then from every first list
element `d₀` the walks identify a PD block with `A_m` or `D_m` and an affine block with `Ã_{m−1}` or `D̃_{m−1}`
(`LEVICT-PROOF.md` §6 "Types": classification `pd_iso` / `aff_iso`, walks `walkA_eq`, `walkD_eq`, `walkAt_eq`,
`walkDt_eq`, check `vchk_model`).

Corollaries (the cost bounds of `EvictSort5Final` without the hypothesis `IdOK`):
* **`sortBlockC_cost'`**: `≤ sort5K · (m (⌊log₂ m⌋ + 1) + 1)` steps on every block of a run;
* **`sortBlockC_cost_pd'`**: `≤ sort5K · (m + 1)` steps on a PD block with at most four positive pairings.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

variable {n : ℕ}

/-! ### The model tries -/

section Models

variable {c : Ctx n} {C : Finset (Fin n)} {nb : Fin n → List (Fin n)} {Cl : List (Fin n)} {d₀ : Fin n}
  {b pv : Vec n}

lemma pdModelsC_ne_none
    (h : (tryModelC c C nb (gramZ (aZ Cl.length)) (mnbA Cl.length) (fun i => i.val) (unFin Cl.length)
      (walkA Cl nb d₀) d₀ (fun _ => True) (totAC Cl.length) pv).val ≠ none ∨
      (tryModelC c C nb (gramZ (dZ (Cl.length - 2))) (mnbD (Cl.length - 2)) (fun i => i.val)
        (unFin (Cl.length - 2 + 2)) (walkD Cl nb d₀) d₀ (fun _ => 1 ≤ Cl.length - 2) (totDC (Cl.length - 2))
        pv).val ≠ none) :
    (pdModelsC c C nb Cl d₀ pv).val ≠ none := by
  unfold pdModelsC
  simp only [val_bind, val_tick]
  rcases hr : (tryModelC c C nb (gramZ (aZ Cl.length)) (mnbA Cl.length) (fun i => i.val) (unFin Cl.length)
      (walkA Cl nb d₀) d₀ (fun _ => True) (totAC Cl.length) pv).val with _ | t
  · rw [hr] at h
    have hD := h.resolve_left (fun e => e rfl)
    simpa [val_bind, val_tick] using hD
  · simp

lemma affModelsC_ne_none
    (h : (tryModelC c C nb (gramZ (atZ (Cl.length - 1))) (mnbAt (Cl.length - 1)) idxO (unO (Cl.length - 1))
      (walkAt Cl nb d₀) d₀ (fun π => 1 ≤ Cl.length - 1 ∧ ∀ i, b (π i) = dAt (Cl.length - 1) i)
      (totAtC (Cl.length - 1)) pv).val ≠ none ∨
      (tryModelC c C nb (gramZ (dtZ (Cl.length - 3))) (mnbDt (Cl.length - 3)) idxO (unO (Cl.length - 3 + 2))
        (walkDt Cl nb d₀) d₀ (fun π => 1 ≤ Cl.length - 3 ∧ ∀ i, b (π i) = dDt (Cl.length - 3) i)
        (totDtC (Cl.length - 3)) pv).val ≠ none) :
    (affModelsC c C nb Cl d₀ b pv).val ≠ none := by
  unfold affModelsC
  simp only [val_bind, val_tick]
  rcases hr : (tryModelC c C nb (gramZ (atZ (Cl.length - 1))) (mnbAt (Cl.length - 1)) idxO
      (unO (Cl.length - 1)) (walkAt Cl nb d₀) d₀
      (fun π => 1 ≤ Cl.length - 1 ∧ ∀ i, b (π i) = dAt (Cl.length - 1) i) (totAtC (Cl.length - 1)) pv).val
      with _ | t
  · rw [hr] at h
    have hD := h.resolve_left (fun e => e rfl)
    simpa [val_bind, val_tick] using hD
  · simp

end Models

lemma dltD_idxO (k : ℕ) (i : Option (Fin (k + 2))) : dltD (k + 3) (idxO i) = dDt k i := by
  rcases i with _ | i
  · simp [dltD, idxO, dDt]
  · simp only [dltD, idxO, dDt]
    have := i.isLt
    split_ifs <;> first | rfl | omega

/-! ### The identification hypothesis -/

variable {c : Ctx n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n}

/-- **`IdOK` holds on every block of a run**: blocks with at least ten nodes are identified by the walks from
every first list element (`LEVICT-PROOF.md` §6 "Types"). -/
theorem idOK_of_block (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) {W pv : Vec n} {Cl : List (Fin n)}
    {nb : Fin n → List (Fin n)} (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv) :
    IdOK c (Phase.comp c.G A j) b Cl nb pv := by
  set C := Phase.comp c.G A j with hCdef
  have hnb : NbOK c C nb := ⟨hB.nbr, hB.nbNodup⟩
  have hlen : Cl.length = C.card := blk_length hB
  by_cases h9 : Cl.length ≤ 9
  · exact Or.inl h9
  refine Or.inr fun d₀ rest hCl => ⟨fun hpd => ?_, fun haff _ _ => ?_⟩
  · have hpd' : ¬ ∀ l ∈ C, gb c.G b l = 0 := by
      rw [gbtest_eq hgi hj hB] at hpd; simpa using hpd
    apply pdModelsC_ne_none
    rcases pd_iso hc hgi hj hpd' (show 10 ≤ C.card by omega) with ⟨g, hg⟩ | ⟨g, hg⟩
    · left
      obtain ⟨g', hg', hw⟩ := walkA_eq hnb rfl hB.mem hlen (by omega) hg d₀
      rw [hw]
      exact tryModelC_ne_none (vchk_model hnb (mnbA_ok _) rfl (by simp [hlen]) hg'
        (fun i => by have := i.isLt; omega) (fun i => unFin_val _ i) (fun i j => gramA_std _ i j) d₀) trivial
    · right
      obtain ⟨g', hg', hw⟩ := walkD_eq hnb rfl hB.mem hlen (by omega) hg d₀
      rw [hw]
      exact tryModelC_ne_none (vchk_model hnb (mnbD_ok _) rfl (by simp; omega) hg'
        (fun i => by have := i.isLt; omega) (fun i => unFin_val _ i)
        (fun i j => (gramD_std _ i j).trans (congrArg (fun k => stdG (adjDm k) i.val j.val) (by omega))) d₀)
        (show 1 ≤ Cl.length - 2 by omega)
  · have haff' : ∀ l ∈ C, gb c.G b l = 0 := by
      rw [gbtest_eq hgi hj hB] at haff; simpa using haff
    apply affModelsC_ne_none
    rcases aff_iso hc hgi hj haff' (show 10 ≤ C.card by omega) with ⟨g, hg, hb1⟩ | ⟨g, hg⟩
    · left
      have hs : Cl.headD d₀ ∈ C := (hB.mem _).1 (by rw [hCl]; simp)
      obtain ⟨g', hg', hw⟩ := walkAt_eq hnb rfl hlen (by omega) hg hs
      rw [hw]
      refine tryModelC_ne_none (vchk_model hnb (mnbAt_ok _) rfl (by simp; omega) hg'
        (fun i => by have := idxO_lt i; omega) (fun i => unO_idxO _ i)
        (fun i j => (gramAt_std (by omega) i j).trans
          (congrArg (fun k => stdG (adjC k) (idxO i) (idxO j)) (by omega))) d₀) ⟨by omega, fun i => ?_⟩
      show b (((List.range C.card).map g').getD (idxO i) d₀) = _
      rw [getD_map_range (by have := idxO_lt i; omega)]
      exact hb1 _ (hg'.1 _ (by have := idxO_lt i; omega))
    · right
      obtain ⟨g', hg', hw⟩ := walkDt_eq hnb rfl hB.mem hlen (by omega) hg d₀
      rw [hw]
      refine tryModelC_ne_none (vchk_model hnb (mnbDt_ok _) rfl (by simp; omega) hg'.1
        (fun i => by have := idxO_lt i; omega) (fun i => unO_idxO _ i)
        (fun i j => (gramDt_std (by omega) i j).trans
          (congrArg (fun k => stdG (adjDtm k) (idxO i) (idxO j)) (by omega))) d₀) ⟨by omega, fun i => ?_⟩
      show b (((List.range C.card).map g').getD (idxO i) d₀) = _
      rw [getD_map_range (by have := idxO_lt i; omega), hg'.2 _ (by have := idxO_lt i; omega),
        show C.card = Cl.length - 3 + 3 by omega]
      exact dltD_idxO _ i

/-! ### The cost bounds without the identification hypothesis -/

/-- **Step count of the step-5 oracle on a block of a run**: `≤ sort5K · (m (⌊log₂ m⌋ + 1) + 1)`, `m = |C|`. -/
theorem sortBlockC_cost' (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) {W pv : Vec n} {Cl : List (Fin n)}
    {nb : Fin n → List (Fin n)} (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv) (F : EvFuel) (hY : ℤ) :
    (sortBlockC c F (Phase.comp c.G A j) b W Cl nb pv hY).cost ≤
      sort5K * ((Phase.comp c.G A j).card * (Nat.log 2 (Phase.comp c.G A j).card + 1) + 1) :=
  sortBlockC_cost hc hgi hj hB (idOK_of_block hc hgi hj hB) F hY

/-- **Step count of the step-5 oracle on a PD block of a run with at most four positive pairings** (Lemma 6.5):
`≤ sort5K · (m + 1)`. -/
theorem sortBlockC_cost_pd' (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) {W pv : Vec n} {Cl : List (Fin n)}
    {nb : Fin n → List (Fin n)} (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv)
    (hpd : ¬ ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0)
    (hpos : ((Phase.comp c.G A j).filter fun l => 0 < c.p W l).card ≤ 4) (F : EvFuel) (hY : ℤ) :
    (sortBlockC c F (Phase.comp c.G A j) b W Cl nb pv hY).cost ≤ sort5K * ((Phase.comp c.G A j).card + 1) :=
  sortBlockC_cost_pd hc hgi hj hB (idOK_of_block hc hgi hj hB) hpd hpos F hY

end QuiverMutation.SimpleDesc.EvictSort5
