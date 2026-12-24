import QuiverMutation.SimpleDesc.EvictCostWRep
import QuiverMutation.SimpleDesc.EvictIncDefs
import QuiverMutation.SimpleDesc.EvictSort5Defs
import QuiverMutation.SimpleDesc.EvictTotal

/-!
# LEVB3 costs: the step-5 oracle interface, and continuing replays

* `Orc`: the interface of LEVB2's refined step-5 oracle (`sortBlockC2`, `largeC`, constant `sort5K2`; files
  `EvictSmall*.lean`): value `= bulkJ` (same hypotheses as LEVICT4c's `sortBlockC_val`), cost `K(m log m + K)` on every
  block, `K(m + 1)` on PD blocks and small folds in the situation of Lemma 6.5 (entrant `j`, the state right after its
  firing), and the largeness test with value `decide IsLarge` and cost `K(m + 1)` on affine blocks. All costed
  definitions of the `EvictCostW*` files take an `Orc`; it is instantiated with LEVB2's oracle in `EvictCostWMain`.
* `rp_sortW`: a continuing checked play is a sort (the fired total of a sort of `p_C`, supported on `C`).
* `rp_eq_corr`: on a connected positive definite block a continuing checked play ends at the endpoint of the unchecked
  least-first play `corrLoop` (Lemma 2.1) — so in `pdEvR` (bulk endpoint failed its check) a continuing replay ended
  where it started.
* `isort_nbL`: the insertion sort of a resident-neighbour list is `nbL`.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed UGFinite Affine

variable {n : ℕ}

/-- **The interface of the step-5 oracle** (LEVB2's `sortBlockC2` / `largeC`, constant `K`). -/
structure Orc where
  sort : {n : ℕ} → Ctx n → EvFuel → Finset (Fin n) → Vec n → Vec n → List (Fin n) → (Fin n → List (Fin n)) →
    Vec n → ℤ → Costed (Option (Vec n))
  large : {n : ℕ} → Ctx n → Finset (Fin n) → Vec n → Vec n → List (Fin n) → (Fin n → List (Fin n)) → Vec n →
    Costed Bool
  K : ℕ
  sort_val : ∀ {n : ℕ} {c : Ctx n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n} {U : Mat n}, (∀ i, U i i = 1) →
    ∀ {h₀ : Vec n} {Mt : Mat n}, FInv U h₀ c.E c.h Mt → ∀ {x₀ : Fin n}, choosePair c.E c.h = some (x₀, c.y) →
    GI c A b → j ∈ A → ∀ {W pv : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)},
    EvictSort5.BlkOK c (Phase.comp c.G A j) W Cl nb pv → ∀ {hY : ℤ}, hY = c.ht W → ∀ {F : EvFuel},
    4 * n ^ 2 < F.pd ∧ 96 * n ^ 2 < F.corr →
    (sort c F (Phase.comp c.G A j) b W Cl nb pv hY).val = EvictSort5.bulkJ c F (Phase.comp c.G A j) b W
  sort_cost : ∀ {n : ℕ} {c : Ctx n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n}, CtxOK c → GI c A b → j ∈ A →
    ∀ {W pv : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)},
    EvictSort5.BlkOK c (Phase.comp c.G A j) W Cl nb pv → ∀ (F : EvFuel) (hY : ℤ),
    (sort c F (Phase.comp c.G A j) b W Cl nb pv hY).cost ≤
      K * ((Phase.comp c.G A j).card * (Nat.log 2 (Phase.comp c.G A j).card + 1) + 1)
  sort_cost_pd : ∀ {n : ℕ} {c : Ctx n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n}, CtxOK c → GI c A b → j ∈ A →
    ∀ {W pv : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)},
    EvictSort5.BlkOK c (Phase.comp c.G A j) W Cl nb pv → (¬ ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) →
    ∀ {W₀ : Vec n}, W = c.fire W₀ j → 0 < c.p W₀ j → (∀ l ∈ Phase.comp c.G A j, l ≠ j → c.p W₀ l ≤ 0) →
    ∀ (F : EvFuel) (hY : ℤ),
    (sort c F (Phase.comp c.G A j) b W Cl nb pv hY).cost ≤ K * ((Phase.comp c.G A j).card + 1)
  sort_cost_small : ∀ {n : ℕ} {c : Ctx n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n}, CtxOK c → GI c A b →
    j ∈ A → ∀ {W pv : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)},
    EvictSort5.BlkOK c (Phase.comp c.G A j) W Cl nb pv →
    ¬ IsLarge c (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W →
    ∀ {W₀ : Vec n}, W = c.fire W₀ j → 0 < c.p W₀ j → (∀ l ∈ Phase.comp c.G A j, l ≠ j → c.p W₀ l ≤ 0) →
    ∀ (F : EvFuel) (hY : ℤ),
    (sort c F (Phase.comp c.G A j) b W Cl nb pv hY).cost ≤ K * ((Phase.comp c.G A j).card + 1)
  sort_cost_lev : ∀ {n : ℕ} {c : Ctx n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n}, CtxOK c → GI c A b →
    j ∈ A → ∀ {W pv : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)},
    EvictSort5.BlkOK c (Phase.comp c.G A j) W Cl nb pv → (∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) →
    ¬ 0 < c.lev (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W → ∀ (F : EvFuel) (hY : ℤ),
    (sort c F (Phase.comp c.G A j) b W Cl nb pv hY).cost ≤ K * ((Phase.comp c.G A j).card + 1)
  large_val : ∀ {n : ℕ} {c : Ctx n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n}, CtxOK c → GI c A b → j ∈ A →
    ∀ {W pv : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)},
    EvictSort5.BlkOK c (Phase.comp c.G A j) W Cl nb pv → (∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) →
    (large c (Phase.comp c.G A j) b W Cl nb pv).val =
      decide (IsLarge c (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W)
  large_cost : ∀ {n : ℕ} {c : Ctx n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n}, CtxOK c → GI c A b → j ∈ A →
    ∀ {W pv : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)},
    EvictSort5.BlkOK c (Phase.comp c.G A j) W Cl nb pv → (∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) →
    (large c (Phase.comp c.G A j) b W Cl nb pv).cost ≤ K * ((Phase.comp c.G A j).card + 1)

/-! ### Continuing checked plays -/

/-- **A continuing checked play is a sort**: its change is supported on `C` and is the fired total of a sort of
`p_C` (diagonal `2` on `C`). -/
lemma rp_sortW (c : Ctx n) (C : Finset (Fin n)) (hd : ∀ l ∈ C, c.G l l = 2) {W : Vec n} {o : PO n}
    (h : RP c C W o) : ∀ W', o = .cont W' →
      EndTot (GJ c C) (qW c C W) (fun a => W' a - W a) ∧ ∀ l, l ∉ C → W' l = W l := by
  induction h with
  | @done W hs =>
    intro W' e
    cases e
    refine ⟨⟨[], ⟨trivial, fun a => ?_⟩, by funext a; simp [regG]⟩, fun _ _ => rfl⟩
    exact hs hd a a.2
  | @step W l o hlC hpos hc _ ih =>
    intro W' e
    obtain ⟨⟨w, hw, hR⟩, hoff⟩ := ih W' e
    rw [qW_fire c C W hlC c.gsym] at hw hR
    refine ⟨⟨⟨l, hlC⟩ :: w, ⟨⟨hpos, hw.1⟩, hw.2⟩, ?_⟩, fun m hm => ?_⟩
    · funext a
      simp only [regG, Pi.add_apply, hR, Ctx.fire, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases ha : a = ⟨l, hlC⟩
      · subst ha; simp [qW, ev]; ring
      · have : (a : Fin n) ≠ l := fun e => ha (Subtype.ext e)
        simp [ha, ev, this]
    · rw [hoff m hm]
      have : m ≠ l := fun e => hm (e ▸ hlC)
      simp [Ctx.fire, ev, this]
  | halt hl hp hc => intro W' e; exact absurd e (hc W')
  | oof => intro W' e; cases e

/-- **Lemma 2.1 for replays**: on a connected positive definite block (inside `S`), a continuing checked play ends
at the endpoint of `corrLoop`. -/
lemma rp_eq_corr {c : Ctx n} (hc : CtxOK c) {C : Finset (Fin n)} (hCS : ∀ l ∈ C, c.inS l)
    (hpd : PosDefZ (GJ c C)) (hconn : CutConn c.G C) {W W'' W2 : Vec n} (hrp : RP c C W (.cont W''))
    {k : ℕ} (hcl : c.corrLoop C k W = some W2) : W'' = W2 := by
  obtain ⟨⟨w, hw, hR⟩, hoff⟩ := rp_sortW c C (fun l _ => hc.diag l) hrp W'' rfl
  obtain ⟨⟨w', hw', hR'⟩, hoff'⟩ := corr_sort c C c.gsym k W W2 hcl
  have hu := (pd_sort_unique (hc.gcmJ hCS) hpd (cutConn_GJ c hconn) hw hw').1
  rw [hR, hR'] at hu
  funext l
  by_cases hl : l ∈ C
  · have := congrFun hu ⟨l, hl⟩
    simp only at this
    linarith
  · rw [hoff l hl, hoff' l hl]

/-! ### Sorted neighbour lists -/

/-- The insertion sort of a duplicate-free list with the members of `nbL c C l` is `nbL c C l`. -/
lemma isort_nbL {c : Ctx n} {C : Finset (Fin n)} {l : Fin n} {L : List (Fin n)} (hnd : L.Nodup)
    (hmem : ∀ m, m ∈ L ↔ m ∈ C ∧ m ≠ l ∧ c.G l m ≠ 0) : L.insertionSort (· ≤ ·) = nbL c C l := by
  have hp1 : (L.insertionSort (· ≤ ·)).Perm L := List.perm_insertionSort _ L
  have hp2 : L.Perm (nbL c C l) := (List.perm_ext_iff_of_nodup hnd (nbL_nodupW c C l)).2 fun m => by
    rw [hmem, mem_nbL]
  have hs1 : (L.insertionSort (· ≤ ·)).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ L
  have hs2 : (nbL c C l).Pairwise (· ≤ ·) := by
    have : (List.finRange n).Pairwise (· ≤ ·) := (List.pairwise_lt_finRange n).imp le_of_lt
    exact this.filter _
  exact List.Perm.eq_of_pairwise' hs1 hs2 (hp1.trans hp2)

end QuiverMutation.SimpleDesc.Evict
