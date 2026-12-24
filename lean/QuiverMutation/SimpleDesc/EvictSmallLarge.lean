import QuiverMutation.SimpleDesc.EvictSmallRun

/-!
# LEVICT step 5: the costed decision of "large" (`LEVICT-PROOF.md` §7, §8.3)

`largeC c C b W Cl nb pv` decides `Evict.IsLarge c C (marks C b) W` (`cnorm > 256 m L²`) from the block data:
the block list is reordered (mark-1 node `o` first); if the walk identifies the block with `Ã_{m−1}` or `D̃_{m−1}`
with affine node `o` (the check of `tryModelC` plus `π none = o`), then `cnorm = Σ_t λ_t²` for the model coordinates
`λ` (`cnorm_At`, `cnorm_Dt`), computed in `O(m)`; otherwise `cnorm` is computed by Gaussian elimination as in its
definition (on the blocks of a run this happens only for `m ≤ 9`).

* **`largeC_val`**: on an affine component of a run, the value is `decide (IsLarge c C (marks C b) W)`;
* **`largeC_cost`**: on an affine component of a run, `≤ sort5K2 · (m + 1)` steps.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord Affine

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- The `Ã` identification of the walk from `d₀`, with affine node `o`. -/
def IdAt (c : Ctx n) (C : Finset (Fin n)) (b : Vec n) (Cl : List (Fin n)) (nb : Fin n → List (Fin n))
    (d₀ o : Fin n) : Prop :=
  VChk c C nb (gramZ (atZ (Cl.length - 1))) (mnbAt (Cl.length - 1)) (candAt nb Cl d₀)
      (fun l => ((walkAt Cl nb d₀).idxOf? l).bind (unO (Cl.length - 1))) ∧
    (1 ≤ Cl.length - 1 ∧ ∀ i, b (candAt nb Cl d₀ i) = dAt (Cl.length - 1) i) ∧ candAt nb Cl d₀ none = o

instance (c : Ctx n) (C : Finset (Fin n)) (b : Vec n) (Cl : List (Fin n)) (nb : Fin n → List (Fin n))
    (d₀ o : Fin n) : Decidable (IdAt c C b Cl nb d₀ o) := by unfold IdAt; infer_instance

/-- The `D̃` identification of the walk from `d₀`, with affine node `o`. -/
def IdDt (c : Ctx n) (C : Finset (Fin n)) (b : Vec n) (Cl : List (Fin n)) (nb : Fin n → List (Fin n))
    (d₀ o : Fin n) : Prop :=
  VChk c C nb (gramZ (dtZ (Cl.length - 3))) (mnbDt (Cl.length - 3)) (candDt nb Cl d₀)
      (fun l => ((walkDt Cl nb d₀).idxOf? l).bind (unO (Cl.length - 3 + 2))) ∧
    (1 ≤ Cl.length - 3 ∧ ∀ i, b (candDt nb Cl d₀ i) = dDt (Cl.length - 3) i) ∧ candDt nb Cl d₀ none = o

instance (c : Ctx n) (C : Finset (Fin n)) (b : Vec n) (Cl : List (Fin n)) (nb : Fin n → List (Fin n))
    (d₀ o : Fin n) : Decidable (IdDt c C b Cl nb d₀ o) := by unfold IdDt; infer_instance

/-- The decision of "large" on a list starting at `d₀`: level and `o` (`3m + 3`), the walks and checks (`18m + 18`
each, as `tryModelC`), the coordinates and `Σλ²` (`6m + 6`); fallback: `cnorm` by Gaussian elimination. -/
def largeCX (c : Ctx n) (C : Finset (Fin n)) (b : Vec n) (Cl : List (Fin n)) (nb : Fin n → List (Fin n))
    (pv : Vec n) (d₀ : Fin n) : Costed Bool := do
  tick (21 * Cl.length + 21)
  if IdAt c C b Cl nb d₀ ((leastPos (fun l => Ctx.marks C b l = 1) Cl).getD c.y) then do
    tick (6 * Cl.length + 6)
    pure (decide (256 * (Cl.length : ℚ) * (((-((Cl.map fun l => Ctx.marks C b l * pv l).sum) : ℤ) : ℚ)) ^ 2 <
      ∑ t, (lamAt (Cl.length - 1) (fun i => pv (candAt nb Cl d₀ i)) t) ^ 2))
  else do
    tick (18 * Cl.length + 18)
    if IdDt c C b Cl nb d₀ ((leastPos (fun l => Ctx.marks C b l = 1) Cl).getD c.y) then do
      tick (6 * Cl.length + 6)
      pure (decide (256 * (Cl.length : ℚ) * (((-((Cl.map fun l => Ctx.marks C b l * pv l).sum) : ℤ) : ℚ)) ^ 2 <
        ∑ t, (lamOf (ωD (Cl.length - 3)) (fun j => pv (candDt nb Cl d₀ (some j))) t) ^ 2))
    else do
      tick (Cl.length ^ 2 + 3 * Cl.length + 3)
      let w ← gsolveC (delL c Cl (Ctx.marks C b)).length
        (fun a a' => (c.G ((delL c Cl (Ctx.marks C b)).get a) ((delL c Cl (Ctx.marks C b)).get a') : ℚ))
        (fun a => (pv ((delL c Cl (Ctx.marks C b)).get a) : ℚ))
      tick (Cl.length + 1)
      pure (decide (256 * (Cl.length : ℚ) * (((-((Cl.map fun l => Ctx.marks C b l * pv l).sum) : ℤ) : ℚ)) ^ 2 <
        ∑ a : Fin (delL c Cl (Ctx.marks C b)).length, (pv ((delL c Cl (Ctx.marks C b)).get a) : ℚ) * w a))

/-- **The costed decision of "large"** (the input `W` is not read: the pairings come from `pv`). -/
def largeC (c : Ctx n) (C : Finset (Fin n)) (b _W : Vec n) (Cl : List (Fin n)) (nb : Fin n → List (Fin n))
    (pv : Vec n) : Costed Bool := do
  tick (2 * Cl.length + 2)
  largeCX c C b (reorderL C b Cl) nb pv ((reorderL C b Cl).headD c.y)

section Run

variable {c : Ctx n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n}

/-- On a block of a run with at least ten nodes, listed from the mark-1 node `o`, the walks identify the block
with `Ã` or `D̃` with affine node `o`. -/
theorem idAt_or_idDt (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) {W pv : Vec n} {L : List (Fin n)}
    {nb : Fin n → List (Fin n)} (hB : BlkOK c (Phase.comp c.G A j) W L nb pv)
    (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) (h10 : 10 ≤ (Phase.comp c.G A j).card) {rest : List (Fin n)}
    (hL : L = c.node1 (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) :: rest) :
    IdAt c (Phase.comp c.G A j) b L nb (c.node1 (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b))
        (c.node1 (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b)) ∨
      IdDt c (Phase.comp c.G A j) b L nb (c.node1 (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b))
        (c.node1 (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b)) := by
  set C := Phase.comp c.G A j with hCdef
  set o := c.node1 C (Ctx.marks C b) with hodef
  obtain ⟨-, ho, hdo⟩ := affData_run hc hgi hj haff
  have hbo : b o = 1 := by have := hdo; simp only [Ctx.marks, if_pos ho] at this; exact this
  have hnb : NbOK c C nb := ⟨hB.nbr, hB.nbNodup⟩
  have hlen : L.length = C.card := blk_length hB
  subst hL
  rcases aff_iso hc hgi hj haff h10 with ⟨g, hg, hb1⟩ | ⟨g, hg⟩
  · left
    have hs : (o :: rest).headD o ∈ C := ho
    obtain ⟨g', hg', hw⟩ := walkAt_eq hnb rfl hlen (by omega) hg hs
    refine ⟨?_, ⟨by omega, fun i => ?_⟩, walkAt_head nb o rest⟩
    · show VChk c C nb _ _ (fun i => (walkAt (o :: rest) nb o).getD (idxO i) o)
        (fun l => ((walkAt (o :: rest) nb o).idxOf? l).bind _)
      rw [hw]
      exact vchk_model hnb (mnbAt_ok _) rfl (by simp only [Fintype.card_option, Fintype.card_fin]; simp only [List.length_cons] at hlen ⊢; omega) hg'
        (fun i => by have := idxO_lt i; omega) (fun i => unO_idxO _ i)
        (fun i j => (gramAt_std (by omega) i j).trans
          (congrArg (fun k => stdG (adjC k) (idxO i) (idxO j)) (by omega))) o
    · show b ((walkAt (o :: rest) nb o).getD (idxO i) o) = _
      rw [hw, getD_map_range (by have := idxO_lt i; omega)]
      exact hb1 _ (hg'.1 _ (by have := idxO_lt i; omega))
  · right
    have hleaf := leaf_of_isoDt hnb rfl (by omega) hg ho hbo
    obtain ⟨g', hg', hw⟩ := walkDt_eq hnb rfl hB.mem hlen (by omega) hg o
    refine ⟨?_, ⟨by omega, fun i => ?_⟩, walkDt_head nb o rest hleaf⟩
    · show VChk c C nb _ _ (fun i => (walkDt (o :: rest) nb o).getD (idxO i) o)
        (fun l => ((walkDt (o :: rest) nb o).idxOf? l).bind _)
      rw [hw]
      exact vchk_model hnb (mnbDt_ok _) rfl (by simp only [Fintype.card_option, Fintype.card_fin]; simp only [List.length_cons] at hlen ⊢; omega) hg'.1
        (fun i => by have := idxO_lt i; omega) (fun i => unO_idxO _ i)
        (fun i j => (gramDt_std (by omega) i j).trans
          (congrArg (fun k => stdG (adjDtm k) (idxO i) (idxO j)) (by omega))) o
    · show b ((walkDt (o :: rest) nb o).getD (idxO i) o) = _
      rw [hw, getD_map_range (by have := idxO_lt i; omega), hg'.2 _ (by have := idxO_lt i; omega),
        show C.card = (o :: rest).length - 3 + 3 by omega]
      exact dltD_idxO _ i

/-- **Value of the decision on a list starting at the mark-1 node.** -/
theorem largeCX_val (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) {W pv : Vec n} {L : List (Fin n)}
    {nb : Fin n → List (Fin n)} (hB : BlkOK c (Phase.comp c.G A j) W L nb pv)
    (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) {rest : List (Fin n)}
    (hL : L = c.node1 (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) :: rest) :
    (largeCX c (Phase.comp c.G A j) b L nb pv (L.headD c.y)).val =
      decide (IsLarge c (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W) := by
  set C := Phase.comp c.G A j with hCdef
  set o := c.node1 C (Ctx.marks C b) with hodef
  obtain ⟨hAD, ho, -⟩ := affData_run hc hgi hj haff
  have hnb : NbOK c C nb := ⟨hB.nbr, hB.nbNodup⟩
  have hlen : (L.length : ℚ) = (C.card : ℚ) := by exact_mod_cast blk_length hB
  have hlev : (((-((L.map fun l => Ctx.marks C b l * pv l).sum) : ℤ) : ℚ)) =
      ((c.lev C (Ctx.marks C b) W : ℤ) : ℚ) := by
    rw [levL_eq hB.nodup hB.mem hB.pv]
  have ho' : (leastPos (fun l => Ctx.marks C b l = 1) L).getD c.y = o := node1_eq hB.mem _
  have hd : L.headD c.y = o := by rw [hL]; rfl
  unfold largeCX IsLarge
  rw [ho', hd]
  simp only [val_bind, val_tick]
  split_ifs with hA hD
  · try simp only [val_bind, val_tick, val_pure]
    rw [decide_eq_decide]
    obtain ⟨hinj, hC, hsurj, hG⟩ := vchk_sound hnb (mnbAt_ok _) hA.1
    have hp : (fun i => pv (candAt nb L o i)) = fun i => c.p W (candAt nb L o i) := funext fun i => hB.pv _ (hC i)
    rw [hp, cnorm_At hAD ho W hinj hC hsurj hG hA.2.2, hlen, hlev]
  · try simp only [val_bind, val_tick, val_pure]
    rw [decide_eq_decide]
    obtain ⟨hinj, hC, hsurj, hG⟩ := vchk_sound hnb (mnbDt_ok _) hD.1
    have hp : (fun j => pv (candDt nb L o (some j))) = fun j => c.p W (candDt nb L o (some j)) :=
      funext fun i => hB.pv _ (hC _)
    rw [hp, cnorm_Dt hAD ho W hinj hC hsurj hG hD.2.2, hlen, hlev]
  · try simp only [val_bind, val_tick, val_pure]
    simp only [val_gsolveC]
    rw [decide_eq_decide, hlen, hlev, delL_eq hB.nodup hB.mem]
    have hF : ∀ a : Fin (c.delList C (Ctx.marks C b)).length,
        pv ((c.delList C (Ctx.marks C b)).get a) = c.p W ((c.delList C (Ctx.marks C b)).get a) :=
      fun a => hB.pv _ (mem_delList.1 (List.get_mem _ a)).1
    simp only [hF]
    rfl

theorem largeCX_cost (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) {W pv : Vec n} {L : List (Fin n)}
    {nb : Fin n → List (Fin n)} (hB : BlkOK c (Phase.comp c.G A j) W L nb pv)
    (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) {rest : List (Fin n)}
    (hL : L = c.node1 (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) :: rest) :
    (largeCX c (Phase.comp c.G A j) b L nb pv (L.headD c.y)).cost ≤ 5000 * (L.length + 1) := by
  set C := Phase.comp c.G A j with hCdef
  set o := c.node1 C (Ctx.marks C b) with hodef
  have hlen : L.length = C.card := blk_length hB
  have ho' : (leastPos (fun l => Ctx.marks C b l = 1) L).getD c.y = o := node1_eq hB.mem _
  have hd : L.headD c.y = o := by rw [hL]; rfl
  unfold largeCX
  rw [ho', hd]
  simp only [cost_bind, cost_tick, val_tick]
  by_cases h10 : 10 ≤ C.card
  · have hid := idAt_or_idDt hc hgi hj hB haff h10 hL
    split_ifs with hA hD
    · (try simp only [cost_bind, cost_tick, cost_pure]); omega
    · (try simp only [cost_bind, cost_tick, cost_pure]); omega
    · exact absurd hid (by tauto)
  · have h9 : L.length ≤ 9 := by omega
    split_ifs with hA hD
    · (try simp only [cost_bind, cost_tick, cost_pure]); omega
    · (try simp only [cost_bind, cost_tick, cost_pure]); omega
    · (try simp only [cost_bind, cost_tick, cost_pure])
      have hg := cost_gsolveC_le (delL c L (Ctx.marks C b)).length
        (fun a a' => (c.G ((delL c L (Ctx.marks C b)).get a) ((delL c L (Ctx.marks C b)).get a') : ℚ))
        (fun a => (pv ((delL c L (Ctx.marks C b)).get a) : ℚ))
      have hdl := delL_length c L (Ctx.marks C b)
      have h3 : (delL c L (Ctx.marks C b)).length ^ 3 ≤ 729 := by
        have : (delL c L (Ctx.marks C b)).length ≤ 9 := by omega
        calc (delL c L (Ctx.marks C b)).length ^ 3 ≤ 9 ^ 3 := Nat.pow_le_pow_left this 3
          _ = 729 := by norm_num
      have h2 : L.length ^ 2 ≤ 81 := by
        calc L.length ^ 2 ≤ 9 ^ 2 := Nat.pow_le_pow_left h9 2
          _ = 81 := by norm_num
      omega

/-- **The decision of "large" is correct** on an affine component of a run. -/
theorem largeC_val (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) {W pv : Vec n} {Cl : List (Fin n)}
    {nb : Fin n → List (Fin n)} (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv)
    (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) :
    (largeC c (Phase.comp c.G A j) b W Cl nb pv).val =
      decide (IsLarge c (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W) := by
  obtain ⟨-, ho, hdo⟩ := affData_run hc hgi hj haff
  simp only [largeC, val_bind, val_tick]
  exact largeCX_val hc hgi hj (reorderL_blk hB b) haff (reorderL_node1 hB.mem ho hdo)

/-- **Step count of the decision of "large"** on an affine component of a run: `≤ sort5K2 · (m + 1)`. -/
theorem largeC_cost (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) {W pv : Vec n} {Cl : List (Fin n)}
    {nb : Fin n → List (Fin n)} (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv)
    (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) :
    (largeC c (Phase.comp c.G A j) b W Cl nb pv).cost ≤ sort5K2 * ((Phase.comp c.G A j).card + 1) := by
  obtain ⟨-, ho, hdo⟩ := affData_run hc hgi hj haff
  have h := largeCX_cost hc hgi hj (reorderL_blk hB b) haff (reorderL_node1 hB.mem ho hdo)
  rw [blk_length (reorderL_blk hB b)] at h
  simp only [largeC, cost_bind, cost_tick]
  rw [blk_length hB]
  unfold sort5K2; omega

end Run

end QuiverMutation.SimpleDesc.EvictSort5
