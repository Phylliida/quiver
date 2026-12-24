import QuiverMutation.SimpleDesc.EvictSmallLarge

/-!
# LEVICT step 5: the refined oracle `sortBlockC2` on the blocks of a run — headline bounds

`C = comp G A j` a component of a run (`CtxOK`, `GI`, `j ∈ A`), correct block data (`BlkOK`), `m = |C|`:
* **`sortBlockC2_val`** (`EvictSmallOracle.lean`): the value is `bulkJ` (same hypotheses as `sortBlockC_val`);
* **`sortBlockC2_cost_large`**: `≤ sort5K2 · (m (⌊log₂ m⌋ + 1) + 1)` on every block (in particular on large folds);
* **`sortBlockC2_cost_small`**: `≤ sort5K2 · (m + 1)` if the sort is not a large fold (`¬ IsLarge`, any block type),
  in the situation of Lemma 6.5;
* **`sortBlockC2_cost_pd`**: `≤ sort5K2 · (m + 1)` on a PD block in the situation of Lemma 6.5;
* **`sortBlockC2_cost_lev`**: `≤ sort5K2 · (m + 1)` on an affine block at nonpositive level (reflection fallback or
  nothing);
* **`largeC_val`**, **`largeC_cost`** (`EvictSmallLarge.lean`): the costed decision of `IsLarge` on an affine block,
  `≤ sort5K2 · (m + 1)`.
**The situation of Lemma 6.5** (`LEVICT-PROOF.md` Lemma 6.5; run facts to be supplied by the caller): `j` is the
entrant, `W = c.fire W₀ j` is the state right after its firing, `0 < p_j(W₀)` and `p_l(W₀) ≤ 0` for the other labels
`l` of `C` (invariant I2; pruning does not change pairings). The variants `_pos` assume directly that at most four
labels of `C` pair positively at `W`.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

set_option linter.unusedSectionVars false

variable {n : ℕ} {c : Ctx n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n}

lemma sortBlockC2_cost_eq (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) (Cl : List (Fin n))
    (nb : Fin n → List (Fin n)) (pv : Vec n) (hY : ℤ) :
    (sortBlockC2 c F C b W Cl nb pv hY).cost =
      2 * Cl.length + 2 + (sortBlockCX c F C b W (reorderL C b Cl) nb pv hY).cost := by
  simp only [sortBlockC2, cost_bind, cost_tick]

lemma pos_pv {C : Finset (Fin n)} {W pv : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)}
    (hB : BlkOK c C W Cl nb pv) (hpos : (C.filter fun l => 0 < c.p W l).card ≤ 4) :
    (C.filter fun l => 0 < pv l).card ≤ 4 := by
  have : C.filter (fun l => 0 < pv l) = C.filter (fun l => 0 < c.p W l) :=
    Finset.filter_congr fun l hl => by rw [hB.pv l hl]
  rw [this]; exact hpos

/-- **Step count of the refined oracle on every block of a run**: `≤ sort5K2 · (m (⌊log₂ m⌋ + 1) + 1)`. -/
theorem sortBlockC2_cost_large (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) {W pv : Vec n} {Cl : List (Fin n)}
    {nb : Fin n → List (Fin n)} (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv) (F : EvFuel) (hY : ℤ) :
    (sortBlockC2 c F (Phase.comp c.G A j) b W Cl nb pv hY).cost ≤
      sort5K2 * ((Phase.comp c.G A j).card * (Nat.log 2 (Phase.comp c.G A j).card + 1) + 1) := by
  set C := Phase.comp c.G A j
  have hB' := reorderL_blk hB b
  have hnb : NbOK c C nb := ⟨hB.nbr, hB.nbNodup⟩
  have hdeg : ∀ l ∈ reorderL C b Cl, (nb l).length ≤ 4 := fun l hl =>
    blk_deg_le_four hc hgi hj hnb l ((hB'.mem l).1 hl)
  have h := sortBlockCX_cost_of c F C b W (reorderL C b Cl) nb pv hY hdeg (idOK_of_block hc hgi hj hB')
  rw [blk_length hB'] at h
  rw [sortBlockC2_cost_eq, blk_length hB]
  have hlog : C.card ≤ C.card * (Nat.log 2 C.card + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold sort5K2; omega

/-- **Linear step count, at most four positive pairings and not a large fold** (any block type). -/
theorem sortBlockC2_cost_small_pos (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) {W pv : Vec n}
    {Cl : List (Fin n)} {nb : Fin n → List (Fin n)} (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv)
    (hsm : ¬ IsLarge c (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W)
    (hpos : ((Phase.comp c.G A j).filter fun l => 0 < c.p W l).card ≤ 4) (F : EvFuel) (hY : ℤ) :
    (sortBlockC2 c F (Phase.comp c.G A j) b W Cl nb pv hY).cost ≤ sort5K2 * ((Phase.comp c.G A j).card + 1) := by
  set C := Phase.comp c.G A j
  have hB' := reorderL_blk hB b
  have hnb : NbOK c C nb := ⟨hB.nbr, hB.nbNodup⟩
  have hdeg : ∀ l ∈ reorderL C b Cl, (nb l).length ≤ 4 := fun l hl =>
    blk_deg_le_four hc hgi hj hnb l ((hB'.mem l).1 hl)
  have hpos' := pos_pv hB hpos
  have h := sortBlockCX_cost_lin c F C b W (reorderL C b Cl) nb pv hY hdeg hnb (idOK_of_block hc hgi hj hB')
    hpos' (aff_small hc hgi hj hB hsm hpos')
  rw [blk_length hB'] at h
  rw [sortBlockC2_cost_eq, blk_length hB]
  unfold sort5K2; omega

/-- **Linear step count on a PD block with at most four positive pairings.** -/
theorem sortBlockC2_cost_pd_pos (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) {W pv : Vec n}
    {Cl : List (Fin n)} {nb : Fin n → List (Fin n)} (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv)
    (hpd : ¬ ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0)
    (hpos : ((Phase.comp c.G A j).filter fun l => 0 < c.p W l).card ≤ 4) (F : EvFuel) (hY : ℤ) :
    (sortBlockC2 c F (Phase.comp c.G A j) b W Cl nb pv hY).cost ≤ sort5K2 * ((Phase.comp c.G A j).card + 1) := by
  set C := Phase.comp c.G A j
  have hB' := reorderL_blk hB b
  have hnb : NbOK c C nb := ⟨hB.nbr, hB.nbNodup⟩
  have hdeg : ∀ l ∈ reorderL C b Cl, (nb l).length ≤ 4 := fun l hl =>
    blk_deg_le_four hc hgi hj hnb l ((hB'.mem l).1 hl)
  have hpos' := pos_pv hB hpos
  have h := sortBlockCX_cost_lin c F C b W (reorderL C b Cl) nb pv hY hdeg hnb (idOK_of_block hc hgi hj hB')
    hpos' (fun d₀ rest _ _ hbr => by
      exfalso; apply hpd
      have := gbtest_eq hgi hj hB'; rw [hbr.1] at this; simpa using this.symm)
  rw [blk_length hB'] at h
  rw [sortBlockC2_cost_eq, blk_length hB]
  unfold sort5K2; omega

/-- **Linear step count on an affine block at nonpositive level** (reflection fallback or nothing). -/
theorem sortBlockC2_cost_lev (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) {W pv : Vec n} {Cl : List (Fin n)}
    {nb : Fin n → List (Fin n)} (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv)
    (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0)
    (hlev : ¬ 0 < c.lev (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W) (F : EvFuel) (hY : ℤ) :
    (sortBlockC2 c F (Phase.comp c.G A j) b W Cl nb pv hY).cost ≤ sort5K2 * ((Phase.comp c.G A j).card + 1) := by
  set C := Phase.comp c.G A j
  have hB' := reorderL_blk hB b
  have hnb : NbOK c C nb := ⟨hB.nbr, hB.nbNodup⟩
  have hdeg : ∀ l ∈ reorderL C b Cl, (nb l).length ≤ 4 := fun l hl =>
    blk_deg_le_four hc hgi hj hnb l ((hB'.mem l).1 hl)
  have hlen := blk_length hB'
  rw [sortBlockC2_cost_eq, blk_length hB]
  have hg := gbtest_eq hgi hj hB'
  have hl := levL_eq hB'.nodup hB'.mem hB'.pv (Ctx.marks C b)
  generalize hCl' : reorderL C b Cl = Cl' at hdeg hlen hg hl ⊢
  rcases Cl' with _ | ⟨d₀, rest⟩
  · simp only [sortBlockCX, cost_bind, cost_tick, cost_pure, List.length_nil, List.map_nil, List.sum_nil]
    unfold sort5K2; omega
  have h := sortBlockCX_cost_branch c F C b W d₀ rest nb pv hY hdeg
  have e1 : ((d₀ :: rest).all fun l => decide (gbL c nb b l = 0)) = true := by rw [hg]; simpa using haff
  rw [e1] at h
  have e2 : ¬ AffBr c C b (d₀ :: rest) nb pv := fun hbr => hlev (by rw [← hl]; exact hbr.2.2)
  rw [if_neg e2] at h
  simp only [Bool.true_eq_false, if_false, add_zero] at h
  simp only [List.length_cons] at hlen
  unfold sort5K2; omega

/-- **Linear step count, not a large fold, in the situation of Lemma 6.5** (entrant `j`, `W` right after its
firing). -/
theorem sortBlockC2_cost_small (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) {W pv : Vec n} {Cl : List (Fin n)}
    {nb : Fin n → List (Fin n)} (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv)
    (hsm : ¬ IsLarge c (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W) {W₀ : Vec n}
    (hW : W = c.fire W₀ j) (hx : 0 < c.p W₀ j) (hle : ∀ l ∈ Phase.comp c.G A j, l ≠ j → c.p W₀ l ≤ 0)
    (F : EvFuel) (hY : ℤ) :
    (sortBlockC2 c F (Phase.comp c.G A j) b W Cl nb pv hY).cost ≤ sort5K2 * ((Phase.comp c.G A j).card + 1) :=
  sortBlockC2_cost_small_pos hc hgi hj hB hsm (pos_le_four hc hgi hj hB hW hx hle) F hY

/-- **Linear step count on a PD block in the situation of Lemma 6.5** (entrant `j`, `W` right after its firing). -/
theorem sortBlockC2_cost_pd (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) {W pv : Vec n} {Cl : List (Fin n)}
    {nb : Fin n → List (Fin n)} (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv)
    (hpd : ¬ ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) {W₀ : Vec n}
    (hW : W = c.fire W₀ j) (hx : 0 < c.p W₀ j) (hle : ∀ l ∈ Phase.comp c.G A j, l ≠ j → c.p W₀ l ≤ 0)
    (F : EvFuel) (hY : ℤ) :
    (sortBlockC2 c F (Phase.comp c.G A j) b W Cl nb pv hY).cost ≤ sort5K2 * ((Phase.comp c.G A j).card + 1) :=
  sortBlockC2_cost_pd_pos hc hgi hj hB hpd (pos_le_four hc hgi hj hB hW hx hle) F hY

end QuiverMutation.SimpleDesc.EvictSort5
