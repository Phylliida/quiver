import QuiverMutation.SimpleDesc.EvictBitCostData

/-!
# Local eviction with bit costs: steps 4–5 (admission, block sort)

At a reachable call context (standard fuel conditions, worklist replay), every operand bound of
* `sortCWB` (component search, the block's pairings and type test, the step-5 oracle `OB`, the height check of its
  result, the level, the largeness test, the worklist replay) from the entrant's checked firing `W1`, and
* `admCWB` (insertion into the arrays, the entrant's firing and its height check, step 5, the commit)
from a bounded selection state, is `≤ VbE`. The values are LEVB3's (`sortCW_val`, `admCW_val` via `toC`), so the
data at every tick are the run's: LBITS bounds the totals (`evBits_state`, `bulkJ_tot`, `sortJ_tot`,
`evBits_replay`); the arrays are bounded by `dMag_of_DI`; the growth data by the pruning output.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

lemma nrmZ_range6 {b : Vec n} (hb : Range6 b) : (nrmZ b : ℤ) ≤ n * 6 :=
  nrmZ_le fun i => by rw [abs_of_nonneg (hb i).1]; exact (hb i).2

section Adm

variable {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
  (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hn : 1 ≤ n) (hZ1 : 1 ≤ Z) {F : EvFuel}
  (hFc : F.corr ≤ 96 * n ^ 2 + 1) (hF : 4 * n ^ 2 < F.pd ∧ 96 * n ^ 2 < F.corr) (hrep : F.rep = Rep.work)
  {τ : ℕ} {c : Ctx n} (hR : ReachEv F U h₀ τ c.E c.h) {x₀ : Fin n} (hcp : choosePair c.E c.h = some (x₀, c.y))
  {O : Orc} (OB : OrcB O)
include hU hs hZ hn hZ1 hFc hF hR hcp

/-- **Operand bound of step 5** (`sortCWB`) from the entrant's checked firing `W1`. -/
theorem sortCWB_bnd {A' : Finset (Fin n)} {x : Fin n} (hx : x ∈ A') {b g W1 : Vec n} (hgi : GI c A' b)
    (hg : ∀ l ∈ A', g l = gb c.G b l) {hY1 : ℤ} (hhY : hY1 = c.ht W1) {D3 : Dat n} (hD : DI c W1 A' D3)
    (hP : ∀ (V : Vec n) (B : Finset (Fin n)), StP c V B W1)
    (hgm : (nrmZ g : ℤ) ≤ lamE s n Z ^ 5000) (hDm : (dMag D3 : ℤ) ≤ lamE s n Z ^ 5000) :
    (sortCWB OB c F A' x b g W1 hY1 D3).mx ≤ VbE s n Z := by
  have hcb : CBE s Z c := cbe_of_reach hU hs hZ hn hZ1 hR
  obtain ⟨hK, -⟩ := reachEv_ctx hU hs hZ hR hcp
  have hcO : CtxOK c := hK.ok
  obtain ⟨⟨Mt, hFi⟩, -⟩ := hR.bounds hU hZ hs
  have hbv : (bfsB D3 (2 * n + 1) [x] {x} [x]).val = (bfs D3 (2 * n + 1) [x] {x} [x]).val :=
    val_eq_of_toC (toC_bfsB D3 _ _ _ _)
  obtain ⟨hb1, hb2, hb3⟩ := bfs_comp hD.pk hx
  rw [← hbv] at hb1 hb2 hb3
  set C := Phase.comp c.G A' x with hC
  have hCA : C ⊆ A' := Phase.comp_subset c.G A' hx
  have hpv : ∀ j ∈ C, pvC c A' C D3 j = c.p W1 j := fun j hj => by
    simp only [pvC, if_pos hj]; exact pval_eq hD j
  have hnbr : ∀ j ∈ C, ∀ l, l ∈ D3.rl j ↔ (l ∈ C ∧ l ≠ j ∧ c.G j l ≠ 0) := fun j hj l => by
    rw [mem_rl hD.pk]
    constructor
    · rintro ⟨hlA, hlj, hG⟩
      exact ⟨Phase.comp_closed c.G A' hj hlA (by rwa [c.gsym]), hlj, hG⟩
    · rintro ⟨hlC, hlj, hG⟩; exact ⟨hCA hlC, hlj, hG⟩
  have hB : EvictSort5.BlkOK c C W1 (bfsB D3 (2 * n + 1) [x] {x} [x]).val.2 D3.rl (pvC c A' C D3) :=
    ⟨hb2, fun l => by rw [← List.mem_toFinset, hb3], hnbr, fun j _ => rl_nodup hD.pk j, hpv⟩
  have hsort := OB.sort_mx hU hs hZ hn hZ1 hR hcp hcO hgi hx hB hP hhY hFc hF.2 hF.1
  have hsv : (OB.sortB c F C b W1 (bfsB D3 (2 * n + 1) [x] {x} [x]).val.2 D3.rl (pvC c A' C D3) hY1).val =
      EvictSort5.bulkJ c F C b W1 := by
    rw [val_eq_of_toC (OB.sort_toC _ _ _ _ _ _ _ _ _)]
    exact O.sort_val hU hFi hcp hgi hx hB hhY hF
  -- tick bounds
  have hL5 : ∀ {v : ℤ}, v ≤ lamE s n Z ^ 2004 → v ≤ lamE s n Z ^ 5000 := fun h => L4_le_L5 hcb h
  have hcm := hcb.cmag
  have hnn := hL5 hcb.nle
  have hl0 : (0 : ℤ) ≤ lamE s n Z ^ 2004 := le_of_lt (pow_pos (lamE_pos hn hZ1) _)
  have hl4 : lamE s n Z ^ 2004 ≤ lamE s n Z ^ 5000 := hL5 le_rfl
  have hlen : (lenMag D3 : ℤ) ≤ lamE s n Z ^ 5000 := le_trans (by exact_mod_cast (by unfold dMag; omega)) hDm
  have hbfs : (bfsB D3 (2 * n + 1) [x] {x} [x]).mx ≤ VbE s n Z :=
    le_trans (bfsB_bnd D3 _ _ _ _) (opX_le_VbE5 hcb (by simp only [Nat.cast_add]; linarith))
  have hX1 : opX (c.cmag + dMag D3 + nrmZ g) ≤ VbE s n Z :=
    opX_le_VbE5 hcb (by simp only [Nat.cast_add]; linarith)
  have hbn : (nrmZ b : ℤ) ≤ lamE s n Z ^ 5000 := by
    have h1 := nrmZ_range6 hgi.range
    have h6 : (n : ℤ) * 6 ≤ lamE s n Z ^ 2004 := by
      have hL := lam_two (s := s) hn hZ1
      have hnl := n_le_lam (s := s) (n := n) hZ1
      have h6' : (6 : ℤ) ≤ lamE s n Z ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hL 3; norm_num at this; linarith
      calc (n : ℤ) * 6 ≤ lamE s n Z * lamE s n Z ^ 3 := by gcongr
        _ = lamE s n Z ^ 4 := by ring
        _ ≤ lamE s n Z ^ 2004 := lam_pow_mono hn hZ1 (by norm_num)
    linarith
  have hX3 : opX (c.cmag + dMag D3 + nrmZ b) ≤ VbE s n Z :=
    opX_le_VbE5 hcb (by simp only [Nat.cast_add]; linarith)
  have hXn : opX n ≤ VbE s n Z := opX_le_VbE5 hcb (by linarith)
  have hXW : ∀ W2, EvictSort5.bulkJ c F C b W1 = some W2 → opX (c.cmag + nrmZ W2) ≤ VbE s n Z := fun W2 h => by
    have hT := bulkJ_tot hU hs hZ hFc hR hcp (hP 0 ∅) hgi hx h
    have := hcb.vec hT.1
    exact opX_le_VbE5 hcb (by simp only [Nat.cast_add]; linarith)
  simp only [sortCWB, BC.mx_bind, BC.val_bind, mx_btick]
  rw [hb1]
  refine max_le hbfs (max_le hX1 ?_)
  by_cases h1 : ∀ l ∈ C, g l = 0
  · rw [if_pos h1]
    have haff : ∀ l ∈ C, gb c.G b l = 0 := fun l hl => by rw [← hg l (hCA hl)]; exact h1 l hl
    by_cases h2 : ∀ l ∈ C, pval c A' D3 l ≤ 0
    · rw [if_pos h2]; exact Nat.zero_le _
    · rw [if_neg h2]
      simp only [BC.mx_bind, BC.val_bind]
      refine max_le hsort ?_
      split
      · exact Nat.zero_le _
      · rename_i W2 hW2
        have hW2' : EvictSort5.bulkJ c F C b W1 = some W2 := by rw [← hsv]; exact hW2
        simp only [BC.mx_bind, mx_btick, BC.val_bind]
        refine max_le (hXW W2 hW2') ?_
        split
        · simp only [BC.mx_bind, mx_btick, BC.val_bind]
          refine max_le hX3 ?_
          split_ifs
          · simp only [BC.mx_bind, BC.mx_pure]
            exact max_le (OB.large_mx hU hs hZ hn hZ1 hR hcp hcO hgi hx hB hP hFc hF.2 hF.1 haff)
              (Nat.zero_le _)
          · exact Nat.zero_le _
        · exact Nat.zero_le _
        · exact Nat.zero_le _
  · rw [if_neg h1]
    simp only [BC.mx_bind, BC.val_bind]
    refine max_le hsort ?_
    split
    · exact Nat.zero_le _
    · rename_i W2 hW2
      have hW2' : EvictSort5.bulkJ c F C b W1 = some W2 := by rw [← hsv]; exact hW2
      simp only [BC.mx_bind, mx_btick, BC.val_bind]
      refine max_le (hXW W2 hW2') ?_
      have hnb : ∀ l ∈ C, (D3.rl l).insertionSort (· ≤ ·) = nbL c C l := fun l hl =>
        isort_nbL (rl_nodup hD.pk l) (hnbr l hl)
      have hst : ∀ W', RepR c C W1 W' → TotB c (bitV s n Z) W' := fun W' h =>
        ((evBits_replay hU hs hZ hR hcp (hP 0 ∅) C).1 W' h).2.1
      have hpv' : ∀ u, (if u ∈ C then pval c A' D3 u else 0) = if u ∈ C then c.p W1 u else 0 := fun u => by
        split_ifs with hu
        · exact pval_eq hD u
        · rfl
      have hrp := repCB_bnd hcb hnb hst (n * F.pd) W1 (fun j => if j ∈ C then pval c A' D3 j else 0) hY1 (toL C)
        RepR.zero hpv' hhY
      split
      · exact Nat.zero_le _
      all_goals
        simp only [BC.mx_bind, mx_btick, BC.mx_pure]
        exact max_le hXn (max_le hrp (Nat.zero_le _))

include hrep in
/-- **Operand bound of an admission** (`admCWB`) from a bounded selection state `st` with entrant `x`
(positive pairing, not resident), pruned residents `A` with growth vector `b`, maintained `g = G b` and the pruned
arrays `D1`. -/
theorem admCWB_bnd {st : St n} {snap srv : Finset (Fin n)} {x : Fin n} {A : Finset (Fin n)} (hxA : x ∉ A)
    {b g : Vec n} (hgi : GI c (insert x A) b) (hg : ∀ l ∈ insert x A, g l = gb c.G b l) {D1 : Dat n}
    (hD : DI c st.W A D1) (hRD : ∀ l, D1.R l = if l ∈ A then st.R l else 0) {hY : ℤ} (hhY : hY = c.ht st.W)
    (hxp : 0 < c.p st.W x) (hP0 : ∀ (V : Vec n) (B : Finset (Fin n)), StP c V B st.W)
    (hRb : ∀ l, |st.R l| ≤ bitV s n Z) (hgm : (nrmZ g : ℤ) ≤ lamE s n Z ^ 5000) :
    (admCWB OB c F st snap srv x A b g D1 hY).mx ≤ VbE s n Z := by
  have hcb : CBE s Z c := cbe_of_reach hU hs hZ hn hZ1 hR
  obtain ⟨⟨Mt, hFi⟩, -⟩ := hR.bounds hU hZ hs
  obtain ⟨b1, -, b3, b4⟩ := evBits_state hU hs hZ hR hcp (hP0 0 ∅)
  have hb0 : (0 : ℤ) ≤ bitV s n Z := bitV_nonneg
  have hD2 := hD.ins hxA
  have ha : pval c (insert x A) (D1.ins c x) x = c.p st.W x := pval_eq hD2 x
  have hfire : st.W + pval c (insert x A) (D1.ins c x) x • ev x = c.fire st.W x := by rw [ha]; rfl
  have hht : c.ht (st.W + pval c (insert x A) (D1.ins c x) x • ev x) =
      hY - pval c (insert x A) (D1.ins c x) x * c.h x := by rw [ht_fire, hhY]
  have hRA : ∀ l, |D1.R l| ≤ bitV s n Z := fun l => by
    rw [hRD l]; split_ifs
    · exact hRb l
    · simpa using hb0
  have hR1 : ∀ l, |(D1.ins c x).R l| ≤ 3 * bitV s n Z := fun l => by
    simp only [Dat.ins]; linarith [hRA l]
  have hdm2 := dMag_of_DI hcb hD2 b1 hR1
  have hcm := hcb.cmag
  have hl4 : lamE s n Z ^ 2004 ≤ lamE s n Z ^ 5000 := L4_le_L5 hcb le_rfl
  have hl0 : (0 : ℤ) ≤ lamE s n Z ^ 2004 := le_of_lt (pow_pos (lamE_pos hn hZ1) _)
  have hW0 := hcb.vec b1
  have hY0 : ((hY.natAbs : ℕ) : ℤ) ≤ lamE s n Z ^ 2004 := hcb.nat (by rw [hhY]; exact b3)
  have hXS : xS c st.W (D1.ins c x) hY ≤ VbE s n Z :=
    opX_le_VbE5 hcb (by simp only [Nat.cast_add]; linarith)
  simp only [admCWB, BC.mx_bind, mx_btick]
  refine max_le hXS (max_le hXS ?_)
  rcases hh : hcheck c.H (hY - pval c (insert x A) (D1.ins c x) x * c.h x) with _ | ε | _
  · simp only [admTailWB, BC.mx_bind]
    set W1 := st.W + pval c (insert x A) (D1.ins c x) x • ev x with hW1
    have hD3 : DI c W1 (insert x A) ((D1.ins c x).addW st.W W1) := hD2.addW fun l hl => by
      have hlx : l ≠ x := fun e => hl (e ▸ mem_insert_self _ _)
      simp [hW1, ev, Pi.single_apply, hlx]
    have hP1 : ∀ (V : Vec n) (B : Finset (Fin n)), StP c V B W1 := fun V B => by
      rw [hfire]
      refine ⟨fun l => le_trans ((hP0 0 ∅).1 l) (fire_ge _ hxp l), ?_⟩
      have := (hcheck_cont (hh ▸ (by rw [← hht, hfire]) : hcheck c.H (c.ht (c.fire st.W x)) = .cont)).2
      exact this
    have hW1b : ∀ l, |W1 l| ≤ bitV s n Z := by rw [hfire]; exact (b4 x).1
    have hR3 : ∀ l, |((D1.ins c x).addW st.W W1).R l| ≤ 3 * bitV s n Z := fun l => by
      simp only [Dat.addW, Dat.ins]
      have e1 := abs_add_le (D1.R l) (W1 l - st.W l)
      have e2 := abs_sub (W1 l) (st.W l)
      linarith [hRA l, hW1b l, b1 l]
    have hdm3 := dMag_of_DI hcb hD3 hW1b hR3
    have hhY1 : hY - pval c (insert x A) (D1.ins c x) x * c.h x = c.ht W1 := hht.symm
    have hsort := sortCWB_bnd hU hs hZ hn hZ1 hFc hF hR hcp OB (mem_insert_self x A) hgi hg hhY1 hD3 hP1 hgm hdm3
    refine max_le hsort ?_
    have hsv : (sortCWB OB c F (insert x A) x b g W1 (hY - pval c (insert x A) (D1.ins c x) x * c.h x)
        ((D1.ins c x).addW st.W W1)).val.1 = sortJ c F (Phase.comp c.G (insert x A) x) b W1 := by
      rw [val_eq_of_toC (toC_sortCWB OB _ _ _ _ _ _ _ _ _), sortCW_val hU hFi hcp O hrep hF (mem_insert_self x A)
        hgi hg hhY1 hD3]
    split
    · rename_i W' hW'
      have hT := sortJ_tot hU hs hZ hFc hrep hR hcp hP1 hgi (mem_insert_self x A) (W' := W') (by rw [← hsv]; exact hW')
      have h1 := hcb.vec hT.1
      have h2 := hcb.vec hW1b
      have h3 := hcb.vec hRb
      simp only [BC.mx_bind, mx_btick, BC.mx_pure]
      exact max_le (opX_le_VbE5 hcb (by simp only [Nat.cast_add]; linarith)) (Nat.zero_le _)
    all_goals exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _

end Adm

end QuiverMutation.SimpleDesc.Evict
