import QuiverMutation.SimpleDesc.EvictSmallCost

/-!
# LEVICT step 5: the small-fold and Lemma 6.5 facts on the blocks of a run

* `affData_run`: on an affine component of a run, `AffData` of the marks, `node1 ∈ C` with mark `1`;
* `reorderL_node1`: the reordered list starts with `node1 C (marks C b)`;
* `walkAt_head`, `walkDt_head`: the walks start at the first list element (for `D̃` if it is a leaf);
* `leaf_node1`: on a `D̃`-labelled block the mark-1 node `node1` is a leaf;
* **`aff_small`**: on an affine fold of a run that is not large (`¬ IsLarge`), with at most four positive pairings,
  the passing model candidates on the reordered list pass the small-fold test, so `affModelsC2` costs `O(m)`;
* **`pos_le_four`** (Lemma 6.5): after the entrant's firing at most four labels of its component pair positively.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord Affine

set_option linter.unusedSectionVars false

variable {n : ℕ} {c : Ctx n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n}

/-- Affine data of a fold component of a run (as `EvictIncFold.fold_aff`, from `CtxOK`). -/
lemma affData_run (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) :
    AffData (GJ c (Phase.comp c.G A j)) (fun a => Ctx.marks (Phase.comp c.G A j) b a) ∧
      c.node1 (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) ∈ Phase.comp c.G A j ∧
      Ctx.marks (Phase.comp c.G A j) b (c.node1 (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b)) = 1 := by
  have hCA : Phase.comp c.G A j ⊆ A := Phase.comp_subset _ _ hj
  have hob := hc.obtA hgi.ok.inS
  have hM := gcm_gcmOn c.gsym (fun l _ => hc.diag l) hob
  have hAB : AffB (gcmOn c.G A) (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) :=
    affine_marks c.gsym hc.diag hob hgi.below hgi.ok.pos hgi.ok.zero hgi.stab hj haff
  have hAD := affData_of_affB hc hCA hgi.ok.inS hAB
  have hCne : (Phase.comp c.G A j).Nonempty := ⟨j, Phase.self_mem_comp _ _ _⟩
  obtain ⟨ho, hdo⟩ := node1_spec (c := c) (exists_mark_one hM hAB hCne)
  exact ⟨hAD, ho, hdo⟩

lemma reorderL_node1 {C : Finset (Fin n)} {Cl : List (Fin n)} (hCl : ∀ l, l ∈ Cl ↔ l ∈ C)
    (ho : c.node1 C (Ctx.marks C b) ∈ C) (hdo : Ctx.marks C b (c.node1 C (Ctx.marks C b)) = 1) :
    reorderL C b Cl = c.node1 C (Ctx.marks C b) :: Cl.erase (c.node1 C (Ctx.marks C b)) := by
  have h1 := node1_eq (c := c) hCl (Ctx.marks C b)
  rcases h : leastPos (fun l => Ctx.marks C b l = 1) Cl with _ | o
  · exact absurd hdo ((leastPos_none _ Cl).1 h _ ((hCl _).2 ho))
  · rw [h] at h1
    simp only [Option.getD_some] at h1
    rw [reorderL_eq h, h1]

lemma walkAt_head (nb : Fin n → List (Fin n)) (d₀ : Fin n) (rest : List (Fin n)) :
    (walkAt (d₀ :: rest) nb d₀).getD 0 d₀ = d₀ := by
  simp [walkAt, pathW]

lemma walkDt_head (nb : Fin n → List (Fin n)) (d₀ : Fin n) (rest : List (Fin n)) (h1 : (nb d₀).length = 1) :
    (walkDt (d₀ :: rest) nb d₀).getD 0 d₀ = d₀ := by
  simp [walkDt, finishFork, h1]

/-- On a `D̃`-labelled block (at least eight nodes), a node of mark `1` is a leaf. -/
lemma leaf_of_isoDt {C : Finset (Fin n)} {nb : Fin n → List (Fin n)} (hnb : NbOK c C nb) {m : ℕ}
    (hcard : C.card = m) (hm : 8 ≤ m) {g : ℕ → Fin n} (hg : IsoDt c C m g b) {o : Fin n} (ho : o ∈ C)
    (hbo : b o = 1) : (nb o).length = 1 := by
  obtain ⟨t, ht, rfl⟩ := hg.1.surj hcard o ho
  have hd := hg.2 t ht
  rw [hbo] at hd
  rw [nb_length hnb hg.1 hcard ht]
  have hleaf : t < 2 ∨ m - 2 ≤ t := by
    unfold dltD at hd; split_ifs at hd with h
    · exact h
    · omega
  rcases hleaf with hl | hl
  · have : Nset (adjDtm m) m t = {2} := by
      ext x; simp only [mem_Nset, mem_singleton]; unfold adjDtm FiniteType.adjDt; omega
    rw [this]; rfl
  · have : Nset (adjDtm m) m t = {m - 3} := by
      ext x; simp only [mem_Nset, mem_singleton]; unfold adjDtm FiniteType.adjDt; omega
    rw [this]; rfl

/-- The small-fold test for a passing `Ã` candidate with affine node `node1`. -/
lemma smallT_At {C : Finset (Fin n)} {nb : Fin n → List (Fin n)} (hnb : NbOK c C nb) {W pv : Vec n}
    (hpv : ∀ l ∈ C, pv l = c.p W l) (hAD : AffData (GJ c C) (fun a => Ctx.marks C b a))
    (ho : c.node1 C (Ctx.marks C b) ∈ C)
    (hsm : cnorm c C (Ctx.marks C b) W ≤ 256 * (C.card : ℚ) * ((c.lev C (Ctx.marks C b) W : ℤ) : ℚ) ^ 2)
    (hL : 0 < c.lev C (Ctx.marks C b) W) (hpos : (C.filter fun l => 0 < pv l).card ≤ 4) {k : ℕ}
    {π : Option (Fin k) → Fin n} {pos : Fin n → Option (Option (Fin k))}
    (hv : VChk c C nb (gramZ (atZ k)) (mnbAt k) π pos) (hmk : ∀ i, b (π i) = dAt k i)
    (hπ0 : π none = c.node1 C (Ctx.marks C b)) :
    smallT (levAt k fun i => pv (π i)) (lamAt k fun i => pv (π i)) (k + 1) := by
  obtain ⟨hinj, hC, hsurj, hG⟩ := vchk_sound hnb (mnbAt_ok k) hv
  have hp : (fun i => pv (π i)) = fun i => c.p W (π i) := funext fun i => hpv _ (hC i)
  have hcard : k + 1 = C.card := by
    have h1 : Fintype.card (Option (Fin k)) = C.card := hv.1
    rw [Fintype.card_option, Fintype.card_fin] at h1; exact h1
  have hlev := lev_of_vchk hnb (mnbAt_ok k) hv hmk W
  have hLeq : ((c.lev C (Ctx.marks C b) W : ℤ) : ℚ) = levAt k fun i => c.p W (π i) := by
    rw [hlev]; simp only [levAt, Affine.evG, dAt, one_smul]; push_cast; ring
  have hnorm := cnorm_At hAD ho W hinj hC hsurj hG hπ0
  have hL' : 0 < levAt k fun i => c.p W (π i) := by rw [← hLeq]; exact_mod_cast hL
  have hpc := pos_comp_le c C nb pv hnb (mnbAt_ok k) hv hpos
  rw [hp]
  refine ⟨hL', (desc_At k (fun i => c.p W (π i)) hL').trans (le_trans (card_le_card fun i hi => ?_) hpc), ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hi ⊢
    rw [hpv _ (hC i)]; exact hi
  · refine sum_abs_le _ hL' le_rfl ?_
    rw [hnorm, ← hLeq]
    have : ((k + 1 : ℕ) : ℚ) = (C.card : ℚ) := by exact_mod_cast hcard
    rw [this]; exact hsm

/-- The small-fold test for a passing `D̃` candidate with affine node `node1`. -/
lemma smallT_Dt {C : Finset (Fin n)} {nb : Fin n → List (Fin n)} (hnb : NbOK c C nb) {W pv : Vec n}
    (hpv : ∀ l ∈ C, pv l = c.p W l) (hAD : AffData (GJ c C) (fun a => Ctx.marks C b a))
    (ho : c.node1 C (Ctx.marks C b) ∈ C)
    (hsm : cnorm c C (Ctx.marks C b) W ≤ 256 * (C.card : ℚ) * ((c.lev C (Ctx.marks C b) W : ℤ) : ℚ) ^ 2)
    (hL : 0 < c.lev C (Ctx.marks C b) W) (hpos : (C.filter fun l => 0 < pv l).card ≤ 4) {k : ℕ}
    {π : Option (Fin (k + 2)) → Fin n} {pos : Fin n → Option (Option (Fin (k + 2)))}
    (hv : VChk c C nb (gramZ (dtZ k)) (mnbDt k) π pos) (hmk : ∀ i, b (π i) = dDt k i)
    (hπ0 : π none = c.node1 C (Ctx.marks C b)) :
    smallT (levDt k fun i => pv (π i)) (lamOf (ωD k) fun j => pv (π (some j))) (k + 3) := by
  obtain ⟨hinj, hC, hsurj, hG⟩ := vchk_sound hnb (mnbDt_ok k) hv
  have hp : (fun i => pv (π i)) = fun i => c.p W (π i) := funext fun i => hpv _ (hC i)
  have hp' : (fun j => pv (π (some j))) = fun j => c.p W (π (some j)) := funext fun j => hpv _ (hC _)
  have hcard : k + 3 = C.card := by
    have h1 : Fintype.card (Option (Fin (k + 2))) = C.card := hv.1
    rw [Fintype.card_option, Fintype.card_fin] at h1; omega
  have hlev := lev_of_vchk hnb (mnbDt_ok k) hv hmk W
  have hLeq : ((c.lev C (Ctx.marks C b) W : ℤ) : ℚ) = levDt k fun i => c.p W (π i) := by
    rw [hlev]; unfold levDt Affine.evG; simp only [smul_eq_mul, Int.cast_neg, Int.cast_sum, Int.cast_mul]
  have hnorm := cnorm_Dt hAD ho W hinj hC hsurj hG hπ0
  have hL' : 0 < levDt k fun i => c.p W (π i) := by rw [← hLeq]; exact_mod_cast hL
  have hpc := pos_comp_le c C nb pv hnb (mnbDt_ok k) hv hpos
  rw [hp, hp']
  refine ⟨hL', (desc_Dt k (fun i => c.p W (π i)) hL').trans (le_trans (card_le_card fun i hi => ?_) hpc), ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hi ⊢
    rw [hpv _ (hC i)]; exact hi
  · refine sum_abs_le _ hL' (by omega) ?_
    rw [hnorm, ← hLeq]
    have : ((k + 3 : ℕ) : ℚ) = (C.card : ℚ) := by exact_mod_cast hcard
    rw [this]; exact hsm

/-- **Small affine folds on a run**: on the reordered list, the affine model attempt costs `O(m)`. -/
theorem aff_small (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) {W pv : Vec n} {Cl : List (Fin n)}
    {nb : Fin n → List (Fin n)} (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv)
    (hsmall : ¬ IsLarge c (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W)
    (hpos : ((Phase.comp c.G A j).filter fun l => 0 < pv l).card ≤ 4) :
    ∀ d₀ rest, reorderL (Phase.comp c.G A j) b Cl = d₀ :: rest → 10 ≤ (reorderL (Phase.comp c.G A j) b Cl).length →
      AffBr c (Phase.comp c.G A j) b (reorderL (Phase.comp c.G A j) b Cl) nb pv →
      (affModelsC2 c (Phase.comp c.G A j) nb (reorderL (Phase.comp c.G A j) b Cl) d₀ b pv).cost ≤
        836 * (reorderL (Phase.comp c.G A j) b Cl).length + 1732 := by
  intro d₀ rest hCl' h10 hbr
  set C := Phase.comp c.G A j with hCdef
  set Cl' := reorderL C b Cl with hCl'def
  have hB' := reorderL_blk hB b
  have hnb : NbOK c C nb := ⟨hB.nbr, hB.nbNodup⟩
  have hlen : Cl'.length = C.card := blk_length hB'
  have haff : ∀ l ∈ C, gb c.G b l = 0 := by
    have := gbtest_eq hgi hj hB'; rw [hbr.1] at this; simpa using this.symm
  have hL : 0 < c.lev C (Ctx.marks C b) W := by
    have := levL_eq hB'.nodup hB'.mem hB'.pv (Ctx.marks C b); rw [← this]; exact hbr.2.2
  obtain ⟨hAD, ho, hdo⟩ := affData_run hc hgi hj haff
  set o := c.node1 C (Ctx.marks C b) with hodef
  have hCl'o : Cl' = o :: Cl.erase o := reorderL_node1 hB.mem ho hdo
  have hd₀ : d₀ = o := by rw [hCl'o] at hCl'; exact (List.cons.inj hCl').1.symm
  have hbo : b d₀ = 1 := by rw [hd₀]; have := hdo; simp only [Ctx.marks, if_pos ho] at this; exact this
  have hd₀C : d₀ ∈ C := hd₀ ▸ ho
  have hsm : cnorm c C (Ctx.marks C b) W ≤ 256 * (C.card : ℚ) * ((c.lev C (Ctx.marks C b) W : ℤ) : ℚ) ^ 2 :=
    not_lt.1 hsmall
  have hm10 : 10 ≤ C.card := by omega
  have hlen' : (d₀ :: rest).length = C.card := by rw [← hCl']; exact hlen
  rw [hCl'] at h10 ⊢
  refine affModelsC2_cost_small c C nb (d₀ :: rest) d₀ b pv (fun hv hok => ?_) (fun hv hok => ?_)
  · exact smallT_At hnb hB.pv hAD ho hsm hL hpos hv hok.2 ((walkAt_head nb d₀ rest).trans hd₀)
  · have hC1 : ∀ i, candDt nb (d₀ :: rest) d₀ i ∈ C := (vchk_sound hnb (mnbDt_ok _) hv).2.1
    have hleaf : (nb d₀).length = 1 := by
      rcases aff_iso hc hgi hj haff hm10 with ⟨g, hg, hb1⟩ | ⟨g, hg⟩
      · exfalso
        have h1 := hok.2 (some ⟨1, by omega⟩)
        rw [hb1 _ (hC1 _)] at h1
        have hk : ¬ ((1 : ℕ) = 0 ∨ (d₀ :: rest).length - 3 ≤ 1) := by omega
        have h2 : dDt ((d₀ :: rest).length - 3) (some ⟨1, by omega⟩) = 2 := if_neg hk
        rw [h2] at h1; exact absurd h1 (by norm_num)
      · exact leaf_of_isoDt hnb rfl (by omega) hg hd₀C hbo
    exact smallT_Dt hnb hB.pv hAD ho hsm hL hpos hv hok.2 ((walkDt_head nb d₀ rest hleaf).trans hd₀)

/-- **Lemma 6.5 on the run**: if before the entrant's firing every other label of its component pairs
nonpositively and the entrant positively, then afterwards at most four labels of the component pair positively
(the entrant has at most four neighbours in the PSD block, PHASE Lemma 2.6). -/
theorem pos_le_four (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) {W pv : Vec n} {Cl : List (Fin n)}
    {nb : Fin n → List (Fin n)} (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv) {W₀ : Vec n}
    (hW : W = c.fire W₀ j) (hx : 0 < c.p W₀ j) (hle : ∀ l ∈ Phase.comp c.G A j, l ≠ j → c.p W₀ l ≤ 0) :
    ((Phase.comp c.G A j).filter fun l => 0 < c.p W l).card ≤ 4 := by
  set C := Phase.comp c.G A j
  have hnb : NbOK c C nb := ⟨hB.nbr, hB.nbNodup⟩
  have hjC : j ∈ C := Phase.self_mem_comp _ _ _
  have hdeg := blk_deg_le_four hc hgi hj hnb j hjC
  refine le_trans (card_le_card (t := (nb j).toFinset) fun l hl => ?_) ((List.toFinset_card_le _).trans hdeg)
  rw [mem_filter] at hl
  rw [List.mem_toFinset, hB.nbr j hjC]
  have hp : c.p W l = c.p W₀ l - c.p W₀ j * c.G j l := by
    rw [hW, Ctx.fire, p_fire_single]
  refine ⟨hl.1, fun hlj => ?_, fun hG => ?_⟩
  · subst hlj
    rw [hp, hc.diag] at hl; nlinarith [hl.2]
  · rw [hp, hG, mul_zero, sub_zero] at hl
    have := hle l hl.1 (fun e => by subst e; rw [hc.diag] at hG; exact absurd hG (by norm_num))
    omega

end QuiverMutation.SimpleDesc.EvictSort5
