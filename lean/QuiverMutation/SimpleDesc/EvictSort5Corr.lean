import QuiverMutation.SimpleDesc.PhaseCorr

/-!
# LEVICT step 5: the correction count of the rounded fold in terms of the block size

`Phase.fold_corr_bound` (`PHASE-PROOF.md` §4.3) bounds the positive set after the rounded fold by `96 n²`; its proof
gives `96 |C|²` (`Nset_fold_bound` on the block). This file repeats that proof with the block-size bound, used for
the step-5 costs of LEVICT (`LEVICT-PROOF.md` §8.1).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset UGFinite Affine

variable {n : ℕ} {c : Ctx n}

/-- **The correction count (§4.3), in terms of the block size** (copy of `fold_corr_bound` with the bound `96 |C|²`). At a fold, the corrections start from a functional whose positive set has
at most `96 n²` elements. -/
theorem fold_corr_bound_card (hc : CtxOK c) {A : Finset (Fin n)} {b : Vec n} {j : Fin n} (hgi : GI c A b)
    (hj : j ∈ A) (haff : ∀ l ∈ comp c.G A j, gb c.G b l = 0) {W : Vec n}
    (hL : 0 < c.lev (comp c.G A j) (Ctx.marks (comp c.G A j) b) W) :
    (Nset (GJ c (comp c.G A j))
      (qW c (comp c.G A j) (W + c.foldT (comp c.G A j) (Ctx.marks (comp c.G A j) b) W))).Finite ∧
    (Nset (GJ c (comp c.G A j))
      (qW c (comp c.G A j) (W + c.foldT (comp c.G A j) (Ctx.marks (comp c.G A j) b) W))).ncard ≤
      96 * (comp c.G A j).card ^ 2 := by
  classical
  set C := comp c.G A j with hCdef
  set d := Ctx.marks C b with hddef
  set L := c.lev C d W with hLdef
  have hCA : C ⊆ A := comp_subset _ _ hj
  have hAS := hgi.ok.inS
  have hob := hc.obtA hAS
  have hM := gcm_gcmOn c.gsym (fun l _ => hc.diag l) hob
  have hAB : AffB (gcmOn c.G A) C d :=
    affine_marks c.gsym hc.diag hob hgi.below hgi.ok.pos hgi.ok.zero hgi.stab hj haff
  have hAD := affData_of_affB hc hCA hAS hAB
  have hCne : C.Nonempty := ⟨j, self_mem_comp _ _ _⟩
  obtain ⟨ho, hdo⟩ := node1_spec (c := c) (exists_mark_one hM hAB hCne)
  set o := c.node1 C d with hodef
  set F := c.delList C d with hFdef
  have hFnd : F.Nodup := delList_nodup
  have hmemF : ∀ l, l ∈ F ↔ l ∈ C ∧ l ≠ o := fun l => mem_delList
  -- `G d = 0` on `C`
  have hGd : ∀ a ∈ C, ∑ l, d l * c.G l a = 0 := fun a ha => by
    have := hAB.null a ha
    rw [gv_gcmOn c.G A (fun l hl => hAB.supp l (fun h => hl (hCA h))) (hCA ha)] at this
    unfold gb at this
    rw [← this]; exact sum_congr rfl fun l _ => by rw [c.gsym]; ring
  set k := F.length
  set Mq : Fin k → Fin k → ℚ := fun a b => (c.G (F.get a) (F.get b) : ℚ)
  set r : Fin k → ℚ := fun a => (c.p W (F.get a) : ℚ)
  set w := Affine.gsolve k Mq r
  have hinj : Inj Mq := by
    intro x hx
    set D : ℕ := ∏ j, (x j).den with hD
    have hDpos : 0 < D := Finset.prod_pos fun j _ => (x j).den_pos
    have hint : ∀ j, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * x j := by
      intro j
      have hd : (x j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      obtain ⟨c', hc'⟩ := hd
      refine ⟨(x j).num * c', ?_⟩
      rw [hc']; push_cast
      rw [show ((x j).den : ℚ) * c' * x j = c' * ((x j).den * x j) by ring, Rat.den_mul_eq_num]; ring
    choose y hy using hint
    have hrow : ∀ a, ∑ b : Fin k, c.G (F.get a) (F.get b) * y b = 0 := fun a => by
      have h1 := hx a
      have h2 : ((∑ b : Fin k, c.G (F.get a) (F.get b) * y b : ℤ) : ℚ) = (D : ℚ) * ∑ b, Mq a b * x b := by
        push_cast; rw [Finset.mul_sum]
        exact sum_congr rfl fun b _ => by rw [hy b]; simp only [Mq]; ring
      rw [h1, mul_zero] at h2
      exact_mod_cast h2
    set X : Vec n := fun l => ∑ a : Fin k, if F.get a = l then y a else 0
    have hXget : ∀ a, X (F.get a) = y a := fun a => push_get F hFnd y a
    have hXout : ∀ l, l ∉ F → X l = 0 := fun l hl => push_out F y hl
    have hQ0 : Q c.G X X = 0 := by
      unfold Q
      rw [sum_get_eq F hFnd _ (fun l hl => by rw [hXout l hl]; simp)]
      refine sum_eq_zero fun a _ => ?_
      rw [sum_get_eq F hFnd _ (fun l hl => by rw [hXout l hl]; simp)]
      simp only [hXget, mul_assoc, ← Finset.mul_sum]
      rw [hrow a, mul_zero]
    set x' : C → ℤ := fun a => X a
    have hext : extC C x' = X := funext fun l => by
      by_cases hl : l ∈ C
      · simp [extC, hl, x']
      · simp only [extC, hl, dite_false]
        exact (hXout l (fun h => hl ((hmemF l).1 h).1)).symm
    have hQ' : Q (GJ c C) x' x' = 0 := by rw [Q_GJ, hext, hQ0]
    have hx'0 : x' = 0 := by
      by_contra hne
      have := hAD.proper x' hne ⟨⟨o, ho⟩, hXout o (fun h => ((hmemF o).1 h).2 rfl)⟩
      omega
    funext b
    have h1 : X (F.get b) = 0 := by
      have := congrFun hx'0 ⟨F.get b, ((hmemF _).1 (List.get_mem F b)).1⟩
      simpa [x'] using this
    rw [hXget] at h1
    have := hy b
    rw [h1] at this
    have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
    simp only [Int.cast_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hD0
  have hw : ∀ a, ∑ b, Mq a b * w b = r a := gsolve_spec k Mq r hinj
  -- the rounded coefficients
  have hf_get : ∀ a : Fin k, c.fvec C d W (F.get a) = roundQ (w a / (L : ℚ)) := fun a => by
    simp only [Ctx.fvec]
    rw [find_get F hFnd a]
  have hf_out : ∀ l, l ∉ F → c.fvec C d W l = 0 := fun l hl => by
    simp only [Ctx.fvec]
    rw [find_none F hl]
  set f := c.fvec C d W
  -- the error vector `z`
  set z : Fin n → ℚ := fun l => ∑ a : Fin k, if F.get a = l then (w a - L * (roundQ (w a / L) : ℚ)) else 0
  have hzget : ∀ a, z (F.get a) = w a - L * (f (F.get a) : ℚ) := fun a => by
    rw [hf_get]; exact push_get F hFnd _ a
  have hzout : ∀ l, l ∉ F → z l = 0 := fun l hl => push_out F _ hl
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  have hzabs : ∀ l, |z l| ≤ (L : ℚ) / 2 := fun l => by
    by_cases hl : l ∈ F
    · obtain ⟨a, rfl⟩ := List.mem_iff_get.1 hl
      rw [hzget, hf_get]; exact abs_sub_round _ hLq
    · rw [hzout l hl]; simp; positivity
  -- the starting functional of the corrections
  set q0 : Fin n → ℤ := fun a => c.p (W + c.foldT C d W) a
  obtain ⟨cc, hcc⟩ : ∃ cc : ℤ, c.foldT C d W = L • f + cc • d := ⟨_, rfl⟩
  have hq1 : ∀ a ∈ C, q0 a = c.p W a - L * ∑ l, f l * c.G l a := fun a ha => by
    simp only [q0]
    rw [hcc, p_add]
    have h1 : ∑ l, (L • f + cc • d) l * c.G l a = L * ∑ l, f l * c.G l a + cc * ∑ l, d l * c.G l a := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [h1, hGd a ha]; ring
  have hGdC : ∀ l ∈ C, ∑ a ∈ C, c.G l a * d a = 0 := fun l hl => by
    have := hGd l hl
    rw [← sum_subset (subset_univ C) (fun x _ hx => by rw [hAB.supp x hx, zero_mul])] at this
    rw [← this]; exact sum_congr rfl fun x _ => by rw [c.gsym]; ring
  have hq2 : ∀ a ∈ F, (q0 a : ℚ) = ∑ l, (c.G a l : ℚ) * z l := fun a ha => by
    obtain ⟨ia, rfl⟩ := List.mem_iff_get.1 ha
    have haC := ((hmemF _).1 ha).1
    rw [hq1 _ haC]
    rw [sum_get_eq F hFnd (fun l => (c.G (F.get ia) l : ℚ) * z l) (fun l hl => by
      simp only; rw [hzout l hl, mul_zero])]
    simp only [hzget, mul_sub, sum_sub_distrib]
    have e1 : ∑ x : Fin k, (c.G (F.get ia) (F.get x) : ℚ) * w x = c.p W (F.get ia) := hw ia
    have e2 : ∑ x : Fin k, (c.G (F.get ia) (F.get x) : ℚ) * (L * (f (F.get x) : ℚ)) =
        L * ∑ l, (f l : ℚ) * c.G l (F.get ia) := by
      rw [sum_get_eq F hFnd (fun l => (f l : ℚ) * c.G l (F.get ia)) (fun l hl => by
        simp only; rw [hf_out l hl]; simp)]
      rw [Finset.mul_sum]; exact sum_congr rfl fun x _ => by rw [c.gsym]; ring
    rw [e1, e2]; push_cast; ring
  have hq3 : ∑ a ∈ C, d a * q0 a = -L := by
    have e : ∀ a ∈ C, d a * q0 a = d a * c.p W a - L * ∑ l, f l * (c.G l a * d a) := fun a ha => by
      rw [hq1 a ha, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1; exact sum_congr rfl fun l _ => by ring
    rw [sum_congr rfl e, sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have e1 : ∑ a ∈ C, d a * c.p W a = -L := by simp only [hLdef, Ctx.lev]; ring
    have e2 : ∑ l, ∑ a ∈ C, f l * (c.G l a * d a) = 0 := sum_eq_zero fun l _ => by
      rw [← Finset.mul_sum]
      by_cases hl : l ∈ F
      · rw [hGdC l ((hmemF l).1 hl).1, mul_zero]
      · rw [hf_out l hl, zero_mul]
    rw [e1, e2]; ring
  have hq4 : ∑ a ∈ C, (d a : ℚ) * ∑ l, (c.G a l : ℚ) * z l = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_eq_zero fun l _ => ?_
    by_cases hl : l ∈ F
    · have := hGdC l ((hmemF l).1 hl).1
      have h' : ∑ a ∈ C, (d a : ℚ) * ((c.G a l : ℚ) * z l) = (∑ a ∈ C, c.G l a * d a : ℤ) * z l := by
        push_cast; rw [Finset.sum_mul]; exact sum_congr rfl fun a _ => by rw [c.gsym]; ring
      rw [h', this]; simp
    · simp [hzout l hl]
  have hq5 : (q0 o : ℚ) = ∑ l, (c.G o l : ℚ) * z l - L := by
    have h3 : ∑ a ∈ C, (d a : ℚ) * q0 a = -L := by exact_mod_cast hq3
    rw [← add_sum_erase _ _ ho] at h3 hq4
    have e : ∑ a ∈ C.erase o, (d a : ℚ) * q0 a = ∑ a ∈ C.erase o, (d a : ℚ) * ∑ l, (c.G a l : ℚ) * z l :=
      sum_congr rfl fun a ha => by
        rw [hq2 a ((hmemF a).2 ⟨mem_of_mem_erase ha, ne_of_mem_erase ha⟩)]
    rw [e, hdo] at h3
    rw [hdo] at hq4
    push_cast at h3 hq4
    linarith
  -- transfer to the subtype
  set q' : C → ℤ := qW c C (W + c.foldT C d W)
  set z' : C → ℚ := fun a => z a
  have hzC : ∀ l, l ∉ C → z l = 0 := fun l hl => hzout l (fun h => hl ((hmemF l).1 h).1)
  have hq' : ∀ a : C, (q' a : ℚ) = ∑ b : C, (GJ c C a b : ℚ) * z' b - if a = ⟨o, ho⟩ then (L : ℚ) else 0 := by
    intro a
    have hs : ∑ b : C, (GJ c C a b : ℚ) * z' b = ∑ l, (c.G a l : ℚ) * z l :=
      (sum_coe_sub C (fun l => (c.G a l : ℚ) * z l) (fun l hl => by simp only; rw [hzC l hl, mul_zero])).symm
    rw [hs]
    by_cases hao : a = ⟨o, ho⟩
    · rw [if_pos hao, hao]; exact hq5
    · rw [if_neg hao, sub_zero]
      have hao' : (a : Fin n) ≠ o := fun h => hao (Subtype.ext h)
      exact hq2 a ((hmemF a).2 ⟨a.2, hao'⟩)
  have hlev : evG q' (fun a => d a) = -L := by
    rw [evG_int]
    rw [← hq3, ← Finset.sum_coe_sort C]
    rfl
  have hδ6 : ∀ a : C, d a ≤ 6 := fun a => (AffClass.affB_bound hM hAB hCne).2 a
  obtain ⟨hfin, hcard⟩ := Nset_fold_bound hAD hδ6 (o := ⟨o, ho⟩) hdo hL hlev z' (fun b => hzabs b) hq'
  refine ⟨hfin, hcard.trans ?_⟩
  rw [Fintype.card_coe]; omega

end QuiverMutation.SimpleDesc.Phase
