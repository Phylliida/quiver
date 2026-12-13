import QuiverMutation.SimpleDesc.PhaseSound
import QuiverMutation.SimpleDesc.PhaseEnd
import QuiverMutation.SimpleDesc.Valid

/-!
# PHASE: the rounded fold returns the sorted total (`PHASE-PROOF.md` Theorem 4.1)

On an affine component `C` with level `−L < 0`, the fold adds `t⁰` (the total of the translation `T_f`, a word in
the reflections of `C`) and then sorts by corrections. Hence the total added by the whole fold is the sorted total
of the starting pairings (`fold_endTot`): in particular it is nonnegative and supported on `C`, for every
integral `f`.

* `corr_sort`: the corrections are a sort.
* `group_play`: an element of the group of the reflections of `C` acts on the target as a play of letters.
* `fold_formula`, `fold_mem`: the target after `t⁰` is `T_f` of the target, `T_f` in that group.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset Affine

variable {n : ℕ}

/-- The pairings on `C` as a block functional. -/
def qW (c : Ctx n) (C : Finset (Fin n)) (W : Vec n) : C → ℤ := fun a => c.p W a

lemma p_add (c : Ctx n) (W t : Vec n) (j : Fin n) : c.p (W + t) j = c.p W j - ∑ l, t l * c.G l j := by
  simp only [Ctx.p, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

lemma qW_fire (c : Ctx n) (C : Finset (Fin n)) (W : Vec n) {i : Fin n} (hi : i ∈ C)
    (hsym : ∀ a b, c.G a b = c.G b a) : qW c C (c.fire W i) = fireG (GJ c C) (qW c C W) ⟨i, hi⟩ := by
  funext a
  simp only [qW, Ctx.fire, fireG, GJ, smul_eq_mul]
  rw [p_add]
  simp [ev, Pi.single_apply, hsym a i]
  ring

/-- **The corrections are a sort** of the pairings on `C`. -/
lemma corr_sort (c : Ctx n) (C : Finset (Fin n)) (hsym : ∀ a b, c.G a b = c.G b a) :
    ∀ (k : ℕ) (W W' : Vec n), c.corrLoop C k W = some W' →
      EndTot (GJ c C) (qW c C W) (fun a => W' a - W a) ∧ ∀ l, l ∉ C → W' l = W l
  | 0, _, _, h => by simp [Ctx.corrLoop] at h
  | k + 1, W, W', h => by
    unfold Ctx.corrLoop at h
    split at h
    · rename_i hnone
      simp only [Option.some.injEq] at h; subst h
      refine ⟨⟨[], ⟨trivial, fun a => ?_⟩, by funext a; simp [regG]⟩, fun _ _ => rfl⟩
      have := List.find?_eq_none.1 hnone a (List.mem_finRange _)
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at this
      exact this a.2
    · rename_i l hl
      have hl' := List.find?_some hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl'
      obtain ⟨hlC, hpos⟩ := hl'
      obtain ⟨⟨w, hw, hR⟩, hoff⟩ := corr_sort c C hsym k _ W' h
      rw [qW_fire c C W hlC hsym] at hw hR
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

lemma extC_add_single (C : Finset (Fin n)) (u : C → ℤ) (a : C) (v : ℤ) :
    extC C (u + Pi.single a v) = extC C u + v • ev (a : Fin n) := by
  have : u + Pi.single a v = u - (-v) • UGFinite.e a := by
    funext x; simp [UGFinite.e, Pi.single_apply]
  rw [this, extC_sub_smul]; simp [sub_eq_add_neg]

/-- The reflections of `C` (and `0` elsewhere). -/
def gsJ (Mt : Mat n) (C : Finset (Fin n)) : Fin n → Vec n := fun i => if i ∈ C then col Mt i else 0

section Frame

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hF : FInv U h₀ c.E c.h Mt)
include hU hF

/-- **Group elements act as plays.** -/
lemma group_play {C : Finset (Fin n)} {P : Mat n} (hP : IsWgen (U + Uᵀ) (gsJ Mt C) P) (Yh : Vec n) :
    ∃ E : List C, (∀ a : C, playG (GJ c C) (fun a => bil (U + Uᵀ) (col Mt a) Yh) E a =
        bil (U + Uᵀ) (col Mt a) (P *ᵥ Yh)) ∧
      Yh - P *ᵥ Yh = Mt *ᵥ extC C (regG (GJ c C) (fun a => bil (U + Uᵀ) (col Mt a) Yh) E) := by
  have hS := isCartanLike_sym hU
  have hcol : ∀ a i : Fin n, bil (U + Uᵀ) (col Mt a) (col Mt i) = c.G a i := fun a i => by
    rw [← mulVec_ev, ← mulVec_ev, ← hF.pr_eq, pr_ev_ev]; rfl
  induction hP with
  | one =>
    refine ⟨[], fun a => by simp, ?_⟩
    have : extC C (regG (GJ c C) (fun a => bil (U + Uᵀ) (col Mt a) Yh) []) = 0 := by
      funext l; simp [extC, regG]
    rw [this]; simp
  | @mul i P' _ ih =>
    obtain ⟨E, hplay, hdiff⟩ := ih
    by_cases hi : i ∈ C
    · refine ⟨E ++ [⟨i, hi⟩], fun a => ?_, ?_⟩
      · rw [playG_append, playG_cons, playG_nil]
        simp only [fireG, GJ, smul_eq_mul, hplay]
        rw [← mulVec_mulVec, gsJ, if_pos hi, reflMat_mulVec, bilS_sub_r, bilS_smul_r, hcol]
        ring
      · rw [regG_append, extC_add_single, mulVec_add, ← hdiff, hplay, ← mulVec_mulVec, gsJ, if_pos hi,
          reflMat_mulVec, mulVec_smul, mulVec_ev]
        abel
    · have h0 : reflMat (U + Uᵀ) (gsJ Mt C i) = 1 := by rw [gsJ, if_neg hi, reflMat_zero]
      rw [h0, Matrix.one_mul]
      exact ⟨E, hplay, hdiff⟩

variable {x : Fin n} (hc : choosePair c.E c.h = some (x, c.y))
include hc

section Comp

variable {A : Finset (Fin n)} {b : Vec n} {j : Fin n} (hG : GrowOK c A b) (hj : j ∈ A)
  (haff : ∀ l ∈ comp c.G A j, gb c.G b l = 0)
include hG hj haff

/-- The translation of the fold lies in every product-closed set containing the reflections of `C`. -/
lemma fold_mem {Gp : Mat n → Prop} (h1 : Gp 1) (hmul : ∀ M N, Gp M → Gp N → Gp (M * N))
    (hgen : ∀ a ∈ comp c.G A j, Gp (reflMat (U + Uᵀ) (col Mt a))) (W : Vec n) :
    Gp (trM (U + Uᵀ) (Mt *ᵥ Ctx.marks (comp c.G A j) b)
      (Mt *ᵥ c.fvec (comp c.G A j) (Ctx.marks (comp c.G A j) b) W)
      ((Mt *ᵥ c.fvec (comp c.G A j) (Ctx.marks (comp c.G A j) b) W) ⬝ᵥ
        (U *ᵥ (Mt *ᵥ c.fvec (comp c.G A j) (Ctx.marks (comp c.G A j) b) W)))) := by
  have hS := isCartanLike_sym hU
  set C := comp c.G A j
  set d := Ctx.marks C b
  set f := c.fvec C d W with hf
  have hfs : ∀ l, l ∉ C → f l = 0 := fun l hl => by
    by_contra h; exact hl (fvec_supp c C d W h)
  have := trM_mem hS (Gp := Gp) h1 hmul (γ := col Mt) (dh := Mt *ᵥ d) (J := C)
    (hq := fun v => v ⬝ᵥ (U *ᵥ v)) (hq_add hU hF hc) (fun u => by simp [mulVec_neg])
    (fun i _ => by
      have h2 := (hF.mv.root i).bil_self hS
      rw [bil_self_eq hU hF hc] at h2
      show col Mt i ⬝ᵥ (U *ᵥ col Mt i) = 1
      omega)
    (fun i _ => (hF.mv.root i).bil_self hS) (fun i hi => bil_col_d hU hF hc hG hj haff hi)
    (bil_d_d hU hF hc hG hj haff) hgen (fun i hi => refl_e_add_d hU hF hc hG hj haff hmul hgen hi) _ f hfs rfl
  rwa [← mulVec_eq_sum_col] at this

/-- The target after the translation part of the fold is `T_f` of the target. -/
lemma fold_formula (W : Vec n) :
    Mt *ᵥ (ev c.y - (W + c.foldT (comp c.G A j) (Ctx.marks (comp c.G A j) b) W)) =
      trM (U + Uᵀ) (Mt *ᵥ Ctx.marks (comp c.G A j) b)
        (Mt *ᵥ c.fvec (comp c.G A j) (Ctx.marks (comp c.G A j) b) W)
        ((Mt *ᵥ c.fvec (comp c.G A j) (Ctx.marks (comp c.G A j) b) W) ⬝ᵥ
          (U *ᵥ (Mt *ᵥ c.fvec (comp c.G A j) (Ctx.marks (comp c.G A j) b) W))) *ᵥ (Mt *ᵥ (ev c.y - W)) := by
  set C := comp c.G A j with hC
  set d := Ctx.marks C b with hd
  set f := c.fvec C d W with hf
  have hfs : ∀ l, l ∉ C → f l = 0 := fun l hl => by
    by_contra h; exact hl (fvec_supp c C d W h)
  have hds : ∀ l, l ∉ C → d l = 0 := fun l hl => by simp [hd, Ctx.marks, hl]
  set q := (Mt *ᵥ f) ⬝ᵥ (U *ᵥ (Mt *ᵥ f)) with hq
  rw [trM_mulVec]
  set v := Mt *ᵥ (ev c.y - W) with hvdef
  have hL' : c.lev C d W = -bil (U + Uᵀ) (Mt *ᵥ d) v := by
    unfold Ctx.lev; rw [← pair_eq hU hF]; congr 1
    exact Finset.sum_subset (Finset.subset_univ C) (fun l _ hl => by rw [hds l hl, zero_mul])
  have hpf : ∑ l ∈ C, c.p W l * f l = bil (U + Uᵀ) (Mt *ᵥ f) v := by
    rw [← pair_eq hU hF, ← Finset.sum_subset (Finset.subset_univ C) (fun l _ hl => by rw [hfs l hl, zero_mul])]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h1 : pr c.E f f = ∑ l ∈ C, ∑ m ∈ C, f l * c.G l m * f m := by
    rw [← pr_lin, ← Finset.sum_subset (Finset.subset_univ C) (fun l _ hl => by rw [hfs l hl, zero_mul])]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pr_symm, pr_ev_left, Finset.mul_sum,
      ← Finset.sum_subset (Finset.subset_univ C) (fun m _ hm => by rw [hfs m hm]; ring)]
    exact Finset.sum_congr rfl fun m _ => by simp only [Ctx.G]; ring
  have hff : (∑ l ∈ C, ∑ m ∈ C, f l * c.G l m * f m) / 2 = q := by
    rw [← h1, hF.pr_eq, bil_self_eq hU hF hc]; omega
  unfold Ctx.foldT
  dsimp only
  rw [← hf, hL', hpf, hff, sub_add_eq_sub_sub, mulVec_sub, ← hvdef, mulVec_add, mulVec_smul, mulVec_smul]
  ext r
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Theorem 4.1 (value form).** The total added by the rounded fold is the sorted total of the pairings on
`C`; it vanishes off `C`. -/
theorem fold_endTot {W W' : Vec n} {k : ℕ} (hlev : 0 < c.lev (comp c.G A j) (Ctx.marks (comp c.G A j) b) W)
    (hcorr : c.corrLoop (comp c.G A j) k (W + c.foldT (comp c.G A j) (Ctx.marks (comp c.G A j) b) W) = some W') :
    EndTot (GJ c (comp c.G A j)) (qW c (comp c.G A j) W) (fun a => W' a - W a) ∧
      ∀ l, l ∉ comp c.G A j → W' l = W l := by
  have hS := isCartanLike_sym hU
  set C := comp c.G A j with hC
  set d := Ctx.marks C b with hd
  have hsym : ∀ a b, c.G a b = c.G b a := gsymm hU hF hc
  have hAD := affData_comp hU hF hc hG hj haff
  set W₁ := W + c.foldT C d W with hW₁
  -- the translation as a play
  have hgen : ∀ a ∈ C, IsWgen (U + Uᵀ) (gsJ Mt C) (reflMat (U + Uᵀ) (col Mt a)) := fun a ha => by
    have := IsWgen.gen (S := U + Uᵀ) (gs := gsJ Mt C) a
    rwa [gsJ, if_pos ha] at this
  have hT := fold_mem hU hF hc hG hj haff IsWgen.one (fun M N hM hN => hM.comp hN) hgen W
  obtain ⟨E, hplay, hdiff⟩ := group_play hU hF (c := c) hT (Mt *ᵥ (ev c.y - W))
  rw [← fold_formula hU hF hc hG hj haff] at hplay hdiff
  have hq0 : (fun a : C => bil (U + Uᵀ) (col Mt a) (Mt *ᵥ (ev c.y - W))) = qW c C W := by
    funext a; rw [qW, p_eq hU hF]
  rw [hq0] at hplay hdiff
  have hplay' : playG (GJ c C) (qW c C W) E = qW c C W₁ := by
    funext a; rw [hplay a, qW, p_eq hU hF]
  -- the translation total is `foldT`
  have hfoldT : c.foldT C d W = extC C (regG (GJ c C) (qW c C W) E) := by
    apply mulVec_inj_of_moveInv hF.mv
    rw [← hdiff]
    simp only [← hC, ← hd, mulVec_sub, mulVec_add]; abel
  obtain ⟨hend, hoff⟩ := corr_sort c C hsym k W₁ W' hcorr
  rw [← hplay'] at hend
  have hlev' : evG (qW c C W) (fun a : C => b a) < 0 := by
    have : evG (qW c C W) (fun a : C => b a) = -c.lev C d W := by
      unfold Ctx.lev evG
      simp only [neg_neg, smul_eq_mul, qW]
      rw [← Finset.sum_coe_sort C (fun l => d l * c.p W l)]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [hd, Ctx.marks, a.2]
    rw [this]; omega
  have htot := pre_word hAD E (qW c C W) _ hlev' hend
  have hfoldT0 : ∀ l, l ∉ C → c.foldT C d W l = 0 := fun l hl => by
    rw [hfoldT]; simp [extC, hl]
  refine ⟨?_, fun l hl => by rw [hoff l hl, hW₁, Pi.add_apply, hfoldT0 l hl, add_zero]⟩
  convert htot using 1
  funext a
  have h1 := congrFun hfoldT a
  simp only [extC, a.2, dif_pos, Subtype.coe_eta] at h1
  simp only [Pi.add_apply, hW₁] at h1 ⊢
  rw [← h1]; ring

end Comp

end Frame

end QuiverMutation.SimpleDesc.Phase
