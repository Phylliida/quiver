import QuiverMutation.SimpleDesc.PhaseLegal

/-!
# PHASE soundness on every input (`PHASE-PROOF.md` §6, Theorem 0.3 item 2)

* `refl_mem_S`: on an affine component every nonnegative norm-2 vector gives a reflection in the group of the
  columns `≠ y` (descent, the argument of `Affine.descent`), in particular `e_i + d`.
* `legal_affOp`: the affine operation keeps the target legal: the fallback by `string_mem`, the rounded fold by
  `trM_mem` (for every integral `f`) and the corrections as simple firings.
* `elemOK_sound`, `stepPh_frame`: one outer iteration preserves SDESC's frame invariant `FInv`.
* **`descendPh_sound`**: the conclusion of `SimpleDesc.descend_sound` for PHASE.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ}

lemma extC_add (C : Finset (Fin n)) (u v : C → ℤ) : extC C (u + v) = extC C u + extC C v := by
  funext l; by_cases h : l ∈ C <;> simp [extC, h]

lemma extC_sub_smul (C : Finset (Fin n)) (u : C → ℤ) (k : ℤ) (a : C) :
    extC C (u - k • UGFinite.e a) = extC C u - k • ev (a : Fin n) := by
  funext l
  by_cases h : l ∈ C
  · simp only [extC, h, dif_pos, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, UGFinite.e, ev, Pi.single_apply]
    congr 2
    by_cases hl : l = a
    · subst hl; simp
    · have : (⟨l, h⟩ : C) ≠ a := fun e => hl (by rw [← e])
      simp [hl, this]
  · have : l ≠ a := fun e => h (e ▸ a.2)
    simp [extC, h, ev, Pi.single_apply, this]

lemma extC_e (C : Finset (Fin n)) (a : C) : extC C (UGFinite.e a) = ev (a : Fin n) := by
  have := extC_sub_smul C 0 (-1) a
  have h0 : extC C 0 = 0 := by funext l; simp [extC]
  simpa [h0] using this

lemma mulVec_eq_sum_col (Mt : Mat n) (f : Vec n) : Mt *ᵥ f = ∑ i, f i • col Mt i := by
  ext r; simp [mulVec, dotProduct, col, Finset.sum_apply, mul_comm]

lemma fvec_supp (c : Ctx n) (J : Finset (Fin n)) (d W : Vec n) {l : Fin n} (hl : c.fvec J d W l ≠ 0) : l ∈ J := by
  unfold Ctx.fvec at hl
  split at hl
  · rename_i a ha
    have h1 := List.find?_some ha
    simp only [decide_eq_true_eq] at h1
    have h2 : (c.delList J d).get a ∈ c.delList J d := List.get_mem _ _
    rw [h1] at h2
    unfold Ctx.delList at h2
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h2
    exact h2.2.1
  · exact absurd rfl hl

lemma find_mem {J : Finset (Fin n)} {g : Fin n → ℤ} (h : ¬ ∀ l ∈ J, g l ≤ 0) (d : Fin n) :
    ((List.finRange n).find? (fun l => decide (l ∈ J) && decide (0 < g l))).getD d ∈ J := by
  push Not at h
  obtain ⟨l, hl, hg⟩ := h
  rcases hf : (List.finRange n).find? (fun l => decide (l ∈ J) && decide (0 < g l)) with _ | i
  · have := List.find?_eq_none.1 hf l (List.mem_finRange l)
    simp [hl, hg] at this
  · have := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    simpa using this.1

lemma hcheck_cases (H v : ℤ) : (hcheck H v = .cont ∧ 0 < v) ∨
    (∃ ε, hcheck H v = .stop ε ∧ (ε = 1 ∨ ε = -1) ∧ 0 < ε * v) ∨ hcheck H v = .rej := by
  unfold hcheck
  split_ifs with h1 h2 h3 h4
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl ⟨-1, rfl, Or.inr rfl, by omega⟩)
  · exact Or.inr (Or.inl ⟨1, rfl, Or.inl rfl, by omega⟩)
  · exact Or.inl ⟨rfl, by omega⟩

/-- The soundness invariant inside a call. -/
def SP (U Mt : Mat n) (c : Ctx n) (_A : Finset (Fin n)) (W : Vec n) : Prop := Legal U Mt c.y W ∧ 0 < c.ht W

/-- The soundness end condition of a call. -/
def SQ (U Mt : Mat n) (c : Ctx n) (W : Vec n) (ε : ℤ) : Prop :=
  Legal U Mt c.y W ∧ (ε = 1 ∨ ε = -1) ∧ 0 < ε * c.ht W

lemma chk_sound {U Mt : Mat n} {c : Ctx n} {W : Vec n} (hL : Legal U Mt c.y W) (A : Finset (Fin n)) :
    POk (SP U Mt c) (fun _ => SP U Mt c ∅) (SQ U Mt c) True A (c.chk W) := by
  unfold Ctx.chk
  rcases hcheck_cases c.H (c.ht W) with ⟨h, hp⟩ | ⟨ε, h, hε, hp⟩ | h <;> rw [h]
  · exact ⟨hL, hp⟩
  · exact ⟨hL, hε, hp⟩
  · trivial

section Frame

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hF : FInv U h₀ c.E c.h Mt) {x : Fin n} (hc : choosePair c.E c.h = some (x, c.y))
include hU hF hc

/-- The ghost image of a reflected block vector. -/
lemma mulVec_extC_refl (C : Finset (Fin n)) (i : C) (u : C → ℤ) :
    Mt *ᵥ extC C (UGFinite.refl (GJ c C) i u) = reflMat (U + Uᵀ) (col Mt i) *ᵥ (Mt *ᵥ extC C u) := by
  rw [UGFinite.refl, extC_sub_smul, reflMat_mulVec, bil_col_ext hU hF hc, UGFinite.Q_e_left, mulVec_sub, mulVec_smul,
    mulVec_ev]
  rfl

/-- **Descent**: every nonnegative norm-2 vector of an affine component gives a reflection in the group of the
columns `≠ y`. -/
lemma refl_mem_S {Gp : Mat n → Prop} (hmul : ∀ M N, Gp M → Gp N → Gp (M * N)) {C : Finset (Fin n)}
    {δ : C → ℤ} (hAD : Affine.AffData (GJ c C) δ) (hgen : ∀ a ∈ C, Gp (reflMat (U + Uᵀ) (col Mt a))) :
    ∀ (N : ℕ) (u : C → ℤ), u ∈ UGFinite.S (GJ c C) → (∑ a, u a).toNat = N →
      Gp (reflMat (U + Uᵀ) (Mt *ᵥ extC C u)) := by
  have hS := isCartanLike_sym hU
  have hG := hAD.gcm
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro z hz hN
  by_cases hsimple : ∃ a, z = UGFinite.e a
  · obtain ⟨a, rfl⟩ := hsimple
    rw [extC_e, mulVec_ev]; exact hgen a a.2
  push Not at hsimple
  have hQs : UGFinite.Q (GJ c C) z z = ∑ i, z i * UGFinite.Q (GJ c C) (UGFinite.e i) z := by
    simp only [UGFinite.Q_e_left]
    unfold UGFinite.Q
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨i, hi⟩ : ∃ i, 0 < z i * UGFinite.Q (GJ c C) (UGFinite.e i) z := by
    by_contra hcn; push Not at hcn
    have h1 : UGFinite.Q (GJ c C) z z ≤ 0 := by rw [hQs]; exact Finset.sum_nonpos fun i _ => hcn i
    rw [hz.2] at h1; norm_num at h1
  have hzi : 0 < z i := by
    by_contra hcn; push Not at hcn
    have := mul_nonpos_of_nonpos_of_nonneg hcn (show (0 : ℤ) ≤ UGFinite.Q (GJ c C) (UGFinite.e i) z by
      by_contra hq; push Not at hq; nlinarith [hz.1 i])
    linarith
  have hQ : 0 < UGFinite.Q (GJ c C) (UGFinite.e i) z := by
    by_contra hcn; push Not at hcn; nlinarith
  obtain ⟨hm, -⟩ := Affine.refl_mem_aff hAD hz (hsimple i)
  have hsum : ∑ j, UGFinite.refl (GJ c C) i z j = ∑ j, z j - UGFinite.Q (GJ c C) (UGFinite.e i) z := by
    simp only [UGFinite.refl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, UGFinite.e,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hnn : 0 ≤ ∑ j, UGFinite.refl (GJ c C) i z j := Finset.sum_nonneg fun j _ => hm.1 j
  have hIH := ih (∑ j, UGFinite.refl (GJ c C) i z j).toNat (by omega) _ hm rfl
  have hii : bil (U + Uᵀ) (col Mt i) (col Mt i) = 2 := (hF.mv.root i).bil_self hS
  have hz' : z = UGFinite.refl (GJ c C) i (UGFinite.refl (GJ c C) i z) := (UGFinite.refl_refl hG i z).symm
  rw [hz', mulVec_extC_refl hU hF hc, reflMat_conj hS hii]
  have hgi := hgen i i.2
  exact hmul _ _ (hmul _ _ hgi hIH) hgi


lemma bil_self_eq (v : Vec n) : bil (U + Uᵀ) v v = 2 * (v ⬝ᵥ (U *ᵥ v)) := by
  have h : v ⬝ᵥ (Uᵀ *ᵥ v) = v ⬝ᵥ (U *ᵥ v) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [bil, add_mulVec, dotProduct_add, h]; ring

lemma hq_add (u v : Vec n) :
    (u + v) ⬝ᵥ (U *ᵥ (u + v)) = u ⬝ᵥ (U *ᵥ u) + v ⬝ᵥ (U *ᵥ v) + bil (U + Uᵀ) u v := by
  have h : u ⬝ᵥ (Uᵀ *ᵥ v) = v ⬝ᵥ (U *ᵥ u) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [bil, add_mulVec, dotProduct_add, h, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]; ring

/-! ### Affine components: membership of the reflections -/

section Comp

variable {A : Finset (Fin n)} {b : Vec n} {j : Fin n} (hG : GrowOK c A b) (hj : j ∈ A)
  (haff : ∀ l ∈ comp c.G A j, gb c.G b l = 0)
include hG hj haff

omit hU hF hc haff in
lemma marks_eq : Ctx.marks (comp c.G A j) b = extC (comp c.G A j) (fun a => b a) := by
  funext l; by_cases h : l ∈ comp c.G A j <;> simp [Ctx.marks, extC, h]

omit hU hF hc haff in
lemma comp_inS : ∀ l ∈ comp c.G A j, c.inS l := fun l hl => hG.inS l (comp_subset _ _ hj hl)

lemma bil_col_d {i : Fin n} (hi : i ∈ comp c.G A j) :
    bil (U + Uᵀ) (col Mt i) (Mt *ᵥ Ctx.marks (comp c.G A j) b) = 0 := by
  rw [marks_eq hG hj, bil_col_ext hU hF hc]
  have := (affData_comp hU hF hc hG hj haff).null ⟨i, hi⟩
  simpa [GJ] using this

lemma bil_d_d : bil (U + Uᵀ) (Mt *ᵥ Ctx.marks (comp c.G A j) b) (Mt *ᵥ Ctx.marks (comp c.G A j) b) = 0 := by
  rw [← hF.pr_eq, ← pr_lin]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l ∈ comp c.G A j
  · rw [pr_symm, hF.pr_eq, mulVec_ev, bil_col_d hU hF hc hG hj haff hl, mul_zero]
  · simp [Ctx.marks, hl]

lemma refl_e_add_d {Gp : Mat n → Prop} (hmul : ∀ M N, Gp M → Gp N → Gp (M * N))
    (hgen : ∀ a ∈ comp c.G A j, Gp (reflMat (U + Uᵀ) (col Mt a))) {i : Fin n} (hi : i ∈ comp c.G A j) :
    Gp (reflMat (U + Uᵀ) (col Mt i + Mt *ᵥ Ctx.marks (comp c.G A j) b)) := by
  have hAD := affData_comp hU hF hc hG hj haff
  have hG' := hAD.gcm
  have hmem : (UGFinite.e (⟨i, hi⟩ : comp c.G A j) + (fun a : comp c.G A j => b a)) ∈
      UGFinite.S (GJ c (comp c.G A j)) := by
    refine ⟨fun a => ?_, ?_⟩
    · have := hAD.pos a
      simp only [Pi.add_apply, UGFinite.e, Pi.single_apply]
      split_ifs <;> omega
    · rw [UGFinite.Q_add_left, UGFinite.Q_add_right, UGFinite.Q_add_right, UGFinite.Q_e_e hG',
        Affine.Q_delta_left hAD, Affine.Q_delta_right hAD]
      norm_num
      exact Affine.Q_delta_left hAD _
  have := refl_mem_S hU hF hc hmul hAD hgen _ _ hmem rfl
  rwa [extC_add, extC_e, mulVec_add, mulVec_ev, ← marks_eq hG hj] at this

/-- The fallback reflection keeps the target legal (any `k`). -/
lemma legal_fallback {W : Vec n} (hL : Legal U Mt c.y W) {i : Fin n} (hi : i ∈ comp c.G A j) (k : ℤ) :
    Legal U Mt c.y (W + (∑ l, (ev i + k • Ctx.marks (comp c.G A j) b) l * c.p W l) •
      (ev i + k • Ctx.marks (comp c.G A j) b)) := by
  have hS := isCartanLike_sym hU
  refine legal_refl hU hF hL ?_
  rw [mulVec_add, mulVec_smul, mulVec_ev]
  exact string_mem hS ((hF.mv.root i).bil_self hS) (bil_col_d hU hF hc hG hj haff hi) (bil_d_d hU hF hc hG hj haff)
    (gen_inS hU hF (comp_inS hG hj i hi))
    (refl_e_add_d hU hF hc hG hj haff (fun M N hM hN => hM.comp hN)
      (fun a ha => gen_inS hU hF (comp_inS hG hj a ha)) hi) k

end Comp


section Comp2

variable {A : Finset (Fin n)} {b : Vec n} {j : Fin n} (hG : GrowOK c A b) (hj : j ∈ A)
  (haff : ∀ l ∈ comp c.G A j, gb c.G b l = 0)
include hG hj haff

/-- **The rounded fold keeps the target legal**, for every integral `f`. -/
lemma legal_fold {W : Vec n} (hL : Legal U Mt c.y W) :
    Legal U Mt c.y (W + c.foldT (comp c.G A j) (Ctx.marks (comp c.G A j) b) W) := by
  have hS := isCartanLike_sym hU
  set C := comp c.G A j with hC
  set d := Ctx.marks C b with hd
  set f := c.fvec C d W with hf
  have hfs : ∀ l, l ∉ C → f l = 0 := fun l hl => by
    by_contra h; exact hl (fvec_supp c C d W h)
  have hds : ∀ l, l ∉ C → d l = 0 := fun l hl => by simp [hd, Ctx.marks, hl]
  set q := (Mt *ᵥ f) ⬝ᵥ (U *ᵥ (Mt *ᵥ f)) with hq
  have hT : IsWgen (U + Uᵀ) (Function.update (col Mt) c.y 0) (trM (U + Uᵀ) (Mt *ᵥ d) (Mt *ᵥ f) q) := by
    have := trM_mem hS (Gp := IsWgen (U + Uᵀ) (Function.update (col Mt) c.y 0)) IsWgen.one
      (fun M N hM hN => hM.comp hN) (γ := col Mt) (dh := Mt *ᵥ d) (J := C)
      (hq := fun v => v ⬝ᵥ (U *ᵥ v)) (hq_add hU hF hc) (fun u => by simp [mulVec_neg])
      (fun i _ => by
        have h2 := (hF.mv.root i).bil_self hS
        rw [bil_self_eq hU hF hc] at h2
        show col Mt i ⬝ᵥ (U *ᵥ col Mt i) = 1
        omega)
      (fun i _ => (hF.mv.root i).bil_self hS) (fun i hi => bil_col_d hU hF hc hG hj haff hi)
      (bil_d_d hU hF hc hG hj haff) (fun i hi => gen_inS hU hF (comp_inS hG hj i hi))
      (fun i hi => refl_e_add_d hU hF hc hG hj haff (fun M N hM hN => hM.comp hN)
        (fun a ha => gen_inS hU hF (comp_inS hG hj a ha)) hi) _ f hfs rfl
    rwa [← mulVec_eq_sum_col] at this
  obtain ⟨P, hP, hv⟩ := hL
  refine ⟨trM (U + Uᵀ) (Mt *ᵥ d) (Mt *ᵥ f) q * P, hT.comp hP, ?_⟩
  rw [← mulVec_mulVec, ← hv, trM_mulVec]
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

end Comp2

lemma corrLoop_legal {J : Finset (Fin n)} (hJ : ∀ l ∈ J, c.inS l) :
    ∀ (k : ℕ) (W W' : Vec n), Legal U Mt c.y W → c.corrLoop J k W = some W' → Legal U Mt c.y W'
  | 0, _, _, _, h => by simp [Ctx.corrLoop] at h
  | k + 1, W, W', hL, h => by
    unfold Ctx.corrLoop at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact hL
    · rename_i l hl
      have hlJ : l ∈ J := by
        have := List.find?_some hl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
      exact corrLoop_legal hJ k _ W' (legal_fire hU hF hL (hJ l hlJ)) h

/-- **The elementary actions are sound.** -/
lemma elemOK_sound (F : Fuel) :
    ElemOK c F (fun _ => SP U Mt c) (fun _ _ => SP U Mt c ∅) (SQ U Mt c) True where
  fire _ A W i hP hi _ := chk_sound (legal_fire hU hF hP.1 hi) _
  sweep _ A W i hP hi _ := chk_sound (legal_fire hU hF hP.1 (posList_inS hi)) _
  aff _ A b W j hP hG hj haff := by
    unfold Ctx.affOp
    split_ifs with h1 h2
    · exact hP
    · split
      · trivial
      · rename_i W' hW'
        exact chk_sound (corrLoop_legal hU hF hc (comp_inS hG hj) _ _ _
          (legal_fold hU hF hc hG hj haff hP.1) hW') _
    · exact chk_sound (legal_fallback hU hF hc hG hj haff hP.1 (find_mem h1 c.y) _) _
  stop _ A W hP := ⟨hP.1, Or.inl rfl, by simpa using hP.2⟩
  indef _ A b W j hP _ _ _ := hP
  indef₀ W W₁ hP _ := hP

lemma callLoop_sound (F : Fuel) (k : ℕ) : COk (SQ U Mt c) True (c.callLoop F k 0) :=
  callLoop_ok (elemOK_sound hU hF hc F) (fun _ _ _ h => h) k 0
    ⟨legal_zero _ _ _, by simpa [Ctx.ht] using hF.pos c.y⟩

end Frame

end QuiverMutation.SimpleDesc.Phase

/-! ### One outer iteration and the whole run -/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n}
include hU

omit hU in
lemma vecMul_col (h : Vec n) (M : Mat n) (s : Fin n) : (h ᵥ* M) s = h ⬝ᵥ col M s := by
  simp [vecMul, dotProduct, col]

omit hU in
lemma dot_ev (h : Vec n) (x : Fin n) : h ⬝ᵥ ev x = h x := by simp [ev]

/-- Replacing column `y` by `v` with `Mt v = ε P (Mt e_y)` (`P` in the group of the other columns) and positive
height preserves the frame invariant. -/
lemma frame_colOp {E : Mat n} {h : Vec n} {Mt : Mat n} (hF : FInv U h₀ E h Mt) {y : Fin n} {v : Vec n}
    {P : Mat n} (hP : IsWgen (U + Uᵀ) (Function.update (col Mt) y 0) P) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hv : Mt *ᵥ v = ε • (P *ᵥ col Mt y)) (hpos : 0 < h ⬝ᵥ v) :
    FInv U h₀ ((colOp y v)ᵀ * E * colOp y v) (h ᵥ* colOp y v) (Mt * colOp y v) := by
  have hS := isCartanLike_sym hU
  refine ⟨by rw [hF.hE]; simp only [transpose_mul, Matrix.mul_assoc], by rw [hF.hh, vecMul_vecMul],
    fun s => ?_, ?_⟩
  · rw [vecMul_col, col_colOp]
    split_ifs with hs
    · exact hpos
    · simpa [ev] using hF.pos s
  · have hcol : col (Mt * colOp y v) = fun s => Mt *ᵥ col (colOp y v) s := funext fun s => col_mul Mt _ s
    rw [hcol]
    have hW := MoveInv.word hS hF.mv y hP
    refine MoveInv.signs hS hW (fun s => ?_)
    rw [col_colOp]
    by_cases hsy : s = y
    · rw [if_pos hsy, hsy, Function.update_self, hv]
      rcases hε with rfl | rfl
      · left; simp
      · right; simp
    · rw [if_neg hsy, Function.update_of_ne hsy, mulVec_ev]; exact Or.inl rfl

/-- **One outer iteration preserves the frame invariant** (`PHASE-PROOF.md` §6). -/
lemma stepPh_frame {F : Fuel} {E : Mat n} {h : Vec n} {Mt : Mat n} (hF : FInv U h₀ E h Mt) {M : Mat n}
    (hs : stepPh F E h = .next M) : FInv U h₀ (Mᵀ * E * M) (h ᵥ* M) (Mt * M) := by
  have hS := isCartanLike_sym hU
  unfold stepPh at hs
  rcases hc : choosePair E h with _ | ⟨x, y⟩ <;> rw [hc] at hs
  · exact absurd hs (by simp)
  have hxy := choosePair_ne hc
  have hle : h x ≤ h y := by rcases (choosePair_spec hc).2.1 with h1 | h1 <;> omega
  have hgx : IsWgen (U + Uᵀ) (Function.update (col Mt) y 0) (reflMat (U + Uᵀ) (col Mt x)) := by
    have := IsWgen.gen (S := U + Uᵀ) (gs := Function.update (col Mt) y 0) x
    rwa [Function.update_of_ne hxy] at this
  simp only at hs
  split_ifs at hs with heq hclose h1 h2 h3
  · -- reflection at pairing 1
    simp only [SO.next.injEq] at hs; subst hs
    refine frame_colOp hU hF hgx (Or.inl rfl) ?_ ?_
    · have hb : bil (U + Uᵀ) (col Mt x) (col Mt y) = 1 := by
        rw [← mulVec_ev, ← mulVec_ev, ← hF.pr_eq, pr_ev_ev]; exact h1
      rw [one_smul, reflMat_mulVec, hb, one_smul, mulVec_sub, mulVec_ev, mulVec_ev]
    · simp [dotProduct_sub, ev]; omega
  · -- pair division
    simp only [SO.next.injEq] at hs; subst hs
    have hj0 : 0 ≤ h x / (h y - h x) := Int.ediv_nonneg (hF.pos x).le (by omega)
    set j := h x / (h y - h x) with hj
    have ht : 0 < h y - h x := by omega
    refine ⟨by rw [hF.hE]; simp only [transpose_mul, Matrix.mul_assoc], by rw [hF.hh, vecMul_vecMul],
      fun s => ?_, ?_⟩
    · rw [vecMul_col, col_pdiv x y hxy]
      have hlo : j * (h y - h x) ≤ h x := Int.ediv_mul_le _ ht.ne'
      have hhi : h x < (j + 1) * (h y - h x) := by
        have := Int.lt_ediv_add_one_mul_self (h x) ht; rw [← hj] at this; linarith
      split_ifs with hsx hsy
      · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dot_ev, dot_ev]
        have : h x - j * (h y - h x) ≠ 0 := h3
        rcases lt_or_eq_of_le hlo with hl | hl
        · linarith
        · exact absurd (by linarith) this
      · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dot_ev, dot_ev]
        linarith
      · simpa [ev] using hF.pos s
    · have h2' : bil (U + Uᵀ) (col Mt x) (col Mt y) = 2 := by
        rw [← mulVec_ev, ← mulVec_ev, ← hF.pr_eq, pr_ev_ev]; exact h2
      have hL := MoveInv.pdiv_string hS hF.mv hxy h2' (j + 1).toNat
      have hm : (((j + 1).toNat : ℕ) : ℤ) = j + 1 := Int.toNat_of_nonneg (by omega)
      rw [hm] at hL
      have hsw := MoveInv.comp_perm hL (Equiv.swap x y)
      have hcol : col (Mt * pdivMat x y j) = fun s => Mt *ᵥ col (pdivMat x y j) s :=
        funext fun s => col_mul Mt _ s
      rw [hcol]
      refine MoveInv.signs hS hsw (fun s => ?_)
      rw [col_pdiv x y hxy, Function.comp_apply]
      by_cases hsx : s = x
      · left
        rw [if_pos hsx, hsx, Equiv.swap_apply_left, Function.update_of_ne (Ne.symm hxy),
          Function.update_self, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_ev, mulVec_ev]
        ext c; simp; ring
      · by_cases hsy : s = y
        · right
          rw [if_neg hsx, if_pos hsy, hsy, Equiv.swap_apply_right, Function.update_self, mulVec_add,
            mulVec_smul, mulVec_smul, mulVec_ev, mulVec_ev]
          ext c; simp; ring
        · left
          rw [if_neg hsx, if_neg hsy, Equiv.swap_apply_of_ne_of_ne hsx hsy, Function.update_of_ne hsx,
            Function.update_of_ne hsy, mulVec_ev]
  · -- a call
    split at hs
    · rename_i W ε hcall
      simp only [SO.next.injEq] at hs; subst hs
      have hok := callLoop_sound hU (c := ⟨E, h, y⟩) hF hc F F.phases
      rw [hcall] at hok
      obtain ⟨⟨P, hP, hv⟩, hε, hpos⟩ := hok
      refine frame_colOp hU hF hP hε ?_ ?_
      · rw [mulVec_smul, hv]
      · rw [dotProduct_smul, smul_eq_mul]
        have : h ⬝ᵥ (ev y - W) = Ctx.ht ⟨E, h, y⟩ W := by simp [Ctx.ht, dotProduct_sub, ev]
        rw [this]; exact hpos
    · exact absurd hs (by simp)
    · exact absurd hs (by simp)

lemma loopPh_frame {F : Fuel} :
    ∀ (fuel : ℕ) (E : Mat n) (h : Vec n) (Mt : Mat n), FInv U h₀ E h Mt →
      ∀ {E' : Mat n} {h' : Vec n}, loopPh F fuel E h = .ok E' h' →
        ∃ Mt', FInv U h₀ E' h' Mt' ∧ choosePair E' h' = none
  | 0, E, h, Mt, _, E', h', hl => by simp [loopPh] at hl
  | f + 1, E, h, Mt, hF, E', h', hl => by
    simp only [loopPh] at hl
    rcases hs : stepPh F E h with _ | _ | M | _ <;> rw [hs] at hl
    · simp only [Res.ok.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      refine ⟨Mt, hF, ?_⟩
      unfold stepPh at hs
      rcases hc : choosePair E h with _ | ⟨x, y⟩
      · rfl
      · rw [hc] at hs; simp only at hs; split_ifs at hs <;> (try split at hs) <;> simp at hs
    · simp at hl
    · exact loopPh_frame f _ _ _ (stepPh_frame hU hF hs) hl
    · simp at hl

omit hU in
/-- **PHASE soundness** (`PHASE-PROOF.md` §0.3 item 2, as `SimpleDesc.descend_sound`). For `U` with unit diagonal
and any height row `h₀` and fuels: if PHASE returns `(E, h)`, then all heights are positive, `A = E + Eᵀ` has
diagonal `2` and nonpositive off-diagonal entries, and `E = M_totᵀ U M_tot`, `h = h₀ M_tot` for a unimodular
`M_tot` whose columns are real roots of `S = U + Uᵀ`, generate the Weyl group of `S`, and have every unit vector
`e_k` as `±w b_l` with `w` in the group of the columns. -/
theorem descendPh_sound (hU : ∀ i, U i i = 1) {F : Fuel} {fuel : ℕ} {E : Mat n} {h : Vec n}
    (hd : descendPh F U h₀ fuel = .ok E h) :
    (∀ j, 0 < h j) ∧ (∀ j, symA E j j = 2) ∧ (∀ i j, i ≠ j → symA E i j ≤ 0) ∧
    ∃ Mt : Mat n, (Mt.det = 1 ∨ Mt.det = -1) ∧ E = Mtᵀ * U * Mt ∧ h = h₀ ᵥ* Mt ∧
      (∀ j, IsRealRoot (U + Uᵀ) (col Mt j)) ∧
      (∀ W, IsWgen (U + Uᵀ) (col Mt) W ↔ IsW (U + Uᵀ) W) ∧
      (∀ k, ∃ (W : Mat n) (l : Fin n) (ε : ℤ), IsWgen (U + Uᵀ) (col Mt) W ∧ (ε = 1 ∨ ε = -1) ∧
        simple k = ε • (W *ᵥ col Mt l)) := by
  unfold descendPh at hd
  split_ifs at hd with hz
  have h0 : ∀ j, h₀ j ≠ 0 := by
    intro j hj
    apply hz
    simp only [List.any_eq_true, List.mem_finRange, decide_eq_true_eq, true_and]
    exact ⟨j, hj⟩
  obtain ⟨Mt, hF, hnone⟩ := loopPh_frame hU fuel _ _ _ (finv_init hU h0) hd
  have hS := isCartanLike_sym hU
  refine ⟨hF.pos, fun j => symA_diag (hF.unitDiag hU) j, choosePair_none hnone,
    Mt, det_of_moveInv hF.mv, hF.hE, hF.hh, hF.mv.root, fun W => MoveInv.isWgen_iff hS hF.mv,
    hF.mv.simple_eq⟩

end QuiverMutation.SimpleDesc.Phase
