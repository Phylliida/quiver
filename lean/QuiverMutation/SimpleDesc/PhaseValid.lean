import QuiverMutation.SimpleDesc.PhaseFold
import QuiverMutation.SimpleDesc.ValidRun

/-!
# PHASE on valid inputs: auxiliary lemmas (`PHASE-PROOF.md` §5.3, §7)

* `hcheck_cont`, `hcheck_rej`: what a height check means.
* `flip_arith3`: the flip guard after a simple firing (`2b ≤ H`, target above `31H/32`, positive discriminant).
* `lemma71_arith`: the arithmetic of the signed height inequality (Lemma 7.1, non-strict form): if the
  discriminants of `(−Y', e_i + k d)` are positive for all `k`, then `a L ≤ g`.
* `root_mem_S`: nonnegative norm-2 vectors of an affine component are real roots (ghost).
* `p_mono_sweep`: pairings of unfired labels do not decrease.
* `lev_eq`: the level is unchanged by subtractions supported on the component.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ}

lemma hcheck_cont {H v : ℤ} (h : hcheck H v = .cont) : 0 < v ∧ 31 * H < 32 * v := by
  revert h; unfold hcheck
  split_ifs <;> intro h <;> first | omega | (exfalso; cases h)

lemma hcheck_rej {H v : ℤ} (h : hcheck H v = .rej) : v = 0 ∨ (v < 0 ∧ H < 2 * -v) := by
  revert h; unfold hcheck
  split_ifs <;> intro h <;> first | omega | (exfalso; cases h)

/-- Flip-guard arithmetic after a simple firing. -/
lemma flip_arith3 {H H' a b : ℤ} (hb : 1 ≤ b) (h2b : 2 * b ≤ H) (hbig : 31 * H < 32 * H')
    (hD : 0 < H' ^ 2 + b ^ 2 - a * H' * b) (hflip : H < 2 * -(H' - a * b)) : False := by
  have hH : 0 < H := by omega
  have hH' : 0 < H' := by omega
  have e1 : 0 ≤ (2 * (a * b - H') - H - 1) * (32 * H' - 31 * H - 1) := mul_nonneg (by omega) (by omega)
  have e2 : 0 ≤ (H - 2 * b) * (H + 2 * b) := mul_nonneg (by omega) (by omega)
  nlinarith

/-- **Arithmetic of Lemma 7.1** (non-strict). -/
lemma lemma71_arith {a g h L p : ℤ} (ha : 1 ≤ a) (hg : 1 ≤ g) (hh : 0 ≤ h)
    (hD : ∀ k : ℕ, 0 < a ^ 2 + (h + k * g) ^ 2 - ((k : ℤ) * L - p) * a * (h + k * g)) : a * L ≤ g := by
  by_contra hlt
  push Not at hlt
  set B := 2 * h * g + p * a * g - L * a * h with hB
  set C := a ^ 2 + h ^ 2 + p * a * h with hC
  have hk := hD (B.natAbs + C.natAbs + 1)
  have hkcast : (((B.natAbs + C.natAbs + 1 : ℕ) : ℤ)) = |B| + |C| + 1 := by
    push_cast; ring
  rw [hkcast] at hk
  set k := |B| + |C| + 1 with hkdef
  have hexp : a ^ 2 + (h + k * g) ^ 2 - (k * L - p) * a * (h + k * g) =
      k ^ 2 * (g * (g - a * L)) + k * B + C := by
    rw [hB, hC]; ring
  rw [hexp] at hk
  have hlead : g * (g - a * L) ≤ -1 := by nlinarith
  have hk1 : 1 ≤ k := by have := abs_nonneg B; have := abs_nonneg C; omega
  have h1 : k ^ 2 * (g * (g - a * L)) ≤ -k ^ 2 := by nlinarith
  have h2 : k * B ≤ k * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) (by omega)
  have h3 : |C| ≤ k * |C| := le_mul_of_one_le_left (abs_nonneg C) hk1
  have hk2 : k ^ 2 = k * |B| + k * |C| + k := by rw [hkdef]; ring
  linarith [le_abs_self C]


/-! ### The validity invariant inside a call -/

/-- The validity invariant (`W₀` = total at the phase start, `A` = occupied set). -/
structure VP (U Mt : Mat n) (c : Ctx n) (W₀ : Vec n) (A : Finset (Fin n)) (W : Vec n) : Prop where
  legal : Legal U Mt c.y W
  big : 31 * c.H < 32 * c.ht W
  mono : ∀ l, W₀ l ≤ W l
  fired : ∀ l ∈ A, W₀ l + 1 ≤ W l
  supp : ∀ l, W l ≠ W₀ l → l ∈ A
  nonneg : ∀ l, 0 ≤ W₀ l
  inS : ∀ l ∈ A, c.inS l
  y0 : W₀ c.y = 0
  Hpos : 0 < c.H

lemma VP.reset {U Mt : Mat n} {c : Ctx n} {W₀ W : Vec n} {A : Finset (Fin n)} (h : VP U Mt c W₀ A W) :
    VP U Mt c W ∅ W := by
  have hWy : W c.y = 0 := by
    by_contra hne
    have hy := h.inS _ (h.supp c.y (by rw [h.y0]; exact hne))
    have := h.Hpos
    unfold Ctx.inS Ctx.H at hy; unfold Ctx.H at this; omega
  exact ⟨h.legal, h.big, fun _ => le_rfl, by simp, fun l hl => absurd rfl hl,
    fun l => le_trans (h.nonneg l) (h.mono l), by simp, hWy, h.Hpos⟩

lemma VP.Wy {U Mt : Mat n} {c : Ctx n} {W₀ W : Vec n} {A : Finset (Fin n)} (h : VP U Mt c W₀ A W) :
    W c.y = 0 := (h.reset).y0

/-- The outcome predicate of validity. -/
abbrev VOk (U Mt : Mat n) (c : Ctx n) (W₀ : Vec n) (A : Finset (Fin n)) (o : PO n) : Prop :=
  POk (VP U Mt c W₀) (fun _ W => VP U Mt c W ∅ W) (fun _ _ => True) False A o

lemma chk_valid {U Mt : Mat n} {c : Ctx n} {W₀ W' : Vec n} {A : Finset (Fin n)}
    (hrej : ¬ (c.ht W' = 0 ∨ (c.ht W' < 0 ∧ c.H < 2 * -c.ht W')))
    (hcont : 31 * c.H < 32 * c.ht W' → VP U Mt c W₀ A W') : VOk U Mt c W₀ A (c.chk W') := by
  unfold Ctx.chk
  rcases h : hcheck c.H (c.ht W') with _ | ε | _
  · exact hcont (hcheck_cont h).2
  · trivial
  · exact hrej (hcheck_rej h)

section Frame

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hF : FInv U h₀ c.E c.h Mt) {x : Fin n} (hc : choosePair c.E c.h = some (x, c.y))
include hU hF hc

/-- Nonnegative norm-2 vectors of an affine component are real roots (ghost). -/
lemma root_mem_S {C : Finset (Fin n)} {δ : C → ℤ} (hAD : Affine.AffData (GJ c C) δ) :
    ∀ (N : ℕ) (u : C → ℤ), u ∈ UGFinite.S (GJ c C) → (∑ a, u a).toNat = N →
      IsRealRoot (U + Uᵀ) (Mt *ᵥ extC C u) := by
  have hS := isCartanLike_sym hU
  have hG := hAD.gcm
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro z hz hN
  by_cases hsimple : ∃ a, z = UGFinite.e a
  · obtain ⟨a, rfl⟩ := hsimple
    rw [extC_e, mulVec_ev]; exact hF.mv.root a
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
  have hz' : z = UGFinite.refl (GJ c C) i (UGFinite.refl (GJ c C) i z) := (UGFinite.refl_refl hG i z).symm
  rw [hz', mulVec_extC_refl hU hF hc]
  exact ((hF.mv.root i).reflMat_isW hS).isRealRoot hIH

/-- The target of a legal total is a real root. -/
lemma legal_root {W : Vec n} (hL : Legal U Mt c.y W) : IsRealRoot (U + Uᵀ) (Mt *ᵥ (ev c.y - W)) := by
  have hS := isCartanLike_sym hU
  obtain ⟨P, hP, hv⟩ := hL
  have hW : IsW (U + Uᵀ) P := by
    refine IsWgen.induction_mem (P := IsW (U + Uᵀ)) IsW.one (fun M N hM hN => hM.comp hN) (fun i => ?_) hP
    by_cases hi : i = c.y
    · rw [hi, Function.update_self, reflMat_zero]; exact IsW.one
    · rw [Function.update_of_ne hi]; exact (hF.mv.root i).reflMat_isW hS
  rw [hv]; exact hW.isRealRoot (hF.mv.root c.y)

end Frame

end QuiverMutation.SimpleDesc.Phase

/-! ### Simple firings on valid frames -/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ}

lemma posList_pos {c : Ctx n} {W : Vec n} {i : Fin n} (hi : i ∈ c.posList W) : 0 < c.p W i := by
  unfold Ctx.posList at hi
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hi
  exact hi.2.2

lemma ht_fire (c : Ctx n) (W : Vec n) (i : Fin n) : c.ht (c.fire W i) = c.ht W - c.p W i * c.h i := by
  simp only [Ctx.ht, Ctx.fire, dotProduct_add, dotProduct_smul, smul_eq_mul, dot_ev]; ring

lemma find_pos {J : Finset (Fin n)} {g : Fin n → ℤ} (h : ¬ ∀ l ∈ J, g l ≤ 0) (d : Fin n) :
    ((List.finRange n).find? (fun l => decide (l ∈ J) && decide (0 < g l))).getD d ∈ J ∧
      0 < g (((List.finRange n).find? (fun l => decide (l ∈ J) && decide (0 < g l))).getD d) := by
  push Not at h
  obtain ⟨l, hl, hg⟩ := h
  rcases hf : (List.finRange n).find? (fun l => decide (l ∈ J) && decide (0 < g l)) with _ | i
  · have := List.find?_eq_none.1 hf l (List.mem_finRange l)
    simp [hl, hg] at this
  · have := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    simpa using this

section Run

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {P : Mat n} (hV : Valid U h₀ P) {Mt : Mat n}
  {c : Ctx n} (hF : FInv U h₀ c.E c.h Mt) {x : Fin n} (hc : choosePair c.E c.h = some (x, c.y))
include hU hV hF hc

omit hU hV hc in
lemma hhv (v : Vec n) : h₀ ⬝ᵥ (Mt *ᵥ v) = c.h ⬝ᵥ v := by rw [dotProduct_mulVec, ← hF.hh]

omit hU hV hc in
lemma tgt_ne {W β : Vec n} (hWy : W c.y = 0) (hβy : β c.y = 0) : Mt *ᵥ (ev c.y - W) ≠ Mt *ᵥ β := by
  intro he
  have := congrFun (mulVec_inj_of_moveInv hF.mv he) c.y
  simp [ev, hWy, hβy] at this

omit hU hV hc in
lemma ne_y {i : Fin n} (hi : c.inS i) : i ≠ c.y := by
  intro h; subst h; have := hF.pos c.y; unfold Ctx.inS Ctx.H at hi; omega

omit hV in
lemma p_mono {W₀ W : Vec n} {A : Finset (Fin n)} (hP : VP U Mt c W₀ A W) {i : Fin n} (hiA : i ∉ A)
    (hi : c.inS i) : c.p W₀ i ≤ c.p W i := by
  have key := p_add c W₀ (W - W₀) i
  rw [show W₀ + (W - W₀) = W by abel] at key
  rw [key]
  have : ∑ l, (W - W₀) l * c.G l i ≤ 0 := by
    refine Finset.sum_nonpos fun l _ => ?_
    by_cases hl : W l = W₀ l
    · simp [hl]
    · have hlA := hP.supp l hl
      have hli : l ≠ i := fun e => hiA (e ▸ hlA)
      have hlS := hP.inS l hlA
      have hlt : ∀ m, c.inS m → c.h m < c.h c.y := fun m hm => by
        have := hF.pos m; unfold Ctx.inS Ctx.H at hm; omega
      have hG := lower_obtuse hc hli (hlt l hlS) (hlt i hi)
      have hm := hP.mono l
      simp only [Pi.sub_apply]
      exact mul_nonpos_of_nonneg_of_nonpos (by omega) hG
  linarith

/-- **A simple firing never rejects** on a valid frame, and keeps the invariant. -/
lemma fire_valid {W₀ W : Vec n} {A : Finset (Fin n)} {i : Fin n} (hP : VP U Mt c W₀ A W) (hi : c.inS i)
    (hp : 0 < c.p W i) : VOk U Mt c W₀ (insert i A) (c.chk (c.fire W i)) := by
  have hS := isCartanLike_sym hU
  have hL' := legal_fire hU hF hP.legal hi
  have hiy := ne_y hF hi
  refine chk_valid ?_ fun hbig => ?_
  · rintro (h0 | ⟨hneg, hflip⟩)
    · exact hV.height_ne hU (legal_root hU hF hc hL') (by rw [← ht_eq hU hF]; exact h0)
    · have hD := hV.pair_pos hU (legal_root hU hF hc hP.legal) (hF.mv.root i)
        (by rw [← mulVec_ev]; exact tgt_ne hF hP.Wy (by simp [ev, Ne.symm hiy]))
        (by rw [← ht_eq hU hF]; have := hP.Hpos; have := hP.big; omega) (by rw [← mulVec_ev, hhv hF, dot_ev]; exact hF.pos i)
      rw [← ht_eq hU hF, ← mulVec_ev, hhv hF, dot_ev, bil_comm hS, mulVec_ev, ← p_eq hU hF] at hD
      rw [ht_fire] at hflip
      exact flip_arith3 (hF.pos i) hi hP.big hD hflip
  · refine ⟨hL', hbig, fun l => ?_, fun l hl => ?_, fun l hl => ?_, hP.nonneg, fun l hl => ?_, hP.y0, hP.Hpos⟩
    · have := hP.mono l
      simp only [Ctx.fire, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev, Pi.single_apply]
      split_ifs <;> nlinarith
    · simp only [Ctx.fire, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev, Pi.single_apply]
      by_cases hli : l = i
      · subst hli; simp; have := hP.mono l; omega
      · simp [hli]; exact hP.fired l (by simpa [hli] using hl)
    · by_cases hli : l = i
      · subst hli; exact mem_insert_self _ _
      · refine mem_insert_of_mem (hP.supp l ?_)
        simpa [Ctx.fire, ev, Pi.single_apply, hli] using hl
    · rcases mem_insert.1 hl with rfl | hl
      · exact hi
      · exact hP.inS l hl


/-! ### Affine operations on valid frames -/

section Comp

variable {A : Finset (Fin n)} {b : Vec n} {j : Fin n} (hG : GrowOK c A b) (hj : j ∈ A)
  (haff : ∀ l ∈ comp c.G A j, gb c.G b l = 0)
include hG hj haff

omit hV in
lemma root_e_add_d {i : Fin n} (hi : i ∈ comp c.G A j) :
    IsRealRoot (U + Uᵀ) (col Mt i + Mt *ᵥ Ctx.marks (comp c.G A j) b) := by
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
  have := root_mem_S hU hF hc hAD _ _ hmem rfl
  rwa [extC_add, extC_e, mulVec_add, mulVec_ev, ← marks_eq hG hj] at this

omit hV in
lemma beta_root {i : Fin n} (hi : i ∈ comp c.G A j) (k : ℕ) :
    IsRealRoot (U + Uᵀ) (Mt *ᵥ (ev i + (k : ℤ) • Ctx.marks (comp c.G A j) b)) := by
  have hS := isCartanLike_sym hU
  rw [mulVec_add, mulVec_smul, mulVec_ev]
  exact string_root hS ((hF.mv.root i).bil_self hS) (bil_col_d hU hF hc hG hj haff hi)
    (bil_d_d hU hF hc hG hj haff) (hF.mv.root i) (root_e_add_d hU hF hc hG hj haff hi) k

omit hV in
lemma dsum_eq (W : Vec n) :
    ∑ l, Ctx.marks (comp c.G A j) b l * c.p W l = -c.lev (comp c.G A j) (Ctx.marks (comp c.G A j) b) W := by
  unfold Ctx.lev; rw [neg_neg]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun l _ hl => by simp [Ctx.marks, hl])).symm

omit hV in
lemma lev_invar {W W' : Vec n} (hoff : ∀ l, l ∉ comp c.G A j → W' l = W l) :
    c.lev (comp c.G A j) (Ctx.marks (comp c.G A j) b) W' = c.lev (comp c.G A j) (Ctx.marks (comp c.G A j) b) W := by
  have hS := isCartanLike_sym hU
  have h1 := dsum_eq hU hF hc hG hj haff W
  have h2 := dsum_eq hU hF hc hG hj haff W'
  rw [pair_eq hU hF] at h1 h2
  have hzero : bil (U + Uᵀ) (Mt *ᵥ Ctx.marks (comp c.G A j) b) (Mt *ᵥ (W' - W)) = 0 := by
    rw [mulVec_eq_sum_col Mt (W' - W)]
    simp only [bil, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l ∈ comp c.G A j
    · have := bil_col_d hU hF hc hG hj haff hl
      rw [bil_comm hS, bil] at this; rw [this, mul_zero]
    · simp [hoff l hl]
  have : Mt *ᵥ (ev c.y - W') = Mt *ᵥ (ev c.y - W) - Mt *ᵥ (W' - W) := by
    rw [← mulVec_sub]; congr 1; abel
  rw [this, bilS_sub_r, hzero, sub_zero] at h2
  linarith

/-- The `g` bound of Lemma 5.4: `16 g < 3H` and `g ≥ 1`. -/
lemma g_bound {W₀ W : Vec n} (hP : VP U Mt c W₀ A W) :
    16 * (∑ l ∈ comp c.G A j, Ctx.marks (comp c.G A j) b l * c.h l) < 3 * c.H ∧
      1 ≤ ∑ l ∈ comp c.G A j, Ctx.marks (comp c.G A j) b l * c.h l := by
  set C := comp c.G A j
  have hCA : C ⊆ A := comp_subset _ _ hj
  have hW0 : ∀ l, 0 ≤ W l := fun l => le_trans (hP.nonneg l) (hP.mono l)
  have hsum : ∑ l ∈ C, c.h l ≤ c.H - c.ht W := by
    have e : c.H - c.ht W = ∑ l, W l * c.h l := by
      simp only [Ctx.H, Ctx.ht, dotProduct]; ring_nf; exact Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    calc ∑ l ∈ C, c.h l ≤ ∑ l ∈ C, W l * c.h l := Finset.sum_le_sum fun l hl => by
          have h1 := hP.fired l (hCA hl); have h2 := hP.nonneg l; have h3 := hF.pos l; nlinarith
      _ ≤ ∑ l, W l * c.h l := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun l _ _ => mul_nonneg (hW0 l) (hF.pos l).le
  have hg6 : ∑ l ∈ C, Ctx.marks C b l * c.h l ≤ 6 * ∑ l ∈ C, c.h l := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right
      (by simp only [Ctx.marks]; split_ifs <;> first | exact hG.le6 l | norm_num) (hF.pos l).le
  have hjC : j ∈ C := self_mem_comp _ _ j
  have hg1 : Ctx.marks C b j * c.h j ≤ ∑ l ∈ C, Ctx.marks C b l * c.h l :=
    Finset.single_le_sum (f := fun l => Ctx.marks C b l * c.h l) (fun l hl => mul_nonneg
      (by simp [Ctx.marks, hl]; have := hG.pos l (hCA hl); omega) (hF.pos l).le) hjC
  have hdj : 1 ≤ Ctx.marks C b j := by simp [Ctx.marks, hjC]; exact hG.pos j hj
  have := hP.big
  refine ⟨by omega, ?_⟩
  have := hF.pos j
  nlinarith

end Comp


section Comp2

variable {A : Finset (Fin n)} {b : Vec n} {j : Fin n} (hG : GrowOK c A b) (hj : j ∈ A)
  (haff : ∀ l ∈ comp c.G A j, gb c.G b l = 0)
include hG hj haff

/-- **The affine operation never rejects** on a valid frame (`PHASE-PROOF.md` Lemma 5.4, Lemma 7.1). -/
lemma aff_valid {W₀ W : Vec n} (hP : VP U Mt c W₀ A W) (fc : ℕ) :
    VOk U Mt c W₀ A (c.affOp (comp c.G A j) (Ctx.marks (comp c.G A j) b) fc W) := by
  have hS := isCartanLike_sym hU
  have hCA : comp c.G A j ⊆ A := comp_subset _ _ hj
  have hjC : j ∈ comp c.G A j := self_mem_comp _ _ j
  have hds : ∀ l, l ∉ comp c.G A j → Ctx.marks (comp c.G A j) b l = 0 := fun l hl => by
    simp [Ctx.marks, hl]
  have hdnn : ∀ l, 0 ≤ Ctx.marks (comp c.G A j) b l := fun l => by
    simp only [Ctx.marks]; split_ifs with h
    · have := hG.pos l (hCA h); omega
    · rfl
  have hyC : c.y ∉ comp c.G A j := fun h => ne_y hF (hP.inS _ (hCA h)) rfl
  have hjy : j ≠ c.y := fun e => hyC (e ▸ hjC)
  have hWy := hP.Wy
  obtain ⟨hg3, hg1⟩ := g_bound hU hV hF hc hG hj haff hP
  have hhd : c.h ⬝ᵥ Ctx.marks (comp c.G A j) b = ∑ l ∈ comp c.G A j, Ctx.marks (comp c.G A j) b l * c.h l := by
    rw [dotProduct]
    refine (Finset.sum_subset (Finset.subset_univ _) (fun l _ hl => by rw [hds l hl, mul_zero])).symm.trans ?_
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hht : c.ht W ≤ c.H := by
    have : 0 ≤ c.h ⬝ᵥ W := Finset.sum_nonneg fun l _ =>
      mul_nonneg (hF.pos l).le (le_trans (hP.nonneg l) (hP.mono l))
    unfold Ctx.ht Ctx.H; omega
  have hbig := hP.big
  have hHp := hP.Hpos
  unfold Ctx.affOp
  split_ifs with h1 h2
  · exact hP
  · split
    · trivial
    · rename_i W' hW'
      obtain ⟨hend, hoff⟩ := fold_endTot hU hF hc hG hj haff h2 hW'
      have hge : ∀ l, W l ≤ W' l := fun l => by
        by_cases hl : l ∈ comp c.G A j
        · have := hend.nonneg ⟨l, hl⟩; simp only at this; omega
        · rw [hoff l hl]
      have hL' : Legal U Mt c.y W' := corrLoop_legal hU hF hc (comp_inS hG hj) _ _ _
        (legal_fold hU hF hc hG hj haff hP.legal) hW'
      have hW'y : W' c.y = 0 := by rw [hoff _ hyC, hWy]
      refine chk_valid ?_ fun hbig' => ?_
      · rintro (h0 | ⟨hneg, hflip⟩)
        · exact hV.height_ne hU (legal_root hU hF hc hL') (by rw [← ht_eq hU hF]; exact h0)
        · have hlev' := lev_invar hU hF hc hG hj haff hoff
          have hkey : -c.ht W' * c.lev (comp c.G A j) (Ctx.marks (comp c.G A j) b) W ≤
              ∑ l ∈ comp c.G A j, Ctx.marks (comp c.G A j) b l * c.h l := by
            refine lemma71_arith (h := c.h j) (p := c.p W' j) (by omega) hg1 (hF.pos j).le fun k => ?_
            have hne : -(Mt *ᵥ (ev c.y - W')) ≠ Mt *ᵥ (ev j + (k : ℤ) • Ctx.marks (comp c.G A j) b) := by
              intro he
              rw [← mulVec_neg] at he
              have := congrFun (mulVec_inj_of_moveInv hF.mv he) c.y
              simp [ev, Pi.single_apply, hW'y, hds _ hyC, Ne.symm hjy] at this
            have hpv : 0 < h₀ ⬝ᵥ (Mt *ᵥ (ev j + (k : ℤ) • Ctx.marks (comp c.G A j) b)) := by
              rw [hhv hF, dotProduct_add, dotProduct_smul, dot_ev, hhd, smul_eq_mul]
              have := hF.pos j; positivity
            have hD := hV.pair_pos hU ((legal_root hU hF hc hL').neg hS) (beta_root hU hF hc hG hj haff hjC k) hne
              (by rw [dotProduct_neg, ← ht_eq hU hF]; omega) hpv
            have hsum : ∑ l, (ev j + (k : ℤ) • Ctx.marks (comp c.G A j) b) l * c.p W' l =
                c.p W' j - k * c.lev (comp c.G A j) (Ctx.marks (comp c.G A j) b) W := by
              have e1 : ∑ l, (ev j + (k : ℤ) • Ctx.marks (comp c.G A j) b) l * c.p W' l =
                  ∑ l, ev j l * c.p W' l + k * ∑ l, Ctx.marks (comp c.G A j) b l * c.p W' l := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun l _ => by
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              rw [e1, dsum_eq hU hF hc hG hj haff W', hlev']
              simp [ev, Pi.single_apply]; ring
            rw [bilS_neg_l, bil_comm hS, ← pair_eq hU hF, hsum, dotProduct_neg, ← ht_eq hU hF, hhv hF,
              dotProduct_add, dotProduct_smul, dot_ev, hhd, smul_eq_mul] at hD
            nlinarith [hD]
          have hL1 : 1 ≤ c.lev (comp c.G A j) (Ctx.marks (comp c.G A j) b) W := h2
          have : -c.ht W' ≤ ∑ l ∈ comp c.G A j, Ctx.marks (comp c.G A j) b l * c.h l := by nlinarith
          omega
      · refine ⟨hL', hbig', fun l => le_trans (hP.mono l) (hge l), fun l hl => le_trans (hP.fired l hl) (hge l),
          fun l hne => ?_, hP.nonneg, hP.inS, hP.y0, hP.Hpos⟩
        by_cases h3 : W l = W₀ l
        · by_cases hlC : l ∈ comp c.G A j
          · exact hCA hlC
          · exact absurd (show W' l = W₀ l by rw [hoff l hlC, h3]) hne
        · exact hP.supp l h3
  · -- the fallback
    obtain ⟨hiC, hip⟩ := find_pos h1 c.y
    set i := ((List.finRange n).find? (fun l => decide (l ∈ comp c.G A j) && decide (0 < c.p W l))).getD c.y
      with hi
    set g := ∑ l ∈ comp c.G A j, Ctx.marks (comp c.G A j) b l * c.h l with hgdef
    have hig : c.h i ≤ g := by
      have h1' := Finset.single_le_sum (f := fun l => Ctx.marks (comp c.G A j) b l * c.h l)
        (fun l _ => mul_nonneg (hdnn l) (hF.pos l).le) hiC
      have hdi : 1 ≤ Ctx.marks (comp c.G A j) b i := by simp [Ctx.marks, hiC]; exact hG.pos i (hCA hiC)
      simp only at h1'
      nlinarith [hF.pos i]
    have h4g : 4 * g < c.ht W := by omega
    set k := (c.ht W - 2 * c.h i) / (2 * g) with hk
    have hk1 : 1 ≤ k := by
      rw [hk, Int.le_ediv_iff_mul_le (by omega)]; omega
    have hk2 : k * (2 * g) ≤ c.ht W - 2 * c.h i := Int.ediv_mul_le _ (by omega)
    set β := ev i + k • Ctx.marks (comp c.G A j) b with hβ
    have hhβ : c.h ⬝ᵥ β = c.h i + k * g := by
      rw [hβ, dotProduct_add, dotProduct_smul, dot_ev, hhd, smul_eq_mul]
    have hβ2 : 2 * (c.h ⬝ᵥ β) ≤ c.ht W := by rw [hhβ]; nlinarith
    have hlev0 : c.lev (comp c.G A j) (Ctx.marks (comp c.G A j) b) W ≤ 0 := by omega
    set a := ∑ l, β l * c.p W l with ha
    have ha_eq : a = c.p W i - k * c.lev (comp c.G A j) (Ctx.marks (comp c.G A j) b) W := by
      have e1 : a = ∑ l, ev i l * c.p W l + k * ∑ l, Ctx.marks (comp c.G A j) b l * c.p W l := by
        rw [ha, hβ, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e1, dsum_eq hU hF hc hG hj haff W]
      simp [ev, Pi.single_apply]; ring
    have ha1 : 1 ≤ a := by rw [ha_eq]; nlinarith
    have hL' : Legal U Mt c.y (W + a • β) := legal_fallback hU hF hc hG hj haff hP.legal hiC k
    have hβnn : ∀ l, 0 ≤ β l := fun l => by
      rw [hβ]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev, Pi.single_apply]
      have := hdnn l; split_ifs <;> nlinarith
    have hβsupp : ∀ l, β l ≠ 0 → l ∈ comp c.G A j := fun l hl => by
      by_contra hlC
      apply hl; rw [hβ]
      have hli : l ≠ i := fun e => hlC (e ▸ hiC)
      simp [ev, Pi.single_apply, hli, hds l hlC]
    have hiy : i ≠ c.y := fun e => hyC (e ▸ hiC)
    have hht' : c.ht (W + a • β) = c.ht W - a * (c.h ⬝ᵥ β) := by
      simp only [Ctx.ht, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    refine chk_valid ?_ fun hbig' => ?_
    · rintro (h0 | ⟨hneg, hflip⟩)
      · exact hV.height_ne hU (legal_root hU hF hc hL') (by rw [← ht_eq hU hF]; exact h0)
      · have hkn : k = ((k.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        have hroot : IsRealRoot (U + Uᵀ) (Mt *ᵥ β) := by
          rw [hβ, hkn]; exact beta_root hU hF hc hG hj haff hiC k.toNat
        have hne : Mt *ᵥ (ev c.y - W) ≠ Mt *ᵥ β := tgt_ne hF hWy (by
          rw [hβ]; simp [ev, Pi.single_apply, Ne.symm hiy, hds _ hyC])
        have hD := hV.pair_pos hU (legal_root hU hF hc hP.legal) hroot hne
          (by rw [← ht_eq hU hF]; omega) (by rw [hhv hF, hhβ]; have := hF.pos i; nlinarith)
        rw [← ht_eq hU hF, hhv hF, bil_comm hS, ← pair_eq hU hF, ← ha] at hD
        rw [hht'] at hflip
        exact flip_arith1 (H := c.ht W) (a := a) (b := c.h ⬝ᵥ β) (by rw [hhβ]; have := hF.pos i; nlinarith)
          hβ2 hD (by omega)
    · refine ⟨hL', hbig', fun l => ?_, fun l hl => ?_, fun l hl => ?_, hP.nonneg, hP.inS, hP.y0, hP.Hpos⟩
      · show W₀ l ≤ (W + a • β) l
        have := hP.mono l; have := mul_nonneg (show (0 : ℤ) ≤ a by omega) (hβnn l)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
      · show W₀ l + 1 ≤ (W + a • β) l
        have := hP.fired l hl; have := mul_nonneg (show (0 : ℤ) ≤ a by omega) (hβnn l)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
      · by_cases h3 : W l = W₀ l
        · have : β l ≠ 0 := by
            intro hz; apply hl
            show (W + a • β) l = W₀ l
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz, mul_zero, add_zero, h3]
          exact hCA (hβsupp l this)
        · exact hP.supp l h3

end Comp2


/-- **The elementary actions never reject** on a valid frame. -/
lemma elemOK_valid (F : Fuel) :
    ElemOK c F (VP U Mt c) (fun _ _ W => VP U Mt c W ∅ W) (fun _ _ => True) False where
  fire W₀ A W i hP hi hp := fire_valid hU hV hF hc hP hi hp
  sweep W₀ A W i hP hi hiA := fire_valid hU hV hF hc hP (posList_inS hi)
    (lt_of_lt_of_le (posList_pos hi) (p_mono hU hF hc hP hiA (posList_inS hi)))
  aff W₀ A b W j hP hG hj haff := aff_valid hU hV hF hc hG hj haff hP F.corr
  stop _ _ _ _ := trivial
  indef W₀ A b W j hP _ _ _ := hP.reset
  indef₀ W W₁ hP _ := hP.reset

/-- **A call never rejects** on a valid frame. -/
lemma callLoop_valid (F : Fuel) (k : ℕ) : c.callLoop F k 0 ≠ .rej := by
  have hstart : VP U Mt c 0 ∅ 0 := by
    have hy := hF.pos c.y
    refine ⟨legal_zero _ _ _, ?_, fun _ => le_rfl, by simp, fun l hl => absurd rfl hl, fun _ => le_rfl,
      by simp, rfl, hy⟩
    simp [Ctx.ht, Ctx.H]; omega
  have h := callLoop_ok (elemOK_valid hU hV hF hc F) (fun _ _ _ h => h) k 0 hstart
  intro hr; rw [hr] at h; exact h

end Run

end QuiverMutation.SimpleDesc.Phase

/-! ### No rejection and the output (`PHASE-PROOF.md` §7, Theorem 0.3 item 3) -/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {P : Mat n} (hV : Valid U h₀ P)
include hU hV

/-- **One outer iteration never rejects** on a valid frame. -/
lemma stepPh_ne_reject {F : Fuel} {E : Mat n} {h : Vec n} {Mt : Mat n} (hF : FInv U h₀ E h Mt) :
    stepPh F E h ≠ .reject := by
  have hS := isCartanLike_sym hU
  have hinj := fun {u v : Vec n} (huv : Mt *ᵥ u = Mt *ᵥ v) => mulVec_inj_of_moveInv hF.mv huv
  have hcolh : ∀ j, h₀ ⬝ᵥ col Mt j = h j := fun j => by rw [hF.hh, vecMul_col]
  intro hs
  unfold stepPh at hs
  rcases hc : choosePair E h with _ | ⟨x, y⟩ <;> rw [hc] at hs
  · simp at hs
  have hxy := choosePair_ne hc
  have hspec := choosePair_spec hc
  have hle : h x ≤ h y := by rcases hspec.2.1 with h1 | h1 <;> omega
  have hpx := hF.pos x
  have hpy := hF.pos y
  have hRx : bil (U + Uᵀ) (col Mt x) (col Mt y) = symA E x y := by
    rw [← mulVec_ev, ← mulVec_ev, ← hF.pr_eq, pr_ev_ev]
  have hne : col Mt x ≠ col Mt y := by
    intro he
    rw [← mulVec_ev, ← mulVec_ev] at he
    have := congrFun (hinj he) x
    simp [ev, Pi.single_apply, hxy] at this
  have hD := hV.pair_pos hU (hF.mv.root x) (hF.mv.root y) hne (by rw [hcolh]; exact hpx)
    (by rw [hcolh]; exact hpy)
  rw [hcolh, hcolh, hRx] at hD
  simp only at hs
  split_ifs at hs with heq hclose h1 h2 h3 <;> try simp only [reduceCtorEq] at hs
  · -- equal heights
    rw [heq] at hD
    have hR1 : symA E x y = 1 := by
      have hRpos := hspec.1
      have hyy : 0 < h y * h y := mul_pos hpy hpy
      have h2R : 0 < (2 - symA E x y) * (h y * h y) := by nlinarith
      by_contra hne1
      have : 2 - symA E x y ≤ 0 := by omega
      have := mul_nonpos_of_nonpos_of_nonneg this hyy.le
      omega
    have hroot : IsRealRoot (U + Uᵀ) (reflMat (U + Uᵀ) (col Mt x) *ᵥ col Mt y) :=
      ((hF.mv.root x).reflMat_isW hS).isRealRoot (hF.mv.root y)
    apply hV.height_ne hU hroot
    rw [reflMat_mulVec, hRx, hR1, one_smul, dotProduct_sub, hcolh, hcolh, heq, sub_self]
  · -- pair division with a zero height
    have ht : 0 < h y - h x := by omega
    have hj0 : 0 ≤ h x / (h y - h x) := Int.ediv_nonneg hpx.le ht.le
    have hyy := (hF.mv.root y).bil_self hS
    have hxx := (hF.mv.root x).bil_self hS
    have hR2 : bil (U + Uᵀ) (col Mt y) (col Mt x) = 2 := by rw [bil_comm hS, hRx, h2]
    have h0d : bil (U + Uᵀ) (col Mt y) (col Mt x - col Mt y) = 0 := by
      rw [bilS_sub_r, hR2, hyy]; norm_num
    have hdd : bil (U + Uᵀ) (col Mt x - col Mt y) (col Mt x - col Mt y) = 0 := by
      rw [bilS_sub_l, bilS_sub_r, bilS_sub_r, hxx, hyy, hR2, bil_comm hS (col Mt x) (col Mt y), hR2]
      norm_num
    have h1' : IsRealRoot (U + Uᵀ) (col Mt y + (col Mt x - col Mt y)) := by
      rw [add_sub_cancel]; exact hF.mv.root x
    have hr := string_root hS hyy h0d hdd (hF.mv.root y) h1' (h x / (h y - h x) + 1).toNat
    rw [Int.toNat_of_nonneg (by omega)] at hr
    apply hV.height_ne hU hr
    rw [dotProduct_add, dotProduct_smul, dotProduct_sub, hcolh, hcolh, smul_eq_mul]
    linarith
  · -- close pair with pairing at least 3
    have hxS : ¬ (2 * h x ≤ h y) := by
      intro hx
      have := hclose x hx
      rw [symA_symm] at this
      have := hspec.1; omega
    exact flip_arith2 (H := h y) (R := symA E x y) (b := h x) (by omega) hle (by omega) hspec.1 h2
      (by rw [show h y ^ 2 + h x ^ 2 - symA E x y * h y * h x = h x ^ 2 + h y ^ 2 - symA E x y * h x * h y by
        ring]; exact hD) (by
        have hR3 : 3 ≤ symA E x y := by have := hspec.1; omega
        have := mul_le_mul_of_nonneg_right hR3 hpx.le
        omega)
  · -- a call
    split at hs
    · simp at hs
    · rename_i hcall
      exact callLoop_valid hU hV (c := ⟨E, h, y⟩) hF hc F F.phases hcall
    · simp at hs

lemma loopPh_ne_rejected {F : Fuel} :
    ∀ (fuel : ℕ) (E : Mat n) (h : Vec n) (Mt : Mat n), FInv U h₀ E h Mt → loopPh F fuel E h ≠ .rejected
  | 0, E, h, Mt, _ => by simp [loopPh]
  | f + 1, E, h, Mt, hF => by
    simp only [loopPh]
    rcases hs : stepPh F E h with _ | _ | M | _
    · simp
    · exact absurd hs (stepPh_ne_reject hU hV hF)
    · exact loopPh_ne_rejected f _ _ _ (stepPh_frame hU hF hs)
    · simp

omit hV in
omit hU in
/-- **PHASE on valid inputs** (`PHASE-PROOF.md` Theorem 0.3 item 3, Lemma 7.2): for a valid input (SDESC's
`Valid`: a generating real-root frame with simple system `Π = (col P)` on which `h₀` is positive), PHASE never
rejects (for any fuels), and a returned frame is `Π` up to order. -/
theorem descendPh_valid (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P) (F : Fuel) (fuel : ℕ) :
    descendPh F U h₀ fuel ≠ .rejected ∧
      ∀ E h, descendPh F U h₀ fuel = .ok E h → ∃ (Mt : Mat n) (σ : Equiv.Perm (Fin n)),
        E = Mtᵀ * U * Mt ∧ h = h₀ ᵥ* Mt ∧ ∀ j, col Mt j = col P (σ j) := by
  have h0 : ∀ j, h₀ j ≠ 0 := by
    intro j
    have := hV.height_ne hU (IsRealRoot.simple (S := U + Uᵀ) j)
    rwa [show h₀ ⬝ᵥ simple j = h₀ j by simp [simple]] at this
  have hz : ¬ ((List.finRange n).any fun j => decide (h₀ j = 0)) = true := by
    simp only [List.any_eq_true, List.mem_finRange, decide_eq_true_eq, true_and, not_exists]
    exact h0
  refine ⟨?_, fun E h hd => ?_⟩
  · unfold descendPh
    rw [if_neg hz]
    exact loopPh_ne_rejected hU hV fuel _ _ _ (finv_init hU h0)
  · unfold descendPh at hd
    rw [if_neg hz] at hd
    obtain ⟨Mt, hF, hnone⟩ := loopPh_frame hU fuel _ _ _ (finv_init hU h0) hd
    obtain ⟨σ, hσ⟩ := output_simple hU hV hF hnone
    exact ⟨Mt, σ, hF.hE, hF.hh, hσ⟩

end QuiverMutation.SimpleDesc.Phase
