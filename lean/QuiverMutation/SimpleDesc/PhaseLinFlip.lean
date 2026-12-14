import QuiverMutation.SimpleDesc.PhaseTP
import QuiverMutation.SimpleDesc.PhaseLinEnd

/-!
# LPB: the signed endpoint (`LPB-PROOF.md` Lemma 2.4)

On a valid frame, an operation of a call that takes the (positive, `32h(Y) > 31H`) target `Y = e_y − Wp` to a
negative target `Y' = e_y − W` (the call then writes `z = −Y'`) satisfies **`(Y, z) ≥ 2`** and **`2h(z) < h(Y)`**
(`Flip c Wp W`, in call coordinates: `(Y, Y') = Σ_l (e_y − W)_l p_l(Wp) ≤ −2` and `2·(−ht W) < ht Wp`).

* `fire_flip`: a simple firing (`a = p_i ≥ 2`, `(Y, z) = a² − 2`, discriminant `Valid.pair_pos`);
* `aff_flip`: the affine operation — the rounded fold (Lemma 2.4(b): `Q = tᵀGt = 2pᵀt`, and `pᵀt ≤ 3` would force
  `t ≤ 31` by `endpoint_bound`, contradicting the height guard; height from Lemma 7.1 and `g_bound`) and the
  fallback reflection (`a ≥ 2`, discriminant). It also records that the total does not decrease.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset UGFinite

variable {n : ℕ}

/-- **The flip facts** of an operation `Wp ↦ W` ending negative: `(Y, Y') ≤ −2` and `2h(z) < h(Y)`. -/
def Flip (c : Ctx n) (Wp W : Vec n) : Prop :=
  ∑ l, (ev c.y - W) l * c.p Wp l ≤ -2 ∧ 2 * -c.ht W < c.ht Wp

lemma chk_stop {c : Ctx n} {X W : Vec n} {ε : ℤ} (h : c.chk X = .stop W ε) :
    W = X ∧ hcheck c.H (c.ht X) = .stop ε := by
  unfold Ctx.chk at h
  split at h <;> simp_all

lemma sum_sub_pair (u v p : Vec n) : ∑ l, (u - v) l * p l = ∑ l, u l * p l - ∑ l, v l * p l := by
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

section Flip

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {P : Mat n} (hV : Valid U h₀ P) {Mt : Mat n}
  {c : Ctx n} (hF : FInv U h₀ c.E c.h Mt) {x : Fin n} (hc : choosePair c.E c.h = some (x, c.y))
include hU hF hc

omit hc in
lemma pair_symm' (W W' : Vec n) : ∑ l, (ev c.y - W') l * c.p W l = ∑ l, (ev c.y - W) l * c.p W' l := by
  rw [pair_eq hU hF, pair_eq hU hF, bil_comm (isCartanLike_sym hU)]

lemma self_pair {W : Vec n} (hL : Legal U Mt c.y W) : ∑ l, (ev c.y - W) l * c.p W l = 2 := by
  rw [pair_eq hU hF]; exact (legal_root hU hF hc hL).bil_self (isCartanLike_sym hU)

include hV

/-- **Lemma 2.4(a), simple firing**: a firing ending negative is a flip with `(Y, z) ≥ 2`, `2h(z) < h(Y)`. -/
lemma fire_flip {W₀ W : Vec n} {A : Finset (Fin n)} {i : Fin n} (hP : VP U Mt c W₀ A W) (hi : c.inS i)
    (hp : 0 < c.p W i) (hneg : c.ht (c.fire W i) < 0) : Flip c W (c.fire W i) := by
  have hS := isCartanLike_sym hU
  have hiy := ne_y hF hi
  set a := c.p W i with ha
  have hht : c.ht (c.fire W i) = c.ht W - a * c.h i := ht_fire c W i
  have hbig := hP.big
  have hHp := hP.Hpos
  have hhi := hF.pos i
  have hiS : 2 * c.h i ≤ c.H := hi
  have ha2 : 2 ≤ a := by
    by_contra h
    have h1 : a = 1 := by omega
    rw [hht, h1] at hneg
    omega
  constructor
  · have e : ∑ l, (ev c.y - c.fire W i) l * c.p W l = ∑ l, (ev c.y - W) l * c.p W l - a * c.p W i := by
      have : ev c.y - c.fire W i = (ev c.y - W) - a • ev i := by
        simp only [Ctx.fire]; abel
      rw [this, sum_sub_pair]
      congr 1
      simp [ev, Pi.single_apply]
    rw [e, self_pair hU hF hc hP.legal]
    nlinarith
  · have hD := hV.pair_pos hU (legal_root hU hF hc hP.legal) (hF.mv.root i)
      (by rw [← mulVec_ev]; exact tgt_ne hF hP.Wy (by simp [ev, Ne.symm hiy]))
      (by rw [← ht_eq hU hF]; omega) (by rw [← mulVec_ev, hhv hF, dot_ev]; exact hF.pos i)
    rw [← ht_eq hU hF, ← mulVec_ev, hhv hF, dot_ev, bil_comm hS, mulVec_ev, ← p_eq hU hF] at hD
    rw [hht]
    by_contra hcon
    push Not at hcon
    have e1 : 0 ≤ (2 * (a * c.h i - c.ht W) - c.ht W) * c.ht W := mul_nonneg (by omega) (by omega)
    have e2 : 0 ≤ (c.H - 2 * c.h i) * (c.H + 2 * c.h i) := mul_nonneg (by omega) (by omega)
    have e3 : 0 < (32 * c.ht W - 31 * c.H) * (32 * c.ht W + 31 * c.H) := mul_pos (by omega) (by omega)
    nlinarith

/-- **Lemma 2.4, affine operation**: a stopping affine operation does not decrease the total, and if it ends
negative it is a flip with `(Y, z) ≥ 2` (fold: via the endpoint lemma; fallback: `a ≥ 2`) and `2h(z) < h(Y)`. -/
lemma aff_flip {W₀ W W' : Vec n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n} {ε : ℤ} {fc : ℕ}
    (hP : VP U Mt c W₀ A W) (hgi : GI c A b) (hj : j ∈ A) (haff : ∀ l ∈ comp c.G A j, gb c.G b l = 0)
    (hst : c.affOp (comp c.G A j) (Ctx.marks (comp c.G A j) b) fc W = .stop W' ε) :
    (∀ l, W l ≤ W' l) ∧ (ε = -1 → Flip c W W') := by
  have hS := isCartanLike_sym hU
  have hG := hgi.ok
  have hcO := ctxOK_of_frame hU hF hc
  set C := comp c.G A j with hCdef
  set d := Ctx.marks C b with hddef
  have hCA : C ⊆ A := comp_subset _ _ hj
  have hjC : j ∈ C := self_mem_comp _ _ j
  have hds : ∀ l, l ∉ C → d l = 0 := fun l hl => by simp [hddef, Ctx.marks, hl]
  have hdC : ∀ l ∈ C, 1 ≤ d l := fun l hl => by simp [hddef, Ctx.marks, hl]; exact hG.pos l (hCA hl)
  have hdnn : ∀ l, 0 ≤ d l := fun l => by
    by_cases hl : l ∈ C
    · have := hdC l hl; omega
    · rw [hds l hl]
  have hyC : c.y ∉ C := fun h => ne_y hF (hP.inS _ (hCA h)) rfl
  have hjy : j ≠ c.y := fun e => hyC (e ▸ hjC)
  have hWy := hP.Wy
  have hg3 : 16 * (∑ l ∈ C, d l * c.h l) < 3 * c.H := (g_bound hU hV hF hc hG hj haff hP).1
  have hg1 : 1 ≤ ∑ l ∈ C, d l * c.h l := (g_bound hU hV hF hc hG hj haff hP).2
  have hhd : c.h ⬝ᵥ d = ∑ l ∈ C, d l * c.h l := by
    rw [dotProduct]
    refine (Finset.sum_subset (Finset.subset_univ _) (fun l _ hl => by rw [hds l hl, mul_zero])).symm.trans ?_
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hbig := hP.big
  have hHp := hP.Hpos
  have hW0 : ∀ l, 0 ≤ W l := fun l => le_trans (hP.nonneg l) (hP.mono l)
  -- `Σ_C h ≤ H − h(Y)`
  have hsumC : ∑ l ∈ C, c.h l ≤ c.H - c.ht W := by
    have e : c.H - c.ht W = ∑ l, W l * c.h l := by
      simp only [Ctx.H, Ctx.ht, dotProduct]; ring_nf; exact Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    calc ∑ l ∈ C, c.h l ≤ ∑ l ∈ C, W l * c.h l := Finset.sum_le_sum fun l hl => by
          have h1 := hP.fired l (hCA hl); have h2 := hP.nonneg l; have h3 := hF.pos l; nlinarith
      _ ≤ ∑ l, W l * c.h l := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun l _ _ => mul_nonneg (hW0 l) (hF.pos l).le
  unfold Ctx.affOp at hst
  split_ifs at hst with h1 h2
  · -- the rounded fold
    split at hst
    · cases hst
    rename_i W'' hW''
    obtain ⟨rfl, hck⟩ := chk_stop hst
    obtain ⟨hend, hoff⟩ := fold_endTot hU hF hc hG hj haff h2 hW''
    have hge : ∀ l, W l ≤ W' l := fun l => by
      by_cases hl : l ∈ C
      · have := hend.nonneg ⟨l, hl⟩; simp only at this; omega
      · rw [hoff l hl]
    refine ⟨hge, fun hε => ?_⟩
    subst hε
    have hneg : c.ht W' < 0 := by
      rcases hcheck_stop hck with h | h
      · exact h.2.1
      · omega
    have hL' : Legal U Mt c.y W' := corrLoop_legal hU hF hc (comp_inS hG hj) _ _ _
      (legal_fold hU hF hc hG hj haff hP.legal) hW''
    have hsrt := corrLoop_sorted c C _ _ _ hW''
    set t : Vec n := W' - W with htdef
    have ht0 : ∀ l, 0 ≤ t l := fun l => by simp only [htdef, Pi.sub_apply]; have := hge l; omega
    have htC : ∀ l, l ∉ C → t l = 0 := fun l hl => by simp only [htdef, Pi.sub_apply, hoff l hl, sub_self]
    have hWt : W' = W + t := by simp only [htdef]; abel
    set S1 := ∑ l, t l * c.p W l with hS1
    set S2 := ∑ l, t l * c.p W' l with hS2
    have e1 : ∑ l, (ev c.y - W') l * c.p W l = 2 - S1 := by
      rw [show ev c.y - W' = (ev c.y - W) - t by rw [hWt]; abel, sum_sub_pair, self_pair hU hF hc hP.legal]
    have e2 : S2 = -S1 := by
      have h1 := self_pair hU hF hc hL'
      rw [show ev c.y - W' = (ev c.y - W) - t by rw [hWt]; abel, sum_sub_pair,
        ← pair_symm' hU hF W W'] at h1
      rw [show ev c.y - W' = (ev c.y - W) - t by rw [hWt]; abel, sum_sub_pair,
        self_pair hU hF hc hP.legal] at h1
      linarith
    -- `tᵀGt = 2 S1`
    have hQt : Q c.G t t = 2 * S1 := by
      have hpd : ∀ l, c.p W l - c.p W' l = ∑ m, t m * c.G m l := fun l => by
        rw [hWt, p_add]; ring
      have : Q c.G t t = S1 - S2 := by
        rw [hS1, hS2, ← Finset.sum_sub_distrib]
        unfold Q
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← mul_sub, hpd l, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [c.gsym m l]; ring
      rw [this, e2]; ring
    have hS14 : 4 ≤ S1 := by
      by_contra hlt
      push Not at hlt
      -- a label of `C` with `p_j(W') ≤ −1`
      have hlev' : c.lev C d W' = c.lev C d W := lev_invar hU hF hc hG hj haff hoff
      have hds' : ∑ l, d l * c.p W' l = -c.lev C d W := by
        rw [← hlev']; exact dsum_eq hU hF hc hG hj haff W'
      obtain ⟨j', hj'C, hj'p⟩ : ∃ j' ∈ C, c.p W' j' < 0 := by
        by_contra hcon
        push Not at hcon
        have : 0 ≤ ∑ l, d l * c.p W' l := Finset.sum_nonneg fun l _ => by
          by_cases hl : l ∈ C
          · exact mul_nonneg (hdnn l) (hcon l hl)
          · rw [hds l hl, zero_mul]
        omega
      have hS2C : S2 ≤ t j' * c.p W' j' := by
        rw [hS2, ← Finset.add_sum_erase _ _ (mem_univ j')]
        have : ∑ l ∈ univ.erase j', t l * c.p W' l ≤ 0 := Finset.sum_nonpos fun l _ => by
          by_cases hl : l ∈ C
          · exact mul_nonpos_of_nonneg_of_nonpos (ht0 l) (hsrt l hl)
          · rw [htC l hl, zero_mul]
        linarith
      have htj : t j' ≤ 3 := by have := ht0 j'; nlinarith
      -- the affine block
      have hAB : AffB (gcmOn c.G A) C d :=
        affine_marks c.gsym hcO.diag (hcO.obtA hgi.ok.inS) hgi.below hgi.ok.pos hgi.ok.zero hgi.stab hj haff
      have hAD := affData_of_affB hcO hCA hgi.ok.inS hAB
      set tC : C → ℤ := fun a => t a with htCdef
      have hext : extC C tC = t := funext fun l => by
        by_cases hl : l ∈ C
        · simp [extC, hl, htCdef]
        · simp [extC, hl, htC l hl]
      have hQC : Q (GJ c C) tC tC ≤ 6 := by rw [Q_GJ, hext, hQt]; omega
      have hbd := endpoint_bound hAD (fun a => by simp only [hddef, Ctx.marks]; split_ifs
        <;> first | exact hG.le6 _ | norm_num) tC hQC (j := ⟨j', hj'C⟩) htj
      -- heights: `h(Y) − h(Y') = h·t ≤ 31 Σ_C h ≤ 31 (H − h(Y))`
      have hht : c.ht W - c.ht W' = ∑ l ∈ C, t l * c.h l := by
        have : c.ht W - c.ht W' = ∑ l, t l * c.h l := by
          have e : c.ht W - c.ht W' = c.h ⬝ᵥ t := by simp only [Ctx.ht, hWt, dotProduct_add]; ring
          rw [e, dotProduct]
          exact Finset.sum_congr rfl fun l _ => mul_comm _ _
        rw [this]
        exact (Finset.sum_subset (Finset.subset_univ _) (fun l _ hl => by rw [htC l hl, zero_mul])).symm
      have h31 : ∑ l ∈ C, t l * c.h l ≤ 31 * ∑ l ∈ C, c.h l := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right (hbd ⟨l, hl⟩) (hF.pos l).le
      omega
    refine ⟨by rw [e1]; omega, ?_⟩
    -- height: `h(z) ≤ g/L ≤ g < 3H/16` (Lemma 7.1, Lemma 5.4)
    have hlev' : c.lev C d W' = c.lev C d W := lev_invar hU hF hc hG hj haff hoff
    have hW'y : W' c.y = 0 := by rw [hoff _ hyC, hWy]
    have hkey : -c.ht W' * c.lev C d W ≤ ∑ l ∈ C, d l * c.h l := by
      refine lemma71_arith (h := c.h j) (p := c.p W' j) (by omega) hg1 (hF.pos j).le fun k => ?_
      have hne : -(Mt *ᵥ (ev c.y - W')) ≠ Mt *ᵥ (ev j + (k : ℤ) • d) := by
        intro he
        rw [← mulVec_neg] at he
        have := congrFun (mulVec_inj_of_moveInv hF.mv he) c.y
        simp [ev, Pi.single_apply, hW'y, hds _ hyC, Ne.symm hjy] at this
      have hpv : 0 < h₀ ⬝ᵥ (Mt *ᵥ (ev j + (k : ℤ) • d)) := by
        rw [hhv hF, dotProduct_add, dotProduct_smul, dot_ev, hhd, smul_eq_mul]
        have := hF.pos j; positivity
      have hD := hV.pair_pos hU ((legal_root hU hF hc hL').neg hS) (beta_root hU hF hc hG hj haff hjC k) hne
        (by rw [dotProduct_neg, ← ht_eq hU hF]; omega) hpv
      have hsum : ∑ l, (ev j + (k : ℤ) • d) l * c.p W' l = c.p W' j - k * c.lev C d W := by
        have e1 : ∑ l, (ev j + (k : ℤ) • d) l * c.p W' l =
            ∑ l, ev j l * c.p W' l + k * ∑ l, d l * c.p W' l := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ => by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [e1, dsum_eq hU hF hc hG hj haff W', hlev']
        simp [ev, Pi.single_apply]; ring
      rw [bilS_neg_l, bil_comm hS, ← pair_eq hU hF, hsum, dotProduct_neg, ← ht_eq hU hF, hhv hF,
        dotProduct_add, dotProduct_smul, dot_ev, hhd, smul_eq_mul] at hD
      nlinarith [hD]
    have hL1 : 1 ≤ c.lev C d W := h2
    have : -c.ht W' ≤ ∑ l ∈ C, d l * c.h l := by nlinarith
    omega
  · -- the fallback reflection
    obtain ⟨hiC, hip⟩ := find_pos h1 c.y
    set i := ((List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l))).getD c.y with hi
    set g := ∑ l ∈ C, d l * c.h l with hgdef
    have hig : c.h i ≤ g := by
      have h1' := Finset.single_le_sum (f := fun l => d l * c.h l)
        (fun l _ => mul_nonneg (hdnn l) (hF.pos l).le) hiC
      have hdi := hdC i hiC
      simp only at h1'
      nlinarith [hF.pos i]
    have h4g : 4 * g < c.ht W := by omega
    set k := (c.ht W - 2 * c.h i) / (2 * g) with hk
    have hk1 : 1 ≤ k := by
      rw [hk, Int.le_ediv_iff_mul_le (by omega)]; omega
    have hk2 : k * (2 * g) ≤ c.ht W - 2 * c.h i := Int.ediv_mul_le _ (by omega)
    set β := ev i + k • d with hβ
    have hhβ : c.h ⬝ᵥ β = c.h i + k * g := by
      rw [hβ, dotProduct_add, dotProduct_smul, dot_ev, hhd, smul_eq_mul]
    have hβ2 : 2 * (c.h ⬝ᵥ β) ≤ c.ht W := by rw [hhβ]; nlinarith
    set a := ∑ l, β l * c.p W l with ha
    have ha_eq : a = c.p W i - k * c.lev C d W := by
      have e1 : a = ∑ l, ev i l * c.p W l + k * ∑ l, d l * c.p W l := by
        rw [ha, hβ, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e1, dsum_eq hU hF hc hG hj haff W]
      simp [ev, Pi.single_apply]; ring
    have ha1 : 1 ≤ a := by rw [ha_eq]; push Not at h2; nlinarith
    have hβnn : ∀ l, 0 ≤ β l := fun l => by
      rw [hβ]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev, Pi.single_apply]
      have := hdnn l; split_ifs <;> nlinarith
    obtain ⟨rfl, hck⟩ := chk_stop hst
    have hge : ∀ l, W l ≤ (W + a • β) l := fun l => by
      have := mul_nonneg (show (0 : ℤ) ≤ a by omega) (hβnn l)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
    refine ⟨hge, fun hε => ?_⟩
    subst hε
    have hht' : c.ht (W + a • β) = c.ht W - a * (c.h ⬝ᵥ β) := by
      simp only [Ctx.ht, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    have hneg : c.ht (W + a • β) < 0 := by
      rcases hcheck_stop hck with h | h
      · exact h.2.1
      · omega
    have hβpos : 1 ≤ c.h ⬝ᵥ β := by rw [hhβ]; have := hF.pos i; nlinarith
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have : a = 1 := by omega
      rw [hht', this] at hneg
      omega
    have hiy : i ≠ c.y := fun e => hyC (e ▸ hiC)
    constructor
    · have e : ∑ l, (ev c.y - (W + a • β)) l * c.p W l = 2 - a * a := by
        rw [show ev c.y - (W + a • β) = (ev c.y - W) - a • β by abel, sum_sub_pair,
          self_pair hU hF hc hP.legal]
        congr 1
        rw [ha, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [e]; nlinarith
    · have hkn : k = ((k.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      have hroot : IsRealRoot (U + Uᵀ) (Mt *ᵥ β) := by
        rw [hβ, hkn]; exact beta_root hU hF hc hG hj haff hiC k.toNat
      have hne : Mt *ᵥ (ev c.y - W) ≠ Mt *ᵥ β := tgt_ne hF hWy (by
        rw [hβ]; simp [ev, Pi.single_apply, Ne.symm hiy, hds _ hyC])
      have hD := hV.pair_pos hU (legal_root hU hF hc hP.legal) hroot hne
        (by rw [← ht_eq hU hF]; omega) (by rw [hhv hF]; omega)
      rw [← ht_eq hU hF, hhv hF, bil_comm hS, ← pair_eq hU hF, ← ha] at hD
      rw [hht']
      by_contra hcon
      push Not at hcon
      have e1 : 0 ≤ (2 * (a * (c.h ⬝ᵥ β) - c.ht W) - c.ht W) * c.ht W := mul_nonneg (by omega) (by omega)
      have e2 : 0 ≤ (c.ht W - 2 * (c.h ⬝ᵥ β)) * (c.h ⬝ᵥ β) := mul_nonneg (by omega) (by omega)
      nlinarith

end Flip

end QuiverMutation.SimpleDesc.Phase
