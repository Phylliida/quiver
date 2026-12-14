import QuiverMutation.SimpleDesc.PhaseLinTrace
import QuiverMutation.SimpleDesc.PhaseLinRoot

/-!
# LPB: local facts of the deficit (`LPB-PROOF.md` §1 (C6), tallness, Lemma 3.1, elementary step of Lemma 4.3)

* `score_add`: (C6) for any nonnegative increment supported on `S` (generalizes `score_step`);
* `score_eq`: the score of a witness is the pairing `(Y, b)` of the ghost target with `b = Σ_K v_a x_a`;
* `tall_ghost`: tallness — a real root `u` with `h(u) ≥ max_K h` has `(u, b) < 2310` (from `valid_pe`);
* `reset_deficit`: Lemma 3.1 — at a reset with tall target, `0 < 4620 − P(Y) ≤ 9240·T_j` for `j` maximizing `T`
  on `K`;
* `V_step`: the elementary step of Lemma 4.3.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset UGCharge

variable {n : ℕ}

/-- **(C6) Score step** for any nonnegative increment supported on `S`. -/
lemma score_add {c : Ctx n} (hc : CtxOK c) {K : Finset (Fin n)} {v : Vec n} {M : ℤ}
    (hKS : ∀ l ∈ K, c.inS l) (hW : Witness (SG c) K v M) {W W' : Vec n} (hle : ∀ l, W l ≤ W' l)
    (hsupp : ∀ l, W' l ≠ W l → c.inS l) :
    score c K v W + ∑ l ∈ K, (W' l - W l) ≤ score c K v W' := by
  set T : Vec n := W' - W with hT
  have hpT : ∀ j, c.p W' j = c.p W j - ∑ l, T l * c.G l j := fun j => by
    have := p_add c W T j
    rwa [show W + T = W' by rw [hT]; abel] at this
  have hdiff : score c K v W' - score c K v W = ∑ l, -(T l * ∑ j ∈ K, v j * c.G j l) := by
    unfold score
    rw [← sum_sub_distrib]
    have e1 : ∀ j ∈ K, v j * c.p W' j - v j * c.p W j = ∑ l, -(v j * (T l * c.G l j)) := fun j _ => by
      rw [hpT j, show v j * (c.p W j - ∑ l, T l * c.G l j) - v j * c.p W j =
        -(v j * ∑ l, T l * c.G l j) by ring, Finset.mul_sum, ← sum_neg_distrib]
    rw [sum_congr rfl e1, Finset.sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [c.gsym]; ring
  have hterm : ∀ l, (if l ∈ K then T l else 0) ≤ -(T l * ∑ j ∈ K, v j * c.G j l) := by
    intro l
    have hT0 : 0 ≤ T l := by simp only [hT, Pi.sub_apply]; have := hle l; omega
    by_cases hTl : T l = 0
    · simp [hTl]
    · have hlS := hsupp l (fun e => hTl (by simp only [hT, Pi.sub_apply, e, sub_self]))
      by_cases hlK : l ∈ K
      · rw [if_pos hlK]
        have hcol := hW.col l hlK
        have e : ∑ j ∈ K, v j * SG c j l = ∑ j ∈ K, v j * c.G j l := sum_congr rfl fun j hj => by
          simp [SG, gcmOn, hKS j hj, hlS]
        rw [e] at hcol
        nlinarith
      · rw [if_neg hlK]
        have : ∑ j ∈ K, v j * c.G j l ≤ 0 := sum_nonpos fun j hj =>
          mul_nonpos_of_nonneg_of_nonpos (by have := hW.pos j hj; omega)
            (hc.obt j l (hKS j hj) hlS (fun e => hlK (e ▸ hj)))
        nlinarith
  have := sum_le_sum fun l (_ : l ∈ univ) => hterm l
  rw [← hdiff, ← sum_filter, filter_mem_eq_inter, univ_inter] at this
  simp only [hT, Pi.sub_apply] at this
  linarith

/-- **The elementary step of Lemma 4.3**: `h' ≤ h`, `h' > 0`, `P' ≥ P`, `P ≤ C` give
`h' (C − P') ≤ h (C − P)`. -/
lemma V_step {h h' P P' C : ℤ} (hh : h' ≤ h) (hh0 : 0 < h') (hP : P ≤ P') (hC : P ≤ C) :
    h' * (C - P') ≤ h * (C - P) := by
  have h1 : h' * (C - P') ≤ h' * (C - P) := mul_le_mul_of_nonneg_left (by omega) hh0.le
  have h2 : h' * (C - P) ≤ h * (C - P) := mul_le_mul_of_nonneg_right hh (by omega)
  omega

section Frame

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hF : FInv U h₀ c.E c.h Mt)
include hU hF

omit hU in
/-- The Gram matrix of a frame is the ghost pairing of its columns. -/
lemma G_bil (a b : Fin n) : c.G a b = bil (U + Uᵀ) (col Mt a) (col Mt b) := by
  rw [← mulVec_ev, ← mulVec_ev, ← hF.pr_eq, pr_ev_left]
  simp [Ctx.G, ev, Pi.single_apply]

omit hU in
lemma h_col (a : Fin n) : h₀ ⬝ᵥ col Mt a = c.h a := by
  rw [hF.hh, vecMul_col]

/-- The score of a witness is the ghost pairing `(Y, b)` with `b = Σ_K v_a x_a`. -/
lemma score_eq (K : Finset (Fin n)) (v W : Vec n) :
    score c K v W = bil (U + Uᵀ) (Mt *ᵥ (ev c.y - W)) (Lin28.zK K v (col Mt)) := by
  have hS := isCartanLike_sym hU
  unfold score
  simp only [p_eq hU hF, bil_comm hS (col Mt _)]
  simp only [Lin28.zK, bil, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]

variable {P : Mat n} (hV : Valid U h₀ P) {x : Fin n} (hc : choosePair c.E c.h = some (x, c.y))
include hV hc

/-- **Tallness** (`LPB-PROOF.md` §1): for a witness `(K, v)` of `S` with `|K| ≤ 10`, `v ≤ 231`, a real root `u`
with `h(u) ≥ h_a` for all `a ∈ K` has `(u, b) < 2310`. -/
lemma tall_ghost {K : Finset (Fin n)} {v : Vec n} (hKS : ∀ a ∈ K, c.inS a) (hW : Witness (SG c) K v 231)
    (hK10 : K.card ≤ 10) (hK : K.Nonempty) {u : Vec n} (hu : IsRealRoot (U + Uᵀ) u)
    (hhu : ∀ a ∈ K, c.h a ≤ h₀ ⬝ᵥ u) : bil (U + Uᵀ) u (Lin28.zK K v (col Mt)) < 2310 := by
  have hcO := ctxOK_of_frame hU hF hc
  by_contra hcon
  push Not at hcon
  have hG : ∀ a ∈ K, ∀ b ∈ K, SG c a b = bil (U + Uᵀ) (col Mt a) (col Mt b) := fun a ha b hb => by
    rw [← G_bil hF]; simp [SG, gcmOn, hKS a ha, hKS b hb]
  have hoff : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → SG c a b ≤ 0 := fun a ha b hb hab => by
    simp only [SG, gcmOn, mem_filter, mem_univ, true_and, hKS a ha, hKS b hb, and_self, if_true]
    exact hcO.obt a b (hKS a ha) (hKS b hb) hab
  have hpe := valid_pe hU hV (σ := col Mt) (fun a _ => ⟨hF.mv.root a, by rw [h_col hF]; exact hcO.hpos a⟩)
    hG hoff hW hK hu
  obtain ⟨a₀, ha₀⟩ := hK
  have hu0 : 0 < h₀ ⬝ᵥ u := lt_of_lt_of_le (hcO.hpos a₀) (hhu a₀ ha₀)
  have hb : h₀ ⬝ᵥ Lin28.zK K v (col Mt) ≤ 2310 * (h₀ ⬝ᵥ u) := by
    have e : h₀ ⬝ᵥ Lin28.zK K v (col Mt) = ∑ a ∈ K, v a * c.h a := by
      simp only [Lin28.zK, dotProduct_sum, dotProduct_smul, smul_eq_mul, h_col hF]
    rw [e]
    calc ∑ a ∈ K, v a * c.h a ≤ ∑ a ∈ K, 231 * (h₀ ⬝ᵥ u) := sum_le_sum fun a ha => by
          have := hW.pos a ha; have := hW.le a ha; have := hhu a ha; have := hcO.hpos a
          nlinarith
      _ = K.card * (231 * (h₀ ⬝ᵥ u)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2310 * (h₀ ⬝ᵥ u) := by
          have : (K.card : ℤ) ≤ 10 := by exact_mod_cast hK10
          nlinarith
  nlinarith

/-- **Lemma 3.1**: at a reset (`TR c W₀ A W`) with witness `K ⊆ A` and `j ∈ K` maximizing `T = W − W₀` on `K`:
`0 < 4620 − P(Y) ≤ 9240·T_j`, `P(Y) = score c K v W`. -/
lemma reset_deficit {W₀ W : Vec n} {A K : Finset (Fin n)} {v : Vec n} (hT : TR c W₀ A W)
    (hL : Legal U Mt c.y W) (hKA : K ⊆ A) (hW : Witness (SG c) K v 231) (hK10 : K.card ≤ 10)
    (hK : K.Nonempty) {j : Fin n} (hj : j ∈ K) (hmax : ∀ a ∈ K, W a - W₀ a ≤ W j - W₀ j) :
    0 < 4620 - score c K v W ∧ 4620 - score c K v W ≤ 9240 * (W j - W₀ j) := by
  have hcO := ctxOK_of_frame hU hF hc
  obtain ⟨hP, -, -, -⟩ := hT
  have hKS : ∀ a ∈ K, c.inS a := fun a ha => hP.inS a (hKA ha)
  have htall : score c K v W < 2310 := by
    rw [score_eq hU hF]
    refine tall_ghost hU hF hV hc hKS hW hK10 hK (legal_root hU hF hc hL) fun a ha => ?_
    rw [← ht_eq hU hF]
    have h1 := hP.big
    have h2 := hKS a ha
    have h3 := hcO.Hpos
    unfold Ctx.inS at h2
    omega
  have hTj : 1 ≤ W j - W₀ j := by have := hP.fired j (hKA hj); omega
  have hlow : -(4620 * (W j - W₀ j)) < score c K v W := by
    have h1 : ∀ a ∈ K, -(462 * (W j - W₀ j)) < v a * c.p W a := fun a ha => by
      have hp2 := hP.p2 a (hKA ha)
      have hm := hmax a ha
      have hv1 := hW.pos a ha
      have hv2 := hW.le a ha
      have hTa : 1 ≤ W a - W₀ a := by have := hP.fired a (hKA ha); omega
      nlinarith
    have h2 : ∑ a ∈ K, -(462 * (W j - W₀ j)) < ∑ a ∈ K, v a * c.p W a := sum_lt_sum_of_nonempty hK h1
    rw [sum_const, nsmul_eq_mul] at h2
    have hc10 : (K.card : ℤ) ≤ 10 := by exact_mod_cast hK10
    unfold score
    nlinarith
  constructor <;> omega

/-- **Lemma 4.3, operations keeping the target** (and Lemma 4.4's decrement): from `Wa` to `Wb ≥ Wa` (increment
supported on `S`, `h(Y_b) ≥ 0`, `P(Y_a) ≤ 4620`): `V(Y_b) + h(Y_b)·Σ_K (Wb − Wa) ≤ V(Y_a)`, where
`V(Y_W) = ht W · (4620 − score W)`. -/
lemma keep_deficit {K : Finset (Fin n)} {v : Vec n} (hKS : ∀ a ∈ K, c.inS a) (hW : Witness (SG c) K v 231)
    {Wa Wb : Vec n} (hle : ∀ l, Wa l ≤ Wb l) (hsupp : ∀ l, Wb l ≠ Wa l → c.inS l) (hb0 : 0 ≤ c.ht Wb)
    (hPa : score c K v Wa ≤ 4620) :
    c.ht Wb * (4620 - score c K v Wb) + c.ht Wb * ∑ l ∈ K, (Wb l - Wa l) ≤
      c.ht Wa * (4620 - score c K v Wa) := by
  have hcO := ctxOK_of_frame hU hF hc
  have hs := score_add hcO hKS hW hle hsupp
  have hh : c.ht Wb ≤ c.ht Wa := by
    have : c.h ⬝ᵥ Wa ≤ c.h ⬝ᵥ Wb := by
      simp only [dotProduct]
      exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hle l) (hcO.hpos l).le
    unfold Ctx.ht; omega
  have h1 : c.ht Wb * (4620 - score c K v Wb + ∑ l ∈ K, (Wb l - Wa l)) ≤
      c.ht Wb * (4620 - score c K v Wa) := mul_le_mul_of_nonneg_left (by omega) hb0
  have h2 : c.ht Wb * (4620 - score c K v Wa) ≤ c.ht Wa * (4620 - score c K v Wa) :=
    mul_le_mul_of_nonneg_right hh (by omega)
  nlinarith

/-- **Lemma 4.3, a flip** (`LPB-PROOF.md` §4 step 2, via Corollary 2.5): from the pre-flip target `Y_p` (tall,
legal) to `z = −Y'` (a real root): `V(z) ≤ V(Y_p)`, with `V(z) = h(z)(4620 − P(z))`, `h(z) = −ht W`,
`P(z) = −score W`. -/
lemma flip_deficit {K : Finset (Fin n)} {v : Vec n} (hKS : ∀ a ∈ K, c.inS a) (hW : Witness (SG c) K v 231)
    (hK10 : K.card ≤ 10) (hK : K.Nonempty) {Wp W : Vec n} (hLp : Legal U Mt c.y Wp)
    (hbig : 31 * c.H < 32 * c.ht Wp) (hfl : Flip c Wp W) (hneg : c.ht W < 0) (hz : IsRealRoot (U + Uᵀ) (Mt *ᵥ (ev c.y - W))) :
    -c.ht W * (4620 + score c K v W) ≤ c.ht Wp * (4620 - score c K v Wp) := by
  have hS := isCartanLike_sym hU
  have hcO := ctxOK_of_frame hU hF hc
  obtain ⟨hpair, hhz⟩ := hfl
  have hHp := hcO.Hpos
  have hzpos : 0 < -c.ht W := by omega
  have htall : score c K v Wp < 2310 := by
    rw [score_eq hU hF]
    refine tall_ghost hU hF hV hc hKS hW hK10 hK (legal_root hU hF hc hLp) fun a ha => ?_
    rw [← ht_eq hU hF]
    have h2 := hKS a ha
    unfold Ctx.inS at h2
    omega
  -- (R4) with `x = z = −Y'`, `y = Y_p`
  set y := Mt *ᵥ (ev c.y - Wp) with hy
  set z := -(Mt *ᵥ (ev c.y - W)) with hzdef
  have hyr := legal_root hU hF hc hLp
  have hzr : IsRealRoot (U + Uᵀ) z := hz.neg hS
  have hhy : h₀ ⬝ᵥ y = c.ht Wp := (ht_eq hU hF Wp).symm
  have hhz' : h₀ ⬝ᵥ z = -c.ht W := by rw [hzdef, dotProduct_neg, ← ht_eq hU hF]
  have hα : bil (U + Uᵀ) y z = -∑ l, (ev c.y - W) l * c.p Wp l := by
    rw [pair_eq hU hF, hzdef, bilS_neg_r, bil_comm hS]
  have hne : z ≠ y := fun e => by
    have := congrArg (fun u => h₀ ⬝ᵥ u) e
    simp only at this
    rw [hhy, hhz'] at this
    omega
  have hPy : bil (U + Uᵀ) y (Lin28.zK K v (col Mt)) = score c K v Wp := (score_eq hU hF K v Wp).symm
  have hPz : bil (U + Uᵀ) z (Lin28.zK K v (col Mt)) = -score c K v W := by
    rw [hzdef, bilS_neg_l, ← score_eq hU hF]
  have hcO' := hcO
  have hG : ∀ a ∈ K, ∀ b ∈ K, SG c a b = bil (U + Uᵀ) (col Mt a) (col Mt b) := fun a ha b hb => by
    rw [← G_bil hF]; simp [SG, gcmOn, hKS a ha, hKS b hb]
  have hoff : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → SG c a b ≤ 0 := fun a ha b hb hab => by
    simp only [SG, gcmOn, mem_filter, mem_univ, hKS a ha, hKS b hb, and_self, if_true]
    exact hcO.obt a b (hKS a ha) (hKS b hb) hab
  obtain ⟨h1, h2, -⟩ := valid_imag_int hU hV (σ := col Mt)
    (fun a _ => ⟨hF.mv.root a, by rw [h_col hF]; exact hcO.hpos a⟩) hG hoff hW hK hzr
    (by rw [hhz']; exact hzpos) hyr (by rw [hhy]; omega) hne (by rw [hα]; omega) (by rw [hhz', hhy]; omega)
  rw [hPy, hPz] at h1 h2
  by_cases hsg : score c K v Wp ≤ 0
  · have := h1 hsg
    exact V_step (by omega) hzpos (by omega) (by omega) |>.trans_eq' (by ring)
  · push Not at hsg
    have := h2 hsg
    have e1 : -c.ht W * (4620 + score c K v W) < 4620 * -c.ht W := by nlinarith
    have e2 : 2310 * c.ht Wp < c.ht Wp * (4620 - score c K v Wp) := by
      have : 0 < c.ht Wp := by omega
      nlinarith
    omega

end Frame

end QuiverMutation.SimpleDesc.Phase
