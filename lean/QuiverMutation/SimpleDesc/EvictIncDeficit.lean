import QuiverMutation.SimpleDesc.EvictIncRoot
import QuiverMutation.SimpleDesc.PhaseLinDeficit

/-!
# LEVICT §7, Lemma 7.5: the null-vector deficit, local facts

For an affine block `C ⊆ S` with marks `d` (`NullW`: `1 ≤ d ≤ 6`, `Σ_{a∈C} d_a G_ab = 0` for `b ∈ C`) put
`δ = Σ_C d_a x_a` and `P(Y) = (Y, δ) = score c C d W`, `V(Y) = h(Y)(8m − P(Y))`, `m = |C|`.
* `score_add_null`: a nonnegative increment `T` supported on `S` raises `P` by `Σ_l T_l·nb(l)`, `nb(l) = −Σ_C d_a G_al`,
  with `nb ≥ 0` on `S`, `nb = 0` on `C` and `nb ≥ 1` at labels of `S ∖ C` adjacent to `C` (`nb_nonneg`, `nb_one`);
* `keep_null` (Lemma 7.5(c)): `V(Y_b) + h(Y_b)·Σ_l T_l nb(l) ≤ V(Y_a)`;
* `tall_null` (Lemma 7.5(a)): a real root `u` with `31 h_a < 16 h(u)` on `C` has `(u, δ) < 4m`;
* `flip_null`: a flip does not increase `V` (Lemma 7.3(b) in place of (R4)).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset UGCharge

variable {n : ℕ}

/-- A null witness: an affine block of `S` with its marks. -/
structure NullW (c : Ctx n) (C : Finset (Fin n)) (d : Vec n) : Prop where
  inS : ∀ a ∈ C, c.inS a
  pos : ∀ a ∈ C, 1 ≤ d a
  le6 : ∀ a ∈ C, d a ≤ 6
  null : ∀ b ∈ C, ∑ a ∈ C, d a * c.G a b = 0
  ne : C.Nonempty

/-- The exterior weight `nb(l) = −Σ_{a∈C} d_a G_al`. -/
def nb (c : Ctx n) (C : Finset (Fin n)) (d : Vec n) (l : Fin n) : ℤ := -∑ a ∈ C, d a * c.G a l

lemma nb_nonneg {c : Ctx n} (hc : CtxOK c) {C : Finset (Fin n)} {d : Vec n} (hN : NullW c C d) {l : Fin n}
    (hl : c.inS l) : 0 ≤ nb c C d l := by
  unfold nb
  by_cases hlC : l ∈ C
  · rw [hN.null l hlC]; simp
  · have : ∑ a ∈ C, d a * c.G a l ≤ 0 := sum_nonpos fun a ha =>
      mul_nonpos_of_nonneg_of_nonpos (by have := hN.pos a ha; omega)
        (hc.obt a l (hN.inS a ha) hl (fun e => hlC (e ▸ ha)))
    omega

lemma nb_one {c : Ctx n} (hc : CtxOK c) {C : Finset (Fin n)} {d : Vec n} (hN : NullW c C d) {l : Fin n}
    (hl : c.inS l) (hlC : l ∉ C) {j : Fin n} (hj : j ∈ C) (hjl : c.G j l ≠ 0) : 1 ≤ nb c C d l := by
  unfold nb
  have hle : ∀ a ∈ C, d a * c.G a l ≤ 0 := fun a ha =>
    mul_nonpos_of_nonneg_of_nonpos (by have := hN.pos a ha; omega)
      (hc.obt a l (hN.inS a ha) hl (fun e => hlC (e ▸ ha)))
  have hj1 : d j * c.G j l ≤ -1 := by
    have h1 := hN.pos j hj
    have h2 : c.G j l ≤ -1 := by have := hc.obt j l (hN.inS j hj) hl (fun e => hlC (e ▸ hj)); omega
    nlinarith
  have h1 := Finset.add_sum_erase C (fun a => d a * c.G a l) hj
  have h2 : ∑ a ∈ C.erase j, d a * c.G a l ≤ 0 := sum_nonpos fun a ha => hle a (mem_of_mem_erase ha)
  simp only at h1
  omega

/-- **The score step** for any nonnegative increment supported on `S`. -/
lemma score_add_null {c : Ctx n} {C : Finset (Fin n)} {d : Vec n} {W W' : Vec n} :
    score c C d W' = score c C d W + ∑ l, (W' l - W l) * nb c C d l := by
  set T : Vec n := W' - W with hT
  have hpT : ∀ j, c.p W' j = c.p W j - ∑ l, T l * c.G l j := fun j => by
    have := p_add c W T j
    rwa [show W + T = W' by rw [hT]; abel] at this
  unfold score nb
  have e1 : ∀ j ∈ C, d j * c.p W' j = d j * c.p W j + ∑ l, -(T l * (d j * c.G j l)) := fun j _ => by
    rw [hpT j, mul_sub, Finset.mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1; exact sum_congr rfl fun l _ => by rw [c.gsym]; ring
  rw [sum_congr rfl e1, sum_add_distrib, Finset.sum_comm]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [show W' l - W l = T l from rfl, mul_neg, Finset.mul_sum, ← sum_neg_distrib]

lemma gain_nonneg {c : Ctx n} (hc : CtxOK c) {C : Finset (Fin n)} {d : Vec n} (hN : NullW c C d) {W W' : Vec n}
    (hle : ∀ l, W l ≤ W' l) (hsupp : ∀ l, W' l ≠ W l → c.inS l) : 0 ≤ ∑ l, (W' l - W l) * nb c C d l :=
  sum_nonneg fun l _ => by
    by_cases h : W' l = W l
    · simp [h]
    · exact mul_nonneg (by have := hle l; omega) (nb_nonneg hc hN (hsupp l h))

/-- **Lemma 7.5(c), operations keeping the target**: `V(Y_b) + h(Y_b)·gain ≤ V(Y_a)`. -/
lemma keep_null {c : Ctx n} (hc : CtxOK c) {C : Finset (Fin n)} {d : Vec n} (hN : NullW c C d)
    {Wa Wb : Vec n} (hle : ∀ l, Wa l ≤ Wb l) (hsupp : ∀ l, Wb l ≠ Wa l → c.inS l)
    (hPa : score c C d Wa ≤ 8 * C.card) :
    c.ht Wb * (8 * C.card - score c C d Wb) + c.ht Wb * ∑ l, (Wb l - Wa l) * nb c C d l ≤
      c.ht Wa * (8 * C.card - score c C d Wa) := by
  have hs := score_add_null (c := c) (C := C) (d := d) (W := Wa) (W' := Wb)
  have hg := gain_nonneg hc hN hle hsupp
  have hh : c.ht Wb ≤ c.ht Wa := by
    have : c.h ⬝ᵥ Wa ≤ c.h ⬝ᵥ Wb := by
      simp only [dotProduct]
      exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hle l) (hc.hpos l).le
    unfold Ctx.ht; omega
  have h2 : c.ht Wb * (8 * C.card - score c C d Wa) ≤ c.ht Wa * (8 * C.card - score c C d Wa) :=
    mul_le_mul_of_nonneg_right hh (by omega)
  rw [hs]; nlinarith

section Frame

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hF : FInv U h₀ c.E c.h Mt)
include hU hF

variable {P : Mat n} (hV : Valid U h₀ P) {x : Fin n} (hc : choosePair c.E c.h = some (x, c.y))
include hV hc

lemma anti_null {C : Finset (Fin n)} {d : Vec n} (hN : NullW c C d) : Anti (SG c) C d := by
  refine ⟨fun a ha => by have := hN.pos a ha; omega, ?_, fun j hj => ?_⟩
  · obtain ⟨a, ha⟩ := hN.ne; exact ⟨a, ha, by have := hN.pos a ha; omega⟩
  · rw [show ∑ i ∈ C, d i * SG c i j = ∑ i ∈ C, d i * c.G i j from sum_congr rfl fun i hi => by
      simp [SG, gcmOn, hN.inS i hi, hN.inS j hj], hN.null j hj]

/-- **Lemma 7.5(a), tallness**: a real root `u` with `31 h_a < 16 h(u)` for all `a ∈ C` has `(u, δ) < 4m`. -/
lemma tall_null {C : Finset (Fin n)} {d : Vec n} (hN : NullW c C d) {u : Vec n} (hu : IsRealRoot (U + Uᵀ) u)
    (hhu : ∀ a ∈ C, 31 * c.h a < 16 * (h₀ ⬝ᵥ u)) : bil (U + Uᵀ) u (Lin28.zK C d (col Mt)) < 4 * C.card := by
  have hcO := ctxOK_of_frame hU hF hc
  by_contra hcon
  push Not at hcon
  have hG : ∀ a ∈ C, ∀ b ∈ C, SG c a b = bil (U + Uᵀ) (col Mt a) (col Mt b) := fun a ha b hb => by
    rw [← G_bil hF]; simp [SG, gcmOn, hN.inS a ha, hN.inS b hb]
  have hoff : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → SG c a b ≤ 0 := fun a ha b hb hab => by
    simp only [SG, gcmOn, mem_filter, mem_univ, true_and, hN.inS a ha, hN.inS b hb, and_self, if_true]
    exact hcO.obt a b (hN.inS a ha) (hN.inS b hb) hab
  have hpe := valid_pe_anti hU hV (σ := col Mt)
    (fun a _ => ⟨hF.mv.root a, by rw [h_col hF]; exact hcO.hpos a⟩) hG hoff (anti_null hU hF hV hc hN) hu
  obtain ⟨a₀, ha₀⟩ := hN.ne
  have hu0 : 0 < h₀ ⬝ᵥ u := by have := hhu a₀ ha₀; have := hcO.hpos a₀; omega
  have hb : 31 * (h₀ ⬝ᵥ Lin28.zK C d (col Mt)) < 96 * C.card * (h₀ ⬝ᵥ u) := by
    have e : h₀ ⬝ᵥ Lin28.zK C d (col Mt) = ∑ a ∈ C, d a * c.h a := by
      simp only [Lin28.zK, dotProduct_sum, dotProduct_smul, smul_eq_mul, h_col hF]
    rw [e, Finset.mul_sum]
    calc ∑ a ∈ C, 31 * (d a * c.h a) < ∑ a ∈ C, 96 * (h₀ ⬝ᵥ u) := sum_lt_sum_of_nonempty hN.ne fun a ha => by
          have := hN.pos a ha; have := hN.le6 a ha; have := hhu a ha; have := hcO.hpos a
          nlinarith
      _ = 96 * C.card * (h₀ ⬝ᵥ u) := by rw [sum_const, nsmul_eq_mul]; ring
  nlinarith

/-- **A flip** does not increase the null deficit: `V(z) ≤ V(Y_p)`. -/
lemma flip_null {C : Finset (Fin n)} {d : Vec n} (hN : NullW c C d) {Wp W : Vec n} (hLp : Legal U Mt c.y Wp)
    (hbig : 31 * c.H < 32 * c.ht Wp) (hfl : Flip c Wp W) (hneg : c.ht W < 0)
    (hz : IsRealRoot (U + Uᵀ) (Mt *ᵥ (ev c.y - W))) :
    -c.ht W * (8 * C.card + score c C d W) ≤ c.ht Wp * (8 * C.card - score c C d Wp) := by
  have hS := isCartanLike_sym hU
  have hcO := ctxOK_of_frame hU hF hc
  obtain ⟨hpair, hhz⟩ := hfl
  have hHp := hcO.Hpos
  have hzpos : 0 < -c.ht W := by omega
  have htall : score c C d Wp < 4 * C.card := by
    rw [score_eq hU hF]
    refine tall_null hU hF hV hc hN (legal_root hU hF hc hLp) fun a ha => ?_
    rw [← ht_eq hU hF]
    have h2 := hN.inS a ha
    unfold Ctx.inS at h2
    omega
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
  have hPy : bil (U + Uᵀ) y (Lin28.zK C d (col Mt)) = score c C d Wp := (score_eq hU hF C d Wp).symm
  have hPz : bil (U + Uᵀ) z (Lin28.zK C d (col Mt)) = -score c C d W := by
    rw [hzdef, bilS_neg_l, ← score_eq hU hF]
  have hG : ∀ a ∈ C, ∀ b ∈ C, SG c a b = bil (U + Uᵀ) (col Mt a) (col Mt b) := fun a ha b hb => by
    rw [← G_bil hF]; simp [SG, gcmOn, hN.inS a ha, hN.inS b hb]
  have hoff : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → SG c a b ≤ 0 := fun a ha b hb hab => by
    simp only [SG, gcmOn, mem_filter, mem_univ, hN.inS a ha, hN.inS b hb, and_self, if_true]
    exact hcO.obt a b (hN.inS a ha) (hN.inS b hb) hab
  obtain ⟨h1, h2, -⟩ := valid_imag_int_anti hU hV (σ := col Mt)
    (fun a _ => ⟨hF.mv.root a, by rw [h_col hF]; exact hcO.hpos a⟩) hG hoff (anti_null hU hF hV hc hN) hzr
    (by rw [hhz']; exact hzpos) hyr (by rw [hhy]; omega) hne (by rw [hα]; omega) (by rw [hhz', hhy]; omega)
  rw [hPy, hPz] at h1 h2
  by_cases hsg : score c C d Wp ≤ 0
  · have := h1 hsg
    exact V_step (by omega) hzpos (by omega) (by omega) |>.trans_eq' (by ring)
  · push Not at hsg
    have := h2 hsg
    have e1 : -c.ht W * (8 * C.card + score c C d W) < 8 * C.card * -c.ht W := by nlinarith
    have e2 : 4 * C.card * c.ht Wp < c.ht Wp * (8 * C.card - score c C d Wp) := by
      have : 0 < c.ht Wp := by omega
      nlinarith
    have hm : (0 : ℤ) < C.card := by exact_mod_cast hN.ne.card_pos
    nlinarith

end Frame

end QuiverMutation.SimpleDesc.Phase
