import QuiverMutation.E2E.A_XAlg

/-!
# E2E (A9): Theorem X′, the lower bound for `D` (a directed matrix-tree inequality)

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A9).

* `det_schur`: elimination of one vertex, `det A = A_{vv} · det(A/v)` with the Schur complement `A/v`;
* **`det_ge_of_forest`**: if `A` has nonpositive off-diagonal entries, a positive vector `v` with `(A v)_i ≥ 0`, and
  a ranking `f` such that every `i` either has `(A v)_i ≥ w v_i` (a root) or a lower-ranked `p` with
  `−A_{ip} v_p ≥ w v_i` (an edge of weight `≥ w`), then `det A ≥ w^m`. Proof: eliminate a vertex of maximal rank;
  the Schur complement keeps the sign pattern, does not decrease the weighted row sums or the edge weights, and the
  pivot is `≥ w`;
* `ym_adj_le`: for an arrow `k — l`, `y⁻_l ≤ (1+ρ) y⁻_k` (the `ρ⁻¹` eigen-equation);
* **`adjM0_diag_ge`**: `adj(M₀)_{rr} ≥ (ρ⁻¹/(1+ρ))^{n−1}` for every vertex `r` (ranking: the graph distance to `r`).
-/

namespace QuiverMutation.E2E.A

open Matrix

set_option linter.unusedSectionVars false

/-- **One elimination step**: `det A = a · det (A/v₀)`, `a = A_{v₀v₀} ≠ 0`. -/
lemma det_schur {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (v0 : Fin (m + 1))
    (ha : A v0 v0 ≠ 0) :
    A.det = A v0 v0 * (Matrix.of fun j k : Fin m => A (v0.succAbove j) (v0.succAbove k) -
      A (v0.succAbove j) v0 * A v0 (v0.succAbove k) / A v0 v0).det := by
  set a := A v0 v0 with hadef
  set u : Fin (m + 1) → ℝ := fun i => if i = v0 then 0 else A i v0 / a with hu
  set E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i l => (if i = l then (1 : ℝ) else 0) - (if l = v0 then u i else 0) with hE
  have hev : ∀ k : ℕ, ((-1 : ℝ) ^ (k + k)) = 1 := fun k => by
    rw [← two_mul, pow_mul]; simp
  have hEdet : E.det = 1 := by
    rw [Matrix.det_succ_row E v0, Finset.sum_eq_single v0]
    · have hsub : E.submatrix v0.succAbove v0.succAbove = 1 := by
        ext j k
        simp only [hE, submatrix_apply, of_apply, Fin.succAbove_ne, if_false, sub_zero, one_apply,
          (Fin.succAbove_right_injective (p := v0)).eq_iff]
      rw [hsub, det_one, hev]
      simp [hE, hu]
    · intro b _ hb
      have : E v0 b = 0 := by
        simp only [hE, of_apply, hu, Ne.symm hb, if_false]
        split_ifs <;> simp
      rw [this]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  set C := E * A with hC
  have hCapp : ∀ i k, C i k = A i k - u i * A v0 k := by
    intro i k
    simp only [hC, mul_apply, hE, of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hCdet : C.det = A.det := by rw [hC, det_mul, hEdet, one_mul]
  rw [← hCdet, Matrix.det_succ_column C v0, Finset.sum_eq_single v0]
  · rw [hev, one_mul, hCapp]
    have hu0 : u v0 = 0 := by simp [hu]
    rw [hu0, zero_mul, sub_zero]
    congr 1
    congr 1
    ext j k
    simp only [submatrix_apply, of_apply, hCapp, hu, Fin.succAbove_ne, if_false]
    ring
  · intro b _ hb
    have : C b v0 = 0 := by
      rw [hCapp]
      simp only [hu, hb, if_false]
      field_simp
      ring
    rw [this]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **A directed matrix-tree inequality.** Let `A` have nonpositive off-diagonal entries, `v > 0` with
`(A v)_i ≥ 0`, `w > 0` and a ranking `f` such that every `i` is a root (`(A v)_i ≥ w v_i`) or has a lower-ranked
`p` with `−A_{ip} v_p ≥ w v_i`. Then `det A ≥ w^m`. -/
theorem det_ge_of_forest : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) (f : Fin m → ℕ) (w : ℝ),
    0 < w → (∀ i, 0 < v i) → (∀ i j, i ≠ j → A i j ≤ 0) → (∀ i, 0 ≤ ∑ j, A i j * v j) →
    (∀ i, w * v i ≤ ∑ j, A i j * v j ∨ ∃ p, f p < f i ∧ w * v i ≤ -A i p * v p) →
    w ^ m ≤ A.det := by
  intro m
  induction m with
  | zero => intro A v f w _ _ _ _ _; simp
  | succ m ih =>
    intro A v f w hw hv hoff hrow hwit
    -- a vertex of maximal rank
    obtain ⟨v0, -, hv0⟩ := Finset.exists_max_image Finset.univ f ⟨0, Finset.mem_univ _⟩
    have hmax : ∀ i, f i ≤ f v0 := fun i => hv0 i (Finset.mem_univ _)
    set a := A v0 v0 with hadef
    -- the off-diagonal part of row `v0`
    have hsplit : ∀ i, ∑ j, A i j * v j = A i i * v i + ∑ j, A i (i.succAbove j) * v (i.succAbove j) :=
      fun i => Fin.sum_univ_succAbove _ i
    have hoffsum : ∀ i, ∑ j, A i (i.succAbove j) * v (i.succAbove j) ≤ 0 := fun i =>
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg
        (hoff _ _ (Fin.succAbove_ne i j).symm) (hv _).le
    -- the pivot is `≥ w`
    have hpiv : w ≤ a := by
      rcases hwit v0 with h | ⟨p, hp, h⟩
      · have h1 := hsplit v0
        have h2 := hoffsum v0
        have : w * v v0 ≤ a * v v0 := by linarith
        exact le_of_mul_le_mul_right this (hv v0)
      · have hpv : p ≠ v0 := fun h' => by rw [h'] at hp; exact lt_irrefl _ hp
        obtain ⟨p', rfl⟩ := Fin.exists_succAbove_eq hpv
        have h1 := hsplit v0
        have h0 := hrow v0
        have hle : -A v0 (v0.succAbove p') * v (v0.succAbove p') ≤
            -∑ j, A v0 (v0.succAbove j) * v (v0.succAbove j) := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p'), neg_add]
          have : 0 ≤ -∑ x ∈ Finset.univ.erase p', A v0 (v0.succAbove x) * v (v0.succAbove x) := by
            rw [neg_nonneg]
            exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg
              (hoff _ _ (Fin.succAbove_ne v0 j).symm) (hv _).le
          linarith
        have : w * v v0 ≤ a * v v0 := by linarith
        exact le_of_mul_le_mul_right this (hv v0)
    have ha0 : 0 < a := lt_of_lt_of_le hw hpiv
    rw [det_schur A v0 ha0.ne']
    set s := v0.succAbove with hs
    set A' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j k => A (s j) (s k) - A (s j) v0 * A v0 (s k) / a
      with hA'
    -- the hypotheses for the Schur complement
    have hoff' : ∀ j k, j ≠ k → A' j k ≤ 0 := by
      intro j k hjk
      have h1 : A (s j) (s k) ≤ 0 := hoff _ _ (fun h => hjk (Fin.succAbove_right_injective h))
      have h2 : A (s j) v0 ≤ 0 := hoff _ _ (Fin.succAbove_ne v0 j)
      have h3 : A v0 (s k) ≤ 0 := hoff _ _ (Fin.succAbove_ne v0 k).symm
      have h4 : 0 ≤ A (s j) v0 * A v0 (s k) / a := div_nonneg (mul_nonneg_of_nonpos_of_nonpos h2 h3) ha0.le
      simp only [hA', of_apply]; linarith
    have hle' : ∀ j k, A' j k ≤ A (s j) (s k) := by
      intro j k
      have h2 : A (s j) v0 ≤ 0 := hoff _ _ (Fin.succAbove_ne v0 j)
      have h3 : A v0 (s k) ≤ 0 := hoff _ _ (Fin.succAbove_ne v0 k).symm
      have h4 : 0 ≤ A (s j) v0 * A v0 (s k) / a := div_nonneg (mul_nonneg_of_nonpos_of_nonpos h2 h3) ha0.le
      simp only [hA', of_apply]; linarith
    have hrow' : ∀ j, ∑ i, A (s j) i * v i ≤ ∑ k, A' j k * v (s k) := by
      intro j
      have e1 := Fin.sum_univ_succAbove (fun i => A (s j) i * v i) v0
      have e0 := Fin.sum_univ_succAbove (fun i => A v0 i * v i) v0
      have h0 := hrow v0
      have h2 : A (s j) v0 ≤ 0 := hoff _ _ (Fin.succAbove_ne v0 j)
      have ekey : ∑ k, A' j k * v (s k) = ∑ i, A (s j) i * v i -
          A (s j) v0 / a * ∑ i, A v0 i * v i := by
        simp only [hA', of_apply, sub_mul, Finset.sum_sub_distrib]
        rw [e1, e0]
        rw [mul_add, Finset.mul_sum]
        have : ∑ x, A (s j) v0 * A v0 (s x) / a * v (s x) = ∑ x, A (s j) v0 / a * (A v0 (s x) * v (s x)) :=
          Finset.sum_congr rfl fun x _ => by ring
        rw [this]
        field_simp
        ring
      rw [ekey]
      have : 0 ≤ -(A (s j) v0 / a) * ∑ i, A v0 i * v i :=
        mul_nonneg (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg h2 ha0.le)) h0
      linarith
    have hwit' : ∀ j, w * v (s j) ≤ ∑ k, A' j k * v (s k) ∨
        ∃ p, f (s p) < f (s j) ∧ w * v (s j) ≤ -A' j p * v (s p) := by
      intro j
      rcases hwit (s j) with h | ⟨p, hp, h⟩
      · exact Or.inl (h.trans (hrow' j))
      · have hpv : p ≠ v0 := fun h' => by
          rw [h'] at hp; exact absurd (hmax (s j)) (not_le.2 hp)
        obtain ⟨p', rfl⟩ := Fin.exists_succAbove_eq hpv
        refine Or.inr ⟨p', hp, h.trans ?_⟩
        have := hle' j p'
        have hvp := hv (s p')
        nlinarith
    have hdet := ih A' (v ∘ s) (f ∘ s) w hw (fun i => hv _) hoff'
      (fun j => (hrow (s j)).trans (hrow' j)) hwit'
    rw [pow_succ']
    exact mul_le_mul hpiv hdet (pow_nonneg hw.le _) ha0.le

/-! ### The application to `M₀` -/

open Kac LinN CertStage DecideW

section Seed

variable {n : ℕ} {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B)
include hskew hup

omit hskew hup in
lemma one_le_ppR_of_pos {z : ℤ} (h : 0 < z) : (1 : ℝ) ≤ ppR z := by
  rw [ppR_of_nonneg h.le]; exact_mod_cast h

/-- **Per-arrow ratio**: for `B k l ≠ 0`, `y⁻_l ≤ (1+ρ) y⁻_k`. -/
lemma ym_adj_le {k l : Fin n} (hkl : B k l ≠ 0) : sd.ym l ≤ (1 + sd.ρ) * sd.ym k := by
  have hE : EigEq B sd.ρ⁻¹ sd.ym := (eigEq_iff_coxeter hskew hup _ _).2 sd.ym_eig
  have h := hE k
  have hρ := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  have hri : 0 < sd.ρ⁻¹ := inv_pos.2 hρ0
  have hs1 : ppR (B l k) * sd.ym l ≤ ∑ j, ppR (B j k) * sd.ym j :=
    Finset.single_le_sum (f := fun j => ppR (B j k) * sd.ym j)
      (fun j _ => mul_nonneg (ppR_nonneg _) (sd.ym_pos j).le) (Finset.mem_univ l)
  have hs2 : ppR (B k l) * sd.ym l ≤ ∑ j, ppR (B k j) * sd.ym j :=
    Finset.single_le_sum (f := fun j => ppR (B k j) * sd.ym j)
      (fun j _ => mul_nonneg (ppR_nonneg _) (sd.ym_pos j).le) (Finset.mem_univ l)
  have hS1 : 0 ≤ ∑ j, ppR (B j k) * sd.ym j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (ppR_nonneg _) (sd.ym_pos j).le
  have hS2 : 0 ≤ ∑ j, ppR (B k j) * sd.ym j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (ppR_nonneg _) (sd.ym_pos j).le
  have hyl := sd.ym_pos l
  have hyk := sd.ym_pos k
  rcases lt_or_gt_of_ne hkl with hneg | hpos
  · have hlk : 0 < B l k := by have := hskew l k; omega
    have h1 := one_le_ppR_of_pos hlk
    have h2 : sd.ym l ≤ (1 + sd.ρ⁻¹) * sd.ym k := by
      rw [h]; nlinarith [mul_nonneg hri.le hS2]
    have h3 : 1 + sd.ρ⁻¹ ≤ 1 + sd.ρ := by
      have : sd.ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ.le
      linarith
    nlinarith
  · have h1 := one_le_ppR_of_pos hpos
    have h2 : sd.ρ⁻¹ * sd.ym l ≤ (1 + sd.ρ⁻¹) * sd.ym k := by
      rw [h]
      have : sd.ρ⁻¹ * sd.ym l ≤ sd.ρ⁻¹ * (ppR (B k l) * sd.ym l) := by
        apply mul_le_mul_of_nonneg_left _ hri.le; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hs2 hri.le]
    have := mul_le_mul_of_nonneg_left h2 hρ0.le
    rw [← mul_assoc, mul_inv_cancel₀ hρ0.ne', one_mul, ← mul_assoc, mul_add, mul_one,
      mul_inv_cancel₀ hρ0.ne'] at this
    linarith

lemma M0X_apply (a b : Fin n) :
    M0X sd a b = sd.ρ⁻¹ * ((if a = b then 1 else 0) - ppR (B a b)) +
      ((if b = a then 1 else 0) - ppR (B b a)) := by
  simp only [M0X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, transpose_apply, toReal,
    Matrix.map_apply, eq_intCast]
  rw [companion_real hskew hup, companion_real hskew hup]

lemma M0X_off_nonpos {a b : Fin n} (hab : a ≠ b) : M0X sd a b ≤ 0 := by
  rw [M0X_apply hskew hup, if_neg hab, if_neg (Ne.symm hab)]
  have := ppR_nonneg (B a b); have := ppR_nonneg (B b a)
  have : 0 < sd.ρ⁻¹ := inv_pos.2 (by linarith [sd.one_lt])
  nlinarith

lemma M0X_adj_le {a b : Fin n} (hab : a ≠ b) (hba : B b a ≠ 0) : sd.ρ⁻¹ ≤ -M0X sd a b := by
  rw [M0X_apply hskew hup, if_neg hab, if_neg (Ne.symm hab)]
  have h1 := ppR_nonneg (B a b); have h2 := ppR_nonneg (B b a)
  have hρ := sd.one_lt
  have hri : 0 < sd.ρ⁻¹ := inv_pos.2 (by linarith)
  have hr1 : sd.ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ.le
  rcases lt_or_gt_of_ne hba with hneg | hpos
  · have hab' : 0 < B a b := by have := hskew a b; omega
    have := one_le_ppR_of_pos hab'
    nlinarith
  · have := one_le_ppR_of_pos hpos
    nlinarith

lemma M0X_mulVec_ym : M0X sd *ᵥ sd.ym = 0 := by
  have hE : EigEq B sd.ρ⁻¹ sd.ym := (eigEq_iff_coxeter hskew hup _ _).2 sd.ym_eig
  ext k
  simp only [mulVec, dotProduct, M0X_apply hskew hup, Pi.zero_apply]
  have h := hE k
  have e : ∀ x, (sd.ρ⁻¹ * ((if k = x then (1 : ℝ) else 0) - ppR (B k x)) +
      ((if x = k then 1 else 0) - ppR (B x k))) * sd.ym x =
      (if k = x then (sd.ρ⁻¹ + 1) * sd.ym x else 0) -
        (sd.ρ⁻¹ * (ppR (B k x) * sd.ym x) + ppR (B x k) * sd.ym x) := by
    intro x
    by_cases hx : k = x
    · subst hx; simp only [if_true]; ring
    · simp only [hx, Ne.symm hx, if_false]; ring
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_add_distrib, ← Finset.mul_sum, if_pos (Finset.mem_univ k)]
  linarith [h]

include sd in
omit hup in
lemma mem_closure_of_connected (hconn : IsConnected B) (r i : Fin n) : i ∈ Comp.closure B r := by
  induction hconn r i with
  | refl => exact Comp.mem_closure_self B r
  | tail _ hxy ih => exact Comp.closure_adj ih hxy

/-- **The diagonal of `adj M₀`**: `adj(M₀)_{rr} ≥ (ρ⁻¹/(1+ρ))^{n−1}`. -/
theorem adjM0_diag_ge (hconn : IsConnected B) (r : Fin n) :
    (sd.ρ⁻¹ / (1 + sd.ρ)) ^ (n - 1) ≤ adjugate (M0X sd) r r := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := r.pos; omega⟩
  have hρ := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  have hri : 0 < sd.ρ⁻¹ := inv_pos.2 hρ0
  rw [adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    Nat.add_sub_cancel]
  set s := r.succAbove with hs
  set w : ℝ := sd.ρ⁻¹ / (1 + sd.ρ) with hw
  have hw0 : 0 < w := div_pos hri (by linarith)
  -- the ranking: distance to `r`
  have hex : ∀ i, ∃ k, i ∈ (Comp.stepS B)^[k] {r} := fun i =>
    ⟨m + 1, mem_closure_of_connected hskew sd hconn r i⟩
  set f : Fin (m + 1) → ℕ := fun i => Nat.find (hex i) with hf
  have hf0 : ∀ i, f i = 0 → i = r := by
    intro i h
    have := Nat.find_spec (hex i)
    rw [show Nat.find (hex i) = 0 from h] at this
    simpa using this
  have hfs : ∀ i d, f i = d + 1 → ∃ p, f p ≤ d ∧ B p i ≠ 0 := by
    intro i d h
    have hi := Nat.find_spec (hex i)
    have hni : i ∉ (Comp.stepS B)^[d] {r} := Nat.find_min (hex i) (by rw [show Nat.find (hex i) = d + 1 from h]; omega)
    rw [show Nat.find (hex i) = d + 1 from h, Function.iterate_succ_apply'] at hi
    simp only [Comp.stepS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with hi | ⟨p, hp, hpi⟩
    · exact absurd hi hni
    · exact ⟨p, Nat.find_min' (hex p) hp, hpi⟩
  -- the row sums
  have hrowsum : ∀ j, ∑ k, M0X sd (s j) (s k) * sd.ym (s k) = -M0X sd (s j) r * sd.ym r := by
    intro j
    have h0 := congrFun (M0X_mulVec_ym hskew hup sd) (s j)
    simp only [mulVec, dotProduct, Pi.zero_apply] at h0
    rw [Fin.sum_univ_succAbove _ r] at h0
    linarith
  refine det_ge_of_forest m ((M0X sd).submatrix s s) (sd.ym ∘ s) (f ∘ s) w hw0
    (fun i => sd.ym_pos _) (fun j k hjk => ?_) (fun j => ?_) (fun j => ?_)
  · exact M0X_off_nonpos hskew hup sd (fun h => hjk (Fin.succAbove_right_injective h))
  · simp only [submatrix_apply, Function.comp_apply]
    rw [hrowsum j]
    have := M0X_off_nonpos hskew hup sd (Fin.succAbove_ne r j)
    have := sd.ym_pos r
    nlinarith
  · simp only [submatrix_apply, Function.comp_apply]
    set i := s j with hi
    have hir : i ≠ r := Fin.succAbove_ne r j
    by_cases hadj : B r i ≠ 0
    · left
      rw [hrowsum j]
      have h1 := M0X_adj_le hskew hup sd hir hadj
      have h2 := ym_adj_le hskew hup sd hadj
      have hyr := sd.ym_pos r
      have hyi := sd.ym_pos i
      rw [hw]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    · right
      push Not at hadj
      obtain ⟨d, hd⟩ : ∃ d, f i = d + 1 := by
        rcases Nat.eq_zero_or_eq_succ_pred (f i) with h | h
        · exact absurd (hf0 i h) hir
        · exact ⟨_, h⟩
      obtain ⟨p, hpd, hpi⟩ := hfs i d hd
      have hpr : p ≠ r := fun h => hpi (by rw [h]; exact hadj)
      obtain ⟨p', rfl⟩ := Fin.exists_succAbove_eq hpr
      refine ⟨p', ?_, ?_⟩
      · show f (s p') < f i
        have h1 : f (s p') ≤ d := hpd
        omega
      have hip : i ≠ s p' := by
        intro h
        apply hpi
        have hz : ∀ x : Fin (m + 1), B x x = 0 := fun x => by have := hskew x x; omega
        rw [h]
        exact hz _
      have h1 := M0X_adj_le hskew hup sd hip hpi
      have h2 := ym_adj_le hskew hup sd hpi
      have hyp := sd.ym_pos (s p')
      have hyi := sd.ym_pos i
      rw [hw, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith

end Seed

end QuiverMutation.E2E.A
