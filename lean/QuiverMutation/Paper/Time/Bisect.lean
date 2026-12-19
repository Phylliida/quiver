import QuiverMutation.Paper.Time.PPRS

/-!
# Isolating the largest real root by bisection with Sturm sequences (Paper §8.3)

All evaluation points lie on the grid `x(b) = (2^P + 2b + 1)/2^P = 1 + (2b+1)/2^P` (`gridX P b`, `b ∈ ℕ`); since
the numerators are odd, no grid point is a root of a monic integer polynomial (`hval_odd`), so Sturm's theorem
applies at every grid point (`Vat_count`).

* `bisect`: bisection on `[lo, hi]` keeping `x(lo) < ρ ≤ x(hi)` for the largest real root `ρ`
  (`bisect_inv`); after `f` steps with `hi - lo ≤ 2^f` the interval has `hi ≤ lo + 1` (`bisect_gap`).
* `rootLo F P`: the isolation of step 3: `none` if `F` has no real root in `(x(0), x(B)]` (`B` from the root
  bound `‖F‖₁`), or if the Sturm sequence of `g = gcd(F, F')` finds a root of `g` in the final interval;
  otherwise `some lo` with the largest real root `ρ` simple and `x(lo) < ρ ≤ x(lo + 1)` (`rootLo_some`).
-/

namespace QuiverMutation.Paper.LPoly

open Polynomial QuiverMutation.LP QuiverMutation.Paper.Sturm

/-! ### The grid -/

/-- The numerator of the grid point `x(b)`. -/
def gridN (P b : ℕ) : ℤ := 2 ^ P + 2 * b + 1

/-- The grid point `x(b) = (2^P + 2b + 1)/2^P`. -/
noncomputable def gridX (P b : ℕ) : ℝ := (gridN P b : ℝ) / 2 ^ P

lemma gridX_eq (P b : ℕ) : gridX P b = 1 + (2 * b + 1) / 2 ^ P := by
  have : (2 : ℝ) ^ P ≠ 0 := by positivity
  rw [gridX, gridN]; push_cast; field_simp; ring

lemma gridX_lt {P b b' : ℕ} (h : b < b') : gridX P b < gridX P b' := by
  rw [gridX_eq, gridX_eq]
  have : (b : ℝ) < b' := by exact_mod_cast h
  have : (0 : ℝ) < 2 ^ P := by positivity
  gcongr

lemma gridX_le {P b b' : ℕ} (h : b ≤ b') : gridX P b ≤ gridX P b' := by
  rcases eq_or_lt_of_le h with rfl | h
  · exact le_rfl
  · exact (gridX_lt h).le

lemma one_lt_gridX (P b : ℕ) : 1 < gridX P b := by
  rw [gridX_eq]; have : (0 : ℝ) < (2 * b + 1) / 2 ^ P := by positivity
  linarith

lemma gridX_succ (P b : ℕ) : gridX P (b + 1) = gridX P b + 2 / 2 ^ P := by
  rw [gridX_eq, gridX_eq]; push_cast; ring

lemma gridN_odd (P b : ℕ) (hP : 1 ≤ P) : Odd (gridN P b) := by
  rw [gridN]
  obtain ⟨k, rfl⟩ : ∃ k, P = k + 1 := ⟨P - 1, by omega⟩
  exact ⟨2 ^ k + b, by rw [pow_succ]; ring⟩

/-! ### Grid points are never roots of a monic integer polynomial -/

lemma hval_odd {N : ℤ} (hN : Odd N) {P : ℕ} (hP : 1 ≤ P) : ∀ (l : List ℤ), l ≠ [] → l.getLastD 0 = 1 →
    Odd (hval N P l)
  | [], h, _ => absurd rfl h
  | [c], _, h => by
    have hc : c = 1 := h
    simp [hval, hc]
  | c :: d :: l, _, h => by
    have ih := hval_odd hN hP (d :: l) (List.cons_ne_nil _ _)
      (by rw [getLastD_cons_of_ne (List.cons_ne_nil _ _)] at h; exact h)
    simp only [hval]
    have he : Even (c * 2 ^ (P * (d :: l).length)) := by
      apply Even.mul_left
      apply (Int.even_pow' (by simp; omega)).2
      exact even_two
    exact he.add_odd (hN.mul ih)

/-- A monic trimmed list: its last entry is `1`. -/
def MonicL (F : List ℤ) : Prop := trim F = F ∧ lcL F = 1

lemma MonicL.ne_nil {F : List ℤ} (h : MonicL F) : F ≠ [] := by
  rintro rfl; have := h.2; simp [lcL, trim] at this

lemma MonicL.last {F : List ℤ} (h : MonicL F) : F.getLastD 0 = 1 := by
  have := h.2; rw [lcL, h.1] at this; exact this

lemma MonicL.toPoly_ne {F : List ℤ} (h : MonicL F) : toPoly F ≠ 0 := by
  intro e
  have := h.2
  rw [lcL_eq, e, leadingCoeff_zero] at this
  exact zero_ne_one this

lemma MonicL.eval_grid_ne {F : List ℤ} (h : MonicL F) {P : ℕ} (hP : 1 ≤ P) (b : ℕ) :
    (rP F).eval (gridX P b) ≠ 0 := by
  have ho := hval_odd (gridN_odd P b hP) hP F h.ne_nil h.last
  have hs := sign_hval (gridN P b) P F
  intro h0
  rw [← gridX, h0, sign_zero] at hs
  have : hval (gridN P b) P F = 0 := by simpa using hs
  rw [this] at ho
  exact Int.not_odd_zero ho

/-! ### Sign variations at grid points -/

/-- The sign of an integer (computable). -/
def sgnI (z : ℤ) : SignType := if 0 < z then 1 else if z < 0 then -1 else 0

lemma sgnI_eq (z : ℤ) : sgnI z = SignType.sign z := by
  unfold sgnI
  split_ifs with h1 h2
  · rw [sign_pos h1]
  · rw [sign_neg h2]
  · rw [show z = 0 by omega, sign_zero]

/-- The number of sign variations of the chain `ss` at the grid point `x(b)`. -/
def Vat (ss : List (List ℤ)) (P b : ℕ) : ℕ :=
  svar (ss.map fun s => sgnI (hval (gridN P b) P s))

lemma Vat_eq (ss : List (List ℤ)) (P b : ℕ) : Vat ss P b = V (ss.map rP) (gridX P b) := by
  rw [Vat, V, signs, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  rw [sgnI_eq, sign_hval]; rfl

/-- **Root counting between grid points.** -/
lemma Vat_count {F : List ℤ} {ss : List (List ℤ)} {P : ℕ} (hss : IsSturmSeq (rP F) (ss.map rP))
    (hg : ∀ b, (glast (ss.map rP)).eval (gridX P b) ≠ 0) {b b' : ℕ} (hb : b < b') :
    Vat ss P b = Vat ss P b' + (rootsIn (rP F) (gridX P b) (gridX P b')).card := by
  rw [Vat_eq, Vat_eq]
  exact hss.count (gridX_lt hb) (hg b) (hg b')

/-- The last element of a Sturm sequence of a divisor of `F` does not vanish on the grid. -/
lemma glast_grid_ne {F : List ℤ} (hF : MonicL F) {P : ℕ} (hP : 1 ≤ P) {G : ℝ[X]} {ss : List ℝ[X]}
    (hss : IsSturmSeq G ss) (hG : G ∣ rP F) (b : ℕ) : (glast ss).eval (gridX P b) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := hss.last_dvd.trans hG
  exact hF.eval_grid_ne hP b (by rw [hk, eval_mul, h0, zero_mul])

/-! ### Bisection -/

/-- Bisection on `[lo, hi]` with fuel; `vhi` caches `V(x(hi))`. Keeps the half containing the largest root. -/
def bisect (ss : List (List ℤ)) (P : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, hi, _ => (lo, hi)
  | f + 1, lo, hi, vhi =>
    if hi ≤ lo + 1 then (lo, hi) else
      if vhi < Vat ss P ((lo + hi) / 2) then bisect ss P f ((lo + hi) / 2) hi vhi
      else bisect ss P f lo ((lo + hi) / 2) (Vat ss P ((lo + hi) / 2))

/-- `ρ` is the largest real root of `F`. -/
def IsTop (G : ℝ[X]) (ρ : ℝ) : Prop := G.eval ρ = 0 ∧ ∀ y, G.eval y = 0 → y ≤ ρ

section Bisect

variable {F : List ℤ} {ss : List (List ℤ)} {P : ℕ}

/-- **The bisection invariant** `x(lo) < ρ ≤ x(hi)` is kept. -/
theorem bisect_inv (hss : IsSturmSeq (rP F) (ss.map rP)) (hg : ∀ b, (glast (ss.map rP)).eval (gridX P b) ≠ 0)
    {ρ : ℝ} (hρ : IsTop (rP F) ρ) : ∀ (f lo hi : ℕ), gridX P lo < ρ → ρ ≤ gridX P hi →
    gridX P (bisect ss P f lo hi (Vat ss P hi)).1 < ρ ∧ ρ ≤ gridX P (bisect ss P f lo hi (Vat ss P hi)).2
  | 0, lo, hi, h1, h2 => ⟨h1, h2⟩
  | f + 1, lo, hi, h1, h2 => by
    have hF0 : rP F ≠ 0 := hss.F_ne
    have hlh : lo < hi := by
      by_contra h; push Not at h; exact absurd (h1.trans_le h2) (not_lt.2 (gridX_le h))
    simp only [bisect]
    split_ifs with hle hv
    · exact ⟨h1, h2⟩
    · -- a root in `(x(mid), x(hi)]`
      apply bisect_inv hss hg hρ f _ _ _ h2
      have hc := Vat_count hss hg (show (lo + hi) / 2 < hi by omega)
      have hpos : 0 < (rootsIn (rP F) (gridX P ((lo + hi) / 2)) (gridX P hi)).card := by omega
      obtain ⟨y, hy⟩ := Finset.card_pos.1 hpos
      obtain ⟨hy0, hy1, -⟩ := (mem_rootsIn hF0).1 hy
      exact hy1.trans_le (hρ.2 y hy0)
    · -- no root in `(x(mid), x(hi)]`
      refine bisect_inv hss hg hρ f _ _ h1 ?_
      have hc := Vat_count hss hg (show (lo + hi) / 2 < hi by omega)
      have h0 : (rootsIn (rP F) (gridX P ((lo + hi) / 2)) (gridX P hi)).card = 0 := by omega
      by_contra hlt; push Not at hlt
      have : ρ ∈ rootsIn (rP F) (gridX P ((lo + hi) / 2)) (gridX P hi) :=
        (mem_rootsIn hF0).2 ⟨hρ.1, hlt, h2⟩
      rw [Finset.card_eq_zero.1 h0] at this
      exact Finset.notMem_empty _ this

/-- **The bisection ends with adjacent grid points.** -/
theorem bisect_gap : ∀ (f lo hi vhi : ℕ), hi - lo ≤ 2 ^ f →
    (bisect ss P f lo hi vhi).2 ≤ (bisect ss P f lo hi vhi).1 + 1
  | 0, lo, hi, vhi, h => by simp [bisect] at h ⊢; omega
  | f + 1, lo, hi, vhi, h => by
    simp only [bisect]
    split_ifs with hle hv
    · exact hle
    · exact bisect_gap f _ _ _ (by rw [pow_succ] at h; omega)
    · exact bisect_gap f _ _ _ (by rw [pow_succ] at h; omega)

end Bisect

/-! ### The isolation step -/

/-- The root bound: every real root of `F` is less than `‖F‖₁`. -/
def rootR (F : List ℤ) : ℕ := (Exact.lnorm F).toNat

/-- The right end of the search: `x(B) > ‖F‖₁` for `B = ‖F‖₁ · 2^{P-1}`. -/
def bTop (F : List ℤ) (P : ℕ) : ℕ := rootR F * 2 ^ (P - 1)

/-- The Sturm sequence of `F`. -/
def sturmSeq (F : List ℤ) : List (List ℤ) := pprs (trim F).length F (Dyadic.derivL F)

/-- The last element `g` (a gcd of `F` and `F'`) of the Sturm sequence. -/
def gcdL (F : List ℤ) : List ℤ := (sturmSeq F).getLastD []

/-- The final interval of the bisection on `[0, B]`. -/
def isoPair (F : List ℤ) (P : ℕ) : ℕ × ℕ :=
  bisect (sturmSeq F) P (Nat.size (bTop F P)) 0 (bTop F P) (Vat (sturmSeq F) P (bTop F P))

/-- **Step 3, isolation of the largest real root `ρ > 1` and the simplicity test**: `some lo` means
`x(lo) < ρ ≤ x(lo + 1)` and the Sturm sequence of `g = gcd(F, F')` finds no root of `g` in this interval. -/
def rootLo (F : List ℤ) (P : ℕ) : Option ℕ :=
  if Vat (sturmSeq F) P 0 ≤ Vat (sturmSeq F) P (bTop F P) then none else
    if Vat (sturmSeq (gcdL F)) P (isoPair F P).1 = Vat (sturmSeq (gcdL F)) P (isoPair F P).2
    then some (isoPair F P).1 else none

/-! ### Specification of the isolation step -/

lemma lnorm_nonneg' (p : List ℤ) : 0 ≤ Exact.lnorm p := by
  unfold Exact.lnorm
  exact List.sum_nonneg (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg y)

lemma coeff_rP (F : List ℤ) (i : ℕ) : (rP F).coeff i = (F.getD i 0 : ℝ) := by
  rw [rP_eq, coeff_map, coeff_toPoly]; rfl

lemma MonicL.natDegree {F : List ℤ} (hF : MonicL F) : (rP F).natDegree + 1 = F.length := by
  have h := natDegree_toPoly F hF.toPoly_ne
  rw [hF.1] at h
  rw [rP_eq, natDegree_map_eq_of_injective (Int.castRingHom ℝ).injective_int]
  exact h

/-- **Root bound**: every real root of a monic `F` has `|y| < ‖F‖₁`. -/
theorem root_lt_lnorm {F : List ℤ} (hF : MonicL F) {y : ℝ} (hy : (rP F).eval y = 0) :
    |y| < (Exact.lnorm F : ℝ) := by
  set d := (rP F).natDegree
  have hlen := hF.natDegree
  have hlast : (F.getD d 0 : ℝ) = 1 := by
    have := getD_length_sub_one hF.ne_nil
    rw [show F.length - 1 = d by omega, hF.last] at this
    rw [this]; simp
  set S := ∑ i ∈ Finset.range d, |((F.getD i 0 : ℤ) : ℝ)|
  have hS : (Exact.lnorm F : ℝ) = S + 1 := by
    rw [← Exact.sum_getD_abs, ← hlen, Finset.sum_range_succ, hlast, abs_one]
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [hS]
  by_contra hle
  push Not at hle
  have hy1 : 1 ≤ |y| := by linarith
  have hy' : ∑ i ∈ Finset.range d, (rP F).coeff i * y ^ i + y ^ d = 0 := by
    have := hy
    rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_rP, hlast, one_mul] at this
    exact this
  clear hy
  have hd : 1 ≤ d := by
    by_contra h0; push Not at h0
    have : d = 0 := by omega
    rw [this, Finset.sum_range_zero, pow_zero] at hy'; norm_num at hy'
  have key : |y| ^ d ≤ S * |y| ^ (d - 1) := by
    have e : y ^ d = -∑ i ∈ Finset.range d, (rP F).coeff i * y ^ i := by linarith [hy']
    rw [← abs_pow, e, abs_neg, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul, abs_pow, coeff_rP]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by simp at hi; omega)) (abs_nonneg _)
  have hpos : 0 < |y| ^ (d - 1) := by positivity
  have : |y| ^ d = |y| * |y| ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
  rw [this] at key
  have : |y| ≤ S := le_of_mul_le_mul_right key hpos
  linarith

lemma gridX_bTop {F : List ℤ} {P : ℕ} (hP : 1 ≤ P) : (Exact.lnorm F : ℝ) < gridX P (bTop F P) := by
  rw [gridX_eq, bTop, rootR]
  have h0 := lnorm_nonneg' F
  have e : ((((Exact.lnorm F).toNat * 2 ^ (P - 1) : ℕ) : ℝ)) = (Exact.lnorm F : ℝ) * 2 ^ (P - 1) := by
    push_cast; rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  rw [e]
  have h2 : (2 : ℝ) ^ P = 2 * 2 ^ (P - 1) := by rw [← pow_succ']; congr 1; omega
  have hp : (0 : ℝ) < 2 ^ (P - 1) := by positivity
  rw [h2]
  have : 2 * ((Exact.lnorm F : ℝ) * 2 ^ (P - 1)) / (2 * 2 ^ (P - 1)) = (Exact.lnorm F : ℝ) := by
    field_simp
  have : (2 * ((Exact.lnorm F : ℝ) * 2 ^ (P - 1)) + 1) / (2 * 2 ^ (P - 1)) > (Exact.lnorm F : ℝ) := by
    rw [gt_iff_lt, lt_div_iff₀ (by positivity)]; nlinarith
  linarith

/-- The largest real root exists once there is a root. -/
lemma exists_top {G : ℝ[X]} (hG : G ≠ 0) {y : ℝ} (hy : G.eval y = 0) : ∃ ρ, IsTop G ρ ∧ y ≤ ρ := by
  have hne : G.roots.toFinset.Nonempty := ⟨y, Multiset.mem_toFinset.2 ((mem_roots hG).2 hy)⟩
  refine ⟨G.roots.toFinset.max' hne, ⟨?_, fun z hz => ?_⟩, ?_⟩
  · have := G.roots.toFinset.max'_mem hne
    exact (mem_roots hG).1 (Multiset.mem_toFinset.1 this)
  · exact Finset.le_max' _ _ (Multiset.mem_toFinset.2 ((mem_roots hG).2 hz))
  · exact Finset.le_max' _ _ (Multiset.mem_toFinset.2 ((mem_roots hG).2 hy))

lemma rP_getLastD : ∀ (l : List (List ℤ)), l ≠ [] → rP (l.getLastD []) = glast (l.map rP)
  | [], h => absurd rfl h
  | [a], _ => rfl
  | a :: b :: l, _ => by
    rw [List.map_cons, List.map_cons, glast_cons_cons, ← List.map_cons, ← rP_getLastD (b :: l) (by simp)]
    simp

lemma sturmSeq_ne_nil (F : List ℤ) : sturmSeq F ≠ [] := by
  obtain ⟨l, hl⟩ := pprs_head (trim F).length F (Dyadic.derivL F)
  rw [sturmSeq, hl]; exact List.cons_ne_nil _ _

lemma sturmSeq_spec {F : List ℤ} (hF : toPoly F ≠ 0) : IsSturmSeq (rP F) ((sturmSeq F).map rP) :=
  pprs_isSturmSeq hF le_rfl

lemma rP_gcdL {F : List ℤ} : rP (gcdL F) = glast ((sturmSeq F).map rP) :=
  rP_getLastD _ (sturmSeq_ne_nil F)

lemma gcdL_ne {F : List ℤ} (hF : toPoly F ≠ 0) : toPoly (gcdL F) ≠ 0 := by
  intro h
  have := (sturmSeq_spec hF).rem.glast_ne
  rw [← rP_gcdL, rP_eq, h, Polynomial.map_zero] at this
  exact this rfl

/-- The data of a successful isolation. -/
structure RootIso (F : List ℤ) (P lo : ℕ) (ρ : ℝ) : Prop where
  top : IsTop (rP F) ρ
  lo_lt : gridX P lo < ρ
  le_hi : ρ ≤ gridX P (lo + 1)
  simple : (derivative (rP F)).eval ρ ≠ 0

/-- **Soundness of the isolation step**: `some lo` gives the largest real root `ρ`, simple, in
`(x(lo), x(lo + 1)]`. -/
theorem rootLo_some {F : List ℤ} (hF : MonicL F) {P : ℕ} (hP : 1 ≤ P) {lo : ℕ} (h : rootLo F P = some lo) :
    ∃ ρ, RootIso F P lo ρ := by
  have hF0 := hF.toPoly_ne
  have hss := sturmSeq_spec hF0
  have hg : ∀ b, (glast ((sturmSeq F).map rP)).eval (gridX P b) ≠ 0 :=
    glast_grid_ne hF hP hss dvd_rfl
  unfold rootLo at h
  split_ifs at h with h1 h2
  simp only [Option.some.injEq] at h
  push Not at h1
  set B := bTop F P
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h0 | h0
    · rw [h0] at h1; exact absurd h1 (lt_irrefl _)
    · exact h0
  have hc := Vat_count hss hg hB
  obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < (rootsIn (rP F) (gridX P 0) (gridX P B)).card by omega)
  obtain ⟨hy0, hy1, -⟩ := (mem_rootsIn hss.F_ne).1 hy
  obtain ⟨ρ, hρ, hyρ⟩ := exists_top hss.F_ne hy0
  have hρB : ρ ≤ gridX P B :=
    ((le_abs_self ρ).trans (root_lt_lnorm hF hρ.1).le).trans (gridX_bTop hP).le
  set r := isoPair F P
  have hinv : gridX P r.1 < ρ ∧ ρ ≤ gridX P r.2 :=
    bisect_inv hss hg hρ (Nat.size B) 0 B (hy1.trans_le hyρ) hρB
  have hgap : r.2 ≤ r.1 + 1 := bisect_gap (ss := sturmSeq F) (P := P) (Nat.size B) 0 B (Vat (sturmSeq F) P B)
    (by simpa using (Nat.lt_size_self B).le)
  have hlt : r.1 < r.2 := by
    by_contra hc'; push Not at hc'
    exact absurd (hinv.1.trans_le hinv.2) (not_lt.2 (gridX_le hc'))
  have hr2 : r.2 = r.1 + 1 := by omega
  -- the gcd test
  have hG0 := gcdL_ne hF0
  have hssg := sturmSeq_spec hG0
  have hdvd : rP (gcdL F) ∣ rP F := by rw [rP_gcdL]; exact hss.last_dvd
  have hgg : ∀ b, (glast ((sturmSeq (gcdL F)).map rP)).eval (gridX P b) ≠ 0 :=
    glast_grid_ne hF hP hssg hdvd
  have hcg := Vat_count hssg hgg hlt
  rw [h2] at hcg
  have hcard : (rootsIn (rP (gcdL F)) (gridX P r.1) (gridX P r.2)).card = 0 := by omega
  rw [← h]
  refine ⟨ρ, hρ, hinv.1, hr2 ▸ hinv.2, fun hd => ?_⟩
  have hgρ : (rP (gcdL F)).eval ρ = 0 := by
    rw [rP_gcdL]; exact (hss.last_eval_eq_zero_iff ρ).2 ⟨hρ.1, hd⟩
  have : ρ ∈ rootsIn (rP (gcdL F)) (gridX P r.1) (gridX P r.2) :=
    (mem_rootsIn hssg.F_ne).2 ⟨hgρ, hinv.1, hinv.2⟩
  rw [Finset.card_eq_zero.1 hcard] at this
  exact Finset.notMem_empty _ this

/-- **Completeness of the isolation step**: if the largest real root `ρ` exceeds `x(0)`, is simple, and every
multiple real root is at most `ρ - 2/2^P`, the isolation succeeds. -/
theorem rootLo_isSome {F : List ℤ} (hF : MonicL F) {P : ℕ} (hP : 1 ≤ P) {ρ : ℝ} (hρ : IsTop (rP F) ρ)
    (h0 : gridX P 0 < ρ) (hsep : ∀ y, (rP F).eval y = 0 → (derivative (rP F)).eval y = 0 → y ≤ ρ - 2 / 2 ^ P) :
    ∃ lo, rootLo F P = some lo ∧ RootIso F P lo ρ := by
  have hF0 := hF.toPoly_ne
  have hss := sturmSeq_spec hF0
  have hg : ∀ b, (glast ((sturmSeq F).map rP)).eval (gridX P b) ≠ 0 :=
    glast_grid_ne hF hP hss dvd_rfl
  set B := bTop F P
  have hρB : ρ ≤ gridX P B :=
    ((le_abs_self ρ).trans (root_lt_lnorm hF hρ.1).le).trans (gridX_bTop hP).le
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with hb | hb
    · rw [hb] at hρB; linarith
    · exact hb
  have hc := Vat_count hss hg hB
  have hρmem : ρ ∈ rootsIn (rP F) (gridX P 0) (gridX P B) := (mem_rootsIn hss.F_ne).2 ⟨hρ.1, h0, hρB⟩
  have hpos := Finset.card_pos.2 ⟨ρ, hρmem⟩
  set r := isoPair F P
  have hinv : gridX P r.1 < ρ ∧ ρ ≤ gridX P r.2 := bisect_inv hss hg hρ (Nat.size B) 0 B h0 hρB
  have hgap : r.2 ≤ r.1 + 1 := bisect_gap (ss := sturmSeq F) (P := P) (Nat.size B) 0 B (Vat (sturmSeq F) P B)
    (by simpa using (Nat.lt_size_self B).le)
  have hlt : r.1 < r.2 := by
    by_contra hc'; push Not at hc'
    exact absurd (hinv.1.trans_le hinv.2) (not_lt.2 (gridX_le hc'))
  have hr2 : r.2 = r.1 + 1 := by omega
  have hG0 := gcdL_ne hF0
  have hssg := sturmSeq_spec hG0
  have hdvd : rP (gcdL F) ∣ rP F := by rw [rP_gcdL]; exact hss.last_dvd
  have hgg : ∀ b, (glast ((sturmSeq (gcdL F)).map rP)).eval (gridX P b) ≠ 0 :=
    glast_grid_ne hF hP hssg hdvd
  have hcg := Vat_count hssg hgg hlt
  have hcard : (rootsIn (rP (gcdL F)) (gridX P r.1) (gridX P r.2)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨hy0, hy1, hy2⟩ := (mem_rootsIn hssg.F_ne).1 hy
    rw [rP_gcdL] at hy0
    obtain ⟨hF', hd'⟩ := (hss.last_eval_eq_zero_iff y).1 hy0
    have := hsep y hF' hd'
    have hw : gridX P r.2 = gridX P r.1 + 2 / 2 ^ P := by rw [hr2, gridX_succ]
    linarith [hinv.2]
  refine ⟨r.1, ?_, hρ, hinv.1, hr2 ▸ hinv.2, fun hd => ?_⟩
  · have c1 : ¬ (Vat (sturmSeq F) P 0 ≤ Vat (sturmSeq F) P (bTop F P)) := by
      show ¬ (Vat (sturmSeq F) P 0 ≤ Vat (sturmSeq F) P B); omega
    have c2 : Vat (sturmSeq (gcdL F)) P (isoPair F P).1 = Vat (sturmSeq (gcdL F)) P (isoPair F P).2 := by
      show Vat _ P r.1 = Vat _ P r.2; omega
    rw [rootLo, if_neg c1, if_pos c2]
  · have := hsep ρ hρ.1 hd
    have : (0 : ℝ) < 2 / 2 ^ P := by positivity
    linarith

end QuiverMutation.Paper.LPoly
