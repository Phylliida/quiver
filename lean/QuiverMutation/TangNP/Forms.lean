import QuiverMutation.TangNP.Excursion
import QuiverMutation.TangNP.Rows

/-!
# Growth forms at the cube states (Tang §9)

Tang (hexagon:2611.00163), §9: "If `|S| ≠ K`, the principal matrix has the growth form above. When
`|S| < K`, take `D = {u_i : i ∉ S}`, `U = {u_i : i ∈ S}`, the `O`-class `{q}` and the `I`-class of four
clones. When `|S| > K`, swap the two groups of controls and interchange the output classes." and "At an
intermediate state [of the output cube], the two control groups are the `O`- and `I`-classes, ordered in
the direction of the cross-control arrows. The return set consists of the outputs pointing towards the
`O`-class, and the other outputs form `U`."

* `GF_PA_lt`, `GF_PA_gt`, `GF_PAout_pos`, `GF_PAout_neg`: these four growth forms.
* `Big`: some control-control entry is nonzero, or some control-output entry exceeds `a = 2h` in absolute
  value. It is monotone in the absolute entries; the endpoint does not have it; the first move of every
  excursion produces it (`big_PA_lt_q`, ...).
-/

namespace TangNP

open QuiverMutation Matrix Tang

variable {m : ℕ}

/-! ### `|S| < K` -/

/-- Levels for `|S| < K`: `D = S^c` (0), `O = {q}` (1), `U = S` (2), `I = clones` (3). -/
def lvLt (S : Finset (Fin m)) : V m → ℤ
  | Sum.inl i => if i ∈ S then 2 else 0
  | Sum.inr none => 1
  | Sum.inr (some _) => 3

/-- Levels for `|S| > K`: `D = S` (0), `O = clones` (1), `U = S^c` (2), `I = {q}` (3). -/
def lvGt (S : Finset (Fin m)) : V m → ℤ
  | Sum.inl i => if i ∈ S then 0 else 2
  | Sum.inr none => 3
  | Sum.inr (some _) => 1

/-- Levels in the output cube when the cross-control weight is positive (`S → S^c`): `O = S` (1),
`I = S^c` (3), `D` = outputs pointing to `S` (mutated clones, unmutated `q`) (0), `U` = the others (2). -/
def lvPos (S : Finset (Fin m)) (T : Finset (Option (Fin 4))) : V m → ℤ
  | Sum.inl i => if i ∈ S then 1 else 3
  | Sum.inr none => if none ∈ T then 2 else 0
  | Sum.inr (some j) => if some j ∈ T then 0 else 2

/-- Levels in the output cube when the cross-control weight is negative (`S^c → S`): `O = S^c` (1),
`I = S` (3), `D` = outputs pointing to `S^c` (unmutated clones, mutated `q`) (0), `U` = the others. -/
def lvNeg (S : Finset (Fin m)) (T : Finset (Option (Fin 4))) : V m → ℤ
  | Sum.inl i => if i ∈ S then 3 else 1
  | Sum.inr none => if none ∈ T then 0 else 2
  | Sum.inr (some j) => if some j ∈ T then 2 else 0

/-- Case analysis for the growth-form checks. -/
macro "gfcase" : tactic => `(tactic| (
  (simp only [lvLt, lvGt, lvPos, lvNeg, PA, ooA, oe, sg, PAout, tg, chi] at *) <;>
  (try split_ifs at *) <;> (try norm_num at *) <;> (try nlinarith)))

theorem GF_PA_lt {h : ℤ} (hh : 2 ≤ h) {K : ℕ} {S : Finset (Fin m)} (hS : S.card < K) :
    GF (PA h K S) (lvLt S) 0 2 3 := by
  have hc : 2 * h ^ 2 ≤ 2 * h ^ 2 * ((K : ℤ) - S.card) := by
    have : (1 : ℤ) ≤ (K : ℤ) - S.card := by have := hS; omega
    nlinarith
  have h2 : 2 * h < 2 * h ^ 2 := by nlinarith
  refine ⟨?_, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | _ | j) <;> gfcase
  · rintro (i | _ | j) <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') hxy <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') hx hy <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') hx hxy <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') hd hy1 hy2 <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') hd hy <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') (i'' | _ | j'') hd ho1 ho2 hi <;> gfcase <;>
      constructor <;> nlinarith

theorem GF_PA_gt {h : ℤ} (hh : 2 ≤ h) {K : ℕ} {S : Finset (Fin m)} (hS : K < S.card) :
    GF (PA h K S) (lvGt S) 0 2 3 := by
  have hc : 2 * h ^ 2 * ((K : ℤ) - S.card) ≤ -(2 * h ^ 2) := by
    have : (K : ℤ) - S.card ≤ -1 := by have := hS; omega
    nlinarith
  have h2 : 2 * h < 2 * h ^ 2 := by nlinarith
  refine ⟨?_, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | _ | j) <;> gfcase
  · rintro (i | _ | j) <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') hxy <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') hx hy <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') hx hxy <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') hd hy1 hy2 <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') hd hy <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') (i'' | _ | j'') hd ho1 ho2 hi <;> gfcase <;>
      constructor <;> nlinarith

/-- The integer count `r - 4e` of a set of outputs. -/
def nT (T : Finset (Option (Fin 4))) : ℤ := ∑ o ∈ T, (if o = none then -4 else 1)

lemma wt_eq (h : ℤ) (T : Finset (Option (Fin 4))) : wt h T = h ^ 2 * nT T := by
  unfold wt nT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  cases o <;> simp [ow] <;> ring

lemma nT_eq_zero : ∀ T : Finset (Option (Fin 4)), nT T = 0 → T = ∅ ∨ T = Finset.univ := by
  unfold nT; decide

theorem GF_PAout_pos {h : ℤ} (hh : 3 ≤ h) (S : Finset (Fin m)) {T : Finset (Option (Fin 4))}
    (hT : 0 < wt h T) : GF (PAout h S T) (lvPos S T) 0 2 3 := by
  have hw : h ^ 2 ≤ wt h T := by
    rw [wt_eq] at hT ⊢
    have : 0 < nT T := by
      by_contra hc; have hc' := not_lt.1 hc; nlinarith [sq_nonneg h]
    nlinarith
  have h2 : 2 * h < h ^ 2 := by nlinarith
  refine ⟨?_, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | _ | j) <;> gfcase
  · rintro (i | _ | j) <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') hxy <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') hx hy <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') hx hxy <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') hd hy1 hy2 <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') hd hy <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') (i'' | _ | j'') hd ho1 ho2 hi <;> gfcase <;>
      constructor <;> nlinarith

theorem GF_PAout_neg {h : ℤ} (hh : 3 ≤ h) (S : Finset (Fin m)) {T : Finset (Option (Fin 4))}
    (hT : wt h T < 0) : GF (PAout h S T) (lvNeg S T) 0 2 3 := by
  have hw : wt h T ≤ -h ^ 2 := by
    rw [wt_eq] at hT ⊢
    have : nT T < 0 := by
      by_contra hc; have hc' := not_lt.1 hc; nlinarith [sq_nonneg h]
    nlinarith
  have h2 : 2 * h < h ^ 2 := by nlinarith
  refine ⟨?_, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | _ | j) <;> gfcase
  · rintro (i | _ | j) <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') hxy <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') hx hy <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') hx hxy <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') hd hy1 hy2 <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') hd hy <;> gfcase
  · rintro (i | _ | j) (i' | _ | j') (i'' | _ | j'') hd ho1 ho2 hi <;> gfcase <;>
      constructor <;> nlinarith

/-! ### The property `Big` -/

/-- Some control-control entry is nonzero, or some control-output entry exceeds `a = 2h`. -/
def Big (h : ℤ) (P : Matrix (V m) (V m) ℤ) : Prop :=
  (∃ i k, P (Sum.inl i) (Sum.inl k) ≠ 0) ∨ (∃ i o, 2 * h < |P (Sum.inl i) (Sum.inr o)|)

lemma big_mono (h : ℤ) (P P' : Matrix (V m) (V m) ℤ) (hA : AbsLe P P') (hB : Big h P) : Big h P' := by
  rcases hB with ⟨i, k, hik⟩ | ⟨i, o, hio⟩
  · left; refine ⟨i, k, fun h0 => hik ?_⟩
    have := hA (Sum.inl i) (Sum.inl k); rw [h0, abs_zero] at this; exact abs_nonpos_iff.1 this
  · right; exact ⟨i, o, lt_of_lt_of_le hio (hA _ _)⟩

lemma big_smul (h : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (P : Matrix (V m) (V m) ℤ) :
    Big h (ε • P) ↔ Big h P := by
  rcases hε with rfl | rfl <;> simp [Big]

/-- No control-cube state is `Big`. -/
lemma not_big_PA (h : ℤ) (hh : 0 ≤ h) (K : ℕ) (S : Finset (Fin m)) : ¬ Big h (PA h K S) := by
  rintro (⟨i, k, hik⟩ | ⟨i, o, hio⟩)
  · exact hik (by simp [PA])
  · rcases o with _ | j <;> simp [PA, oe, sg, abs_mul] at hio <;> split_ifs at hio <;>
      simp [abs_of_nonneg hh] at hio <;> linarith

/-- The first move at `q` of an excursion from `|S| < K` is `Big`. -/
lemma big_PA_lt_q {h : ℤ} (hh : 2 ≤ h) {K : ℕ} {S : Finset (Fin m)} (hS : S.card < K) {i : Fin m}
    (hi : i ∉ S) : Big h (gmutate (Sum.inr none) (PA h K S)) := by
  right
  refine ⟨i, some 0, ?_⟩
  have hc : 2 * h ^ 2 ≤ 2 * h ^ 2 * ((K : ℤ) - S.card) := by
    have : (1 : ℤ) ≤ (K : ℤ) - S.card := by have := hS; omega
    nlinarith
  rw [gmutate_apply_of_ne (by simp) (by simp)]
  simp only [PA, ooA, oe, sg, hi, if_false]
  rw [show -2 * h * -1 = 2 * h by ring, corr_of_nonneg_nonneg (by linarith) (by nlinarith)]
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith

/-- The first move at a clone of an excursion from `|S| < K` is `Big`. -/
lemma big_PA_lt_clone {h : ℤ} (hh : 2 ≤ h) {K : ℕ} {S : Finset (Fin m)} (hS : S.card < K)
    {i : Fin m} (hi : i ∉ S) (j : Fin 4) : Big h (gmutate (Sum.inr (some j)) (PA h K S)) := by
  right
  refine ⟨i, none, ?_⟩
  have hc : 2 * h ^ 2 ≤ 2 * h ^ 2 * ((K : ℤ) - S.card) := by
    have : (1 : ℤ) ≤ (K : ℤ) - S.card := by have := hS; omega
    nlinarith
  rw [gmutate_apply_of_ne (by simp) (by simp)]
  simp only [PA, ooA, oe, sg, hi, if_false]
  rw [show h * -1 = -h by ring, corr_of_nonpos_nonpos (by linarith) (by nlinarith)]
  rw [abs_of_nonpos (by nlinarith)]
  nlinarith

/-- The first move at `q` of an excursion from `|S| > K` is `Big`. -/
lemma big_PA_gt_q {h : ℤ} (hh : 2 ≤ h) {K : ℕ} {S : Finset (Fin m)} (hS : K < S.card) {i : Fin m}
    (hi : i ∈ S) : Big h (gmutate (Sum.inr none) (PA h K S)) := by
  right
  refine ⟨i, some 0, ?_⟩
  have hc : 2 * h ^ 2 * ((K : ℤ) - S.card) ≤ -(2 * h ^ 2) := by
    have : (K : ℤ) - S.card ≤ -1 := by have := hS; omega
    nlinarith
  rw [gmutate_apply_of_ne (by simp) (by simp)]
  simp only [PA, ooA, oe, sg, hi, if_true, mul_one]
  rw [corr_of_nonpos_nonpos (by linarith) (by nlinarith)]
  rw [abs_of_nonpos (by nlinarith)]
  nlinarith

/-- The first move at a clone of an excursion from `|S| > K` is `Big`. -/
lemma big_PA_gt_clone {h : ℤ} (hh : 2 ≤ h) {K : ℕ} {S : Finset (Fin m)} (hS : K < S.card)
    {i : Fin m} (hi : i ∈ S) (j : Fin 4) : Big h (gmutate (Sum.inr (some j)) (PA h K S)) := by
  right
  refine ⟨i, none, ?_⟩
  have hc : 2 * h ^ 2 * ((K : ℤ) - S.card) ≤ -(2 * h ^ 2) := by
    have : (K : ℤ) - S.card ≤ -1 := by have := hS; omega
    nlinarith
  rw [gmutate_apply_of_ne (by simp) (by simp)]
  simp only [PA, ooA, oe, sg, hi, if_true, mul_one]
  rw [corr_of_nonneg_nonneg (by linarith) (by nlinarith)]
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith

/-- Intermediate output-cube states are `Big`. -/
lemma big_PAout {h : ℤ} {S : Finset (Fin m)} {T : Finset (Option (Fin 4))} (hT : wt h T ≠ 0)
    {i k : Fin m} (hi : i ∈ S) (hk : k ∉ S) : Big h (PAout h S T) := by
  left
  exact ⟨i, k, by simp [PAout, chi, hi, hk, hT]⟩

end TangNP
