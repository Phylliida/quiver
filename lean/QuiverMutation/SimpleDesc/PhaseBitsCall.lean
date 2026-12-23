import QuiverMutation.SimpleDesc.PhaseBitsOuter

/-!
# PHASE bit sizes, part 2: inside a call (`PHASE-PROOF.md` §11 "Bits")

A call context `c = ⟨E, h, y⟩` is summarized by one parameter `K` (`CtxK c K`: the frame facts `CtxOK c`,
`2 ≤ K`, `|A_ab| ≤ K` for the pairing matrix `A = E + Eᵀ`, heights `≤ K`). For a reachable outer state,
`K = 2^(Z+1)·s·4^((Z+1)(22n(n+1)Z + n))` works (`ReachPh.ctxK`).

Every elementary action of a call (sweep firings, PD-sort firings, enlargement firings, affine operations) starts
from a total `W` satisfying the counting invariant `TP c W₀ A W` (the instance `elemT_tp` of the generic framework
`ElemT`), and a phase starts from `TP c W ∅ W`. At such a state (`CtxK.tp`): `W ≥ 0`, `32‖W‖₁ < H`, so
`1 + ‖W‖₁ ≤ K`, pairings `|p_j| ≤ K²`, signed height in `(0, K]` (sharper than §11's `‖U_call + T‖₁ < 5H₀/2`).

* `CtxK.p_le`, `CtxK.ht_le`: `|p_j(W)|, |h(W)| ≤ K(1 + ‖W‖₁)` for every `W`.
* `CtxK.fire_tp`: a firing from a `TP` state (including a final failing one): amount `≤ K²`, new total
  `1 + ‖W'‖₁ ≤ K³`, new pairings and the tested height `≤ K⁴`.
* Growth vectors: `0 ≤ b ≤ 6` is kept by every increment and every insertion (`grow_step_range`,
  `update_range`, `GI.range`), and `|(G b)_l| ≤ 6nK` (`CtxK.gb_le`).
* `CtxK.fallback`: the affine fallback `g, k, β = e_i + k d, a, W + aβ` (`≤ 6nK, 3K, 19nK, 19nK³`, then
  `362n²K⁴` and tested values `≤ 362n²K⁵`).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ}

/-! ### Norms -/

/-- The `ℓ₁` norm of a vector. -/
def nrm (W : Vec n) : ℤ := ∑ k, |W k|

lemma nrm_nonneg (W : Vec n) : 0 ≤ nrm W := sum_nonneg fun _ _ => abs_nonneg _

lemma abs_le_nrm (W : Vec n) (l : Fin n) : |W l| ≤ nrm W :=
  single_le_sum (f := fun k => |W k|) (fun _ _ => abs_nonneg _) (mem_univ l)

lemma nrm_add_le (W V : Vec n) : nrm (W + V) ≤ nrm W + nrm V := by
  unfold nrm; rw [← sum_add_distrib]; exact sum_le_sum fun k _ => abs_add_le _ _

lemma nrm_smul (a : ℤ) (V : Vec n) : nrm (a • V) = |a| * nrm V := by
  unfold nrm; rw [mul_sum]; exact sum_congr rfl fun k _ => by simp [abs_mul]

lemma nrm_ev (i : Fin n) : nrm (ev i) = 1 := sum_abs_ev i

/-- A sum of `≤ n` terms of absolute value `≤ X`. -/
lemma abs_sum_le_card {J : Finset (Fin n)} {f : Fin n → ℤ} {X : ℤ} (hX : 0 ≤ X) (hf : ∀ l ∈ J, |f l| ≤ X) :
    |∑ l ∈ J, f l| ≤ n * X := by
  calc |∑ l ∈ J, f l| ≤ ∑ l ∈ J, |f l| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ J, X := sum_le_sum hf
    _ = J.card * X := by rw [sum_const, nsmul_eq_mul]
    _ ≤ n * X := by
        apply mul_le_mul_of_nonneg_right _ hX
        have := card_le_univ J; simp only [Fintype.card_fin] at this; exact_mod_cast this

/-! ### The call context -/

/-- **A call context with size parameter `K`.** -/
structure CtxK (c : Ctx n) (K : ℤ) : Prop where
  ok : CtxOK c
  two : 2 ≤ K
  G : ∀ a b, |c.G a b| ≤ K
  h : ∀ j, c.h j ≤ K

variable {c : Ctx n} {K : ℤ}

lemma CtxK.n_pos (_hc : CtxK c K) : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) c.y.isLt

lemma CtxK.abs_h (hc : CtxK c K) (j : Fin n) : |c.h j| ≤ K := by
  rw [abs_of_pos (hc.ok.hpos j)]; exact hc.h j

/-- Pairings of any total: `|p_j(W)| ≤ K(1 + ‖W‖₁)`. -/
lemma CtxK.p_le (hc : CtxK c K) (W : Vec n) (j : Fin n) : |c.p W j| ≤ K * (1 + nrm W) := by
  unfold Ctx.p
  calc |c.G c.y j - ∑ l, W l * c.G l j| ≤ |c.G c.y j| + |∑ l, W l * c.G l j| := abs_sub _ _
    _ ≤ K + ∑ l, |W l| * K := add_le_add (hc.G _ _) (le_trans (abs_sum_le_sum_abs _ _)
        (sum_le_sum fun l _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc.G _ _) (abs_nonneg _)))
    _ = K * (1 + nrm W) := by rw [nrm, ← sum_mul]; ring

/-- Signed heights of any total: `|h(W)| ≤ K(1 + ‖W‖₁)`. -/
lemma CtxK.ht_le (hc : CtxK c K) (W : Vec n) : |c.ht W| ≤ K * (1 + nrm W) := by
  unfold Ctx.ht dotProduct
  calc |c.h c.y - ∑ l, c.h l * W l| ≤ |c.h c.y| + |∑ l, c.h l * W l| := abs_sub _ _
    _ ≤ K + ∑ l, K * |W l| := add_le_add (hc.abs_h _) (le_trans (abs_sum_le_sum_abs _ _)
        (sum_le_sum fun l _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc.abs_h _) (abs_nonneg _)))
    _ = K * (1 + nrm W) := by rw [nrm, ← mul_sum]; ring

lemma nrm_fire (c : Ctx n) (W : Vec n) (i : Fin n) : nrm (c.fire W i) ≤ nrm W + |c.p W i| := by
  unfold Ctx.fire
  calc nrm (W + c.p W i • ev i) ≤ nrm W + nrm (c.p W i • ev i) := nrm_add_le _ _
    _ = nrm W + |c.p W i| := by rw [nrm_smul, nrm_ev, mul_one]

/-! ### States of a call -/

lemma TP.nrm_lt (hc : CtxOK c) {W₀ W : Vec n} {A : Finset (Fin n)} (hP : TP c W₀ A W) :
    32 * nrm W < c.H := by
  have h1 := sum_abs_le_dot hc hP.W0
  have h2 := hP.big
  have : c.ht W = c.H - c.h ⬝ᵥ W := rfl
  unfold nrm; omega

/-- **A state of a call** (`TP`): `W ≥ 0`, `32‖W‖₁ < H`, `1 + ‖W‖₁ ≤ K`, `|p_j| ≤ K²`, `0 < h(W) ≤ K`. -/
theorem CtxK.tp (hc : CtxK c K) {W₀ W : Vec n} {A : Finset (Fin n)} (hP : TP c W₀ A W) :
    (∀ l, 0 ≤ W l) ∧ 32 * nrm W < c.H ∧ 1 + nrm W ≤ K ∧ (∀ j, |c.p W j| ≤ K ^ 2) ∧ 0 < c.ht W ∧
      c.ht W ≤ K := by
  have h1 := hP.nrm_lt hc.ok
  have hH : c.H ≤ K := hc.h c.y
  have hHp := hc.ok.Hpos
  have hn1 : 1 + nrm W ≤ K := by omega
  refine ⟨hP.W0, h1, hn1, fun j => ?_, ?_, le_trans (Phase.ht_le hc.ok hP.W0) hH⟩
  · calc |c.p W j| ≤ K * (1 + nrm W) := hc.p_le W j
      _ ≤ K * K := mul_le_mul_of_nonneg_left hn1 (by linarith [hc.two])
      _ = K ^ 2 := by ring
  · have := hP.big; omega

/-- **A firing from a state of a call** (also a final failing one): amount `≤ K²`, `1 + ‖W'‖₁ ≤ K³`, new
pairings and the tested signed height `≤ K⁴`. -/
theorem CtxK.fire_tp (hc : CtxK c K) {W₀ W : Vec n} {A : Finset (Fin n)} (hP : TP c W₀ A W) (i : Fin n) :
    |c.p W i| ≤ K ^ 2 ∧ 1 + nrm (c.fire W i) ≤ K ^ 3 ∧ (∀ j, |c.p (c.fire W i) j| ≤ K ^ 4) ∧
      |c.ht (c.fire W i)| ≤ K ^ 4 := by
  obtain ⟨-, -, hn1, hp, -, -⟩ := hc.tp hP
  have hK := hc.two
  have hf := nrm_fire c W i
  have hpi := hp i
  have hn3 : 1 + nrm (c.fire W i) ≤ K ^ 3 := by nlinarith
  have hK0 : 0 ≤ K := by linarith
  refine ⟨hpi, hn3, fun j => ?_, ?_⟩
  · calc |c.p (c.fire W i) j| ≤ K * (1 + nrm (c.fire W i)) := hc.p_le _ j
      _ ≤ K * K ^ 3 := mul_le_mul_of_nonneg_left hn3 hK0
      _ = K ^ 4 := by ring
  · calc |c.ht (c.fire W i)| ≤ K * (1 + nrm (c.fire W i)) := hc.ht_le _
      _ ≤ K * K ^ 3 := mul_le_mul_of_nonneg_left hn3 hK0
      _ = K ^ 4 := by ring

/-! ### Growth vectors -/

/-- Entries in `[0, 6]`. -/
def Range6 (b : Vec n) : Prop := ∀ m, 0 ≤ b m ∧ b m ≤ 6

lemma GI.range {A : Finset (Fin n)} {b : Vec n} (hgi : GI c A b) : Range6 b := fun m => by
  refine ⟨?_, hgi.ok.le6 m⟩
  by_cases hm : m ∈ A
  · have := hgi.ok.pos m hm; omega
  · rw [hgi.ok.zero m hm]

/-- An increment of the growth loop (only at an entry `≠ 6`) keeps the range. -/
lemma grow_step_range {b : Vec n} (hb : Range6 b) {l : Fin n} (hl : b l ≠ 6) : Range6 (b + ev l) := fun m => by
  have := hb m
  by_cases hm : m = l
  · subst hm; have := hb m; simp [ev]; omega
  · simp [ev, hm]; omega

/-- An insertion (`b_j ← 1`) keeps the range. -/
lemma update_range {b : Vec n} (hb : Range6 b) (j : Fin n) : Range6 (Function.update b j 1) := fun m => by
  by_cases hm : m = j
  · subst hm; simp
  · rw [Function.update_of_ne hm]; exact hb m

lemma marks_range {b : Vec n} (hb : Range6 b) (C : Finset (Fin n)) : Range6 (Ctx.marks C b) := fun m => by
  unfold Ctx.marks; split_ifs
  · exact hb m
  · simp

/-- The tested values of the growth loop: `|(G b)_l| ≤ 6nK`. -/
lemma CtxK.gb_le (hc : CtxK c K) {b : Vec n} (hb : Range6 b) (l : Fin n) : |gb c.G b l| ≤ 6 * n * K := by
  unfold gb
  have := abs_sum_le_card (J := univ) (f := fun m => c.G l m * b m) (X := 6 * K) (by linarith [hc.two])
    (fun m _ => by
      rw [abs_mul, abs_of_nonneg (hb m).1]
      have := hc.G l m
      have := (hb m).1; have := (hb m).2
      nlinarith [abs_nonneg (c.G l m)])
  linarith

/-! ### The affine fallback -/

/-- **The fallback** `β = e_i + k d`, `k = ⌊(h(Y) − 2h_i)/(2g)⌋`, `a = (Y, β)` from a state of a call, with marks
`0 ≤ d ≤ 6`: all intermediate values and the tested values are bounded. -/
theorem CtxK.fallback (hc : CtxK c K) {W₀ W : Vec n} {A : Finset (Fin n)} (hP : TP c W₀ A W)
    {J : Finset (Fin n)} {d : Vec n} (hd : Range6 d) (i : Fin n) {g k a : ℤ} {β : Vec n}
    (hg : g = ∑ l ∈ J, d l * c.h l) (hk : k = (c.ht W - 2 * c.h i) / (2 * g)) (hβ : β = ev i + k • d)
    (ha : a = ∑ l, β l * c.p W l) :
    |g| ≤ 6 * n * K ∧ |c.ht W - 2 * c.h i| ≤ 3 * K ∧ |k| ≤ 3 * K ∧ nrm β ≤ 19 * n * K ∧
      |a| ≤ 19 * n * K ^ 3 ∧ 1 + nrm (W + a • β) ≤ 362 * n ^ 2 * K ^ 4 ∧
      (∀ j, |c.p (W + a • β) j| ≤ 362 * n ^ 2 * K ^ 5) ∧ |c.ht (W + a • β)| ≤ 362 * n ^ 2 * K ^ 5 := by
  obtain ⟨-, -, hn1, hp, hht0, hhtK⟩ := hc.tp hP
  have hK := hc.two
  have hK0 : 0 ≤ K := by linarith
  have hn : (1 : ℤ) ≤ n := by exact_mod_cast hc.n_pos
  have hgb : |g| ≤ 6 * n * K := by
    rw [hg]
    have := abs_sum_le_card (J := J) (f := fun l => d l * c.h l) (X := 6 * K) (by linarith) fun l _ => by
      rw [abs_mul, abs_of_nonneg (hd l).1]
      have := hc.abs_h l; have := (hd l).1; have := (hd l).2
      nlinarith [abs_nonneg (c.h l)]
    linarith
  have hx : |c.ht W - 2 * c.h i| ≤ 3 * K := by
    obtain ⟨h1, h2⟩ := abs_le.1 (hc.abs_h i)
    rw [abs_le]; constructor <;> linarith
  have hkb : |k| ≤ 3 * K := by rw [hk]; exact le_trans (Int.abs_ediv_le_abs _ _) hx
  have hnd : nrm d ≤ 6 * n := by
    unfold nrm
    have := abs_sum_le_card (J := univ) (f := fun m => |d m|) (X := 6) (by norm_num)
      (fun m _ => by rw [abs_abs, abs_of_nonneg (hd m).1]; exact (hd m).2)
    rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)] at this
    linarith
  have hβn : nrm β ≤ 19 * n * K := by
    rw [hβ]
    calc nrm (ev i + k • d) ≤ nrm (ev i) + nrm (k • d) := nrm_add_le _ _
      _ = 1 + |k| * nrm d := by rw [nrm_ev, nrm_smul]
      _ ≤ 1 + (3 * K) * (6 * n) := by
          have := nrm_nonneg d
          nlinarith [abs_nonneg k]
      _ ≤ 19 * n * K := by nlinarith
  have hab : |a| ≤ 19 * n * K ^ 3 := by
    rw [ha]
    calc |∑ l, β l * c.p W l| ≤ ∑ l, |β l| * K ^ 2 := le_trans (abs_sum_le_sum_abs _ _)
          (sum_le_sum fun l _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hp l) (abs_nonneg _))
      _ = nrm β * K ^ 2 := by rw [nrm, sum_mul]
      _ ≤ 19 * n * K * K ^ 2 := mul_le_mul_of_nonneg_right hβn (by positivity)
      _ = 19 * n * K ^ 3 := by ring
  have hnew : 1 + nrm (W + a • β) ≤ 362 * n ^ 2 * K ^ 4 := by
    have h1 : nrm (W + a • β) ≤ nrm W + |a| * nrm β := by
      rw [← nrm_smul]; exact nrm_add_le _ _
    have h2 : |a| * nrm β ≤ 19 * n * K ^ 3 * (19 * n * K) :=
      mul_le_mul hab hβn (nrm_nonneg _) (by positivity)
    have h3 : K ≤ n ^ 2 * K ^ 4 := by
      have : (1 : ℤ) ≤ n ^ 2 := by nlinarith
      have : K ≤ K ^ 4 := by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℤ) ≤ K) (by norm_num : 1 ≤ 4)]
      nlinarith [pow_nonneg hK0 4]
    nlinarith
  refine ⟨hgb, hx, hkb, hβn, hab, hnew, fun j => ?_, ?_⟩
  · calc |c.p (W + a • β) j| ≤ K * (1 + nrm (W + a • β)) := hc.p_le _ j
      _ ≤ K * (362 * n ^ 2 * K ^ 4) := mul_le_mul_of_nonneg_left hnew hK0
      _ = 362 * n ^ 2 * K ^ 5 := by ring
  · calc |c.ht (W + a • β)| ≤ K * (1 + nrm (W + a • β)) := hc.ht_le _
      _ ≤ K * (362 * n ^ 2 * K ^ 4) := mul_le_mul_of_nonneg_left hnew hK0
      _ = 362 * n ^ 2 * K ^ 5 := by ring

/-! ### Reachable call contexts -/

section Reach

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n}
include hU

/-- **The size parameter of a reachable call context**: `K = 2^(Z+1)·s·4^((Z+1)(22n(n+1)Z + n))`. -/
theorem ReachPh.ctxK {F : Fuel} {Z : ℕ} (hF : PhaseFuelOK F n Z) (hZ : ∀ j, |h₀ j| < 2 ^ Z) {s : ℤ}
    (hs : ∀ i j, |U i j| ≤ s) {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachPh F U h₀ τ E h) {x y : Fin n}
    (hc : choosePair E h = some (x, y)) :
    CtxK ⟨E, h, y⟩ (2 ^ (Z + 1) * s * 4 ^ ((Z + 1) * (22 * n * (n + 1) * Z + n))) := by
  obtain ⟨⟨Mt, hFi⟩, hh, -, -⟩ := hR.bounds hU hF hZ hs
  have hE := hR.E_le hU hF hZ hs
  have hs1 : 1 ≤ s := by have := hs y y; rw [hU y] at this; simpa using this
  set P : ℤ := 4 ^ ((Z + 1) * (22 * n * (n + 1) * Z + n)) with hPdef
  have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hZ1 : (1 : ℤ) ≤ 2 ^ Z := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℤ) ^ (Z + 1) = 2 * 2 ^ Z := by rw [pow_succ]; ring
  have hsP : 1 ≤ s * P := by nlinarith
  refine ⟨ctxOK_of_frame hU (c := ⟨E, h, y⟩) hFi hc, ?_, fun a b => ?_, fun j => ?_⟩
  · rw [h2]; nlinarith
  · show |symA E a b| ≤ _
    simp only [symA, Matrix.add_apply, transpose_apply]
    have h1 := hE a b; have h3 := hE b a
    calc |E a b + E b a| ≤ |E a b| + |E b a| := abs_add_le _ _
      _ ≤ 2 * (s * P) := by linarith
      _ ≤ 2 ^ (Z + 1) * s * P := by rw [h2]; nlinarith
  · show h j ≤ _
    have := (hh j).2
    rw [h2]; nlinarith

end Reach

end QuiverMutation.SimpleDesc.Phase
