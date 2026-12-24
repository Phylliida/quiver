import QuiverMutation.SimpleDesc.EvictIncQuad
import QuiverMutation.LinN.RootCount

/-!
# LEVICT §7: large sorts (Lemma 7.2) and the box bound of Lemma 7.6(c), model-free

`A` a symmetric GCM with affine data `AffData A δ`, `o` a node with `δ_o = 1`, `F = ι ∖ {o}`. For a functional `p`
let `y` be its coordinates: `y_o = 0`, `(Ay)_j = p_j` on `F`; then `qf A y = p_Fᵀ A_FF⁻¹ p_F` (`= ‖λ‖₂²` in the
standard models of `LEVICT-PROOF.md` §6 with affine node `o`).

* `playG_eq`, `Q_regG`: a word fires the total `R = regG` and ends at `p − AR`; norm identity `RᵀAR = 2pᵀR`;
* `large_tot` (**Lemma 7.2**): if `t ≥ 0`, `q = p − At ≤ 0`, `tᵀAt = 2pᵀt`, the level `L = −δᵀp > 0` and
  `yᵀAy > 256 m L²` (`m = |ι|`), then `t_i > 64 m L` for every `i`;
* `BoxLe A δ p M`: `pᵀv ≤ M` for every `v` in the box `{v ≥ 0, v ≤ δ, vᵀAv = 2}`; `boxLe_fire` (a positive firing at
  any node keeps the bound when the level is `≥ 0`), `boxLe_add` (adding `e ≥ 0` raises it by `δᵀe`),
  `boxLe_nonpos`;
* `box_norm` (**the bound of Lemma 7.6(c)**): `BoxLe A δ p M`, `M ≥ 0`, `δᵀp ≤ 0` ⇒ `yᵀAy ≤ (m − 1)(M − δᵀp)²`
  (sort `p` on the positive definite block `F`, which keeps the box bound and `yᵀAy`, then `core_bound`).
-/

namespace QuiverMutation.SimpleDesc.EvictInc

open Finset UGFinite Affine

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {δ : ι → ℤ}

/-! ### Words: final functional and norm identity -/

lemma playG_eq (hA : GCM A) : ∀ (w : List ι) (p : ι → ℤ),
    playG A p w = fun j => p j - ∑ i, A j i * regG A p w i
  | [], p => by funext j; simp [regG]
  | i :: w, p => by
    funext j
    rw [playG_cons, playG_eq hA w, regG]
    simp only [fireG, smul_eq_mul, Pi.add_apply, mul_add, sum_add_distrib, Pi.single_apply, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, if_true]
    ring

/-- **Norm identity** (Lemma 6.4): `RᵀAR = 2 pᵀR` for the total of any word. -/
lemma Q_regG (hA : GCM A) : ∀ (w : List ι) (p : ι → ℤ),
    Q A (regG A p w) (regG A p w) = 2 * ∑ i, p i * regG A p w i
  | [], p => by simp [regG, Q]
  | i :: w, p => by
    have ih := Q_regG hA w (fireG A p i)
    set R' := regG A (fireG A p i) w
    rw [regG]
    have hs : Pi.single i (p i) = p i • e i := by funext k; simp [e, Pi.single_apply]
    rw [hs, Q_add_self hA]
    simp only [Q_smul_left, Q_smul_right]
    rw [Q_e_e hA, Q_e_left, ih]
    simp only [fireG, smul_eq_mul, Pi.add_apply, Pi.smul_apply, e, Pi.single_apply, mul_add, sum_add_distrib,
      mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, sub_mul, sum_sub_distrib]
    have : ∑ x, A x i * p i * R' x = p i * ∑ k, A i k * R' k := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [hA.symm k i]; ring
    rw [this]; ring

/-! ### Lemma 7.2 -/

lemma qf_cast (t : ι → ℤ) : qf A (fun i => (t i : ℝ)) = (Q A t t : ℝ) := by
  unfold qf Q; push_cast
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- **Lemma 7.2 (large sorts subtract a lot everywhere).** -/
theorem large_tot (hA : AffData A δ) {o : ι} (hδo : δ o = 1) {p t : ι → ℤ} (ht0 : ∀ i, 0 ≤ t i)
    (hq : ∀ i, p i - ∑ j, A i j * t j ≤ 0) (hnorm : Q A t t = 2 * ∑ i, p i * t i)
    (hL : 0 < -∑ i, δ i * p i) {y : ι → ℝ} (hyo : y o = 0) (hy : ∀ j, j ≠ o → ax A y j = p j)
    (hlarge : 256 * (Fintype.card ι : ℝ) * ((-∑ i, δ i * p i : ℤ) : ℝ) ^ 2 < qf A y) :
    ∀ i, 64 * (Fintype.card ι : ℝ) * ((-∑ i, δ i * p i : ℤ) : ℝ) < t i := by
  set L : ℝ := ((-∑ i, δ i * p i : ℤ) : ℝ) with hLdef
  have hL0 : 0 < L := Int.cast_pos.2 hL
  set m : ℝ := (Fintype.card ι : ℝ)
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨o⟩)
  set tR : ι → ℝ := fun i => (t i : ℝ)
  set dR : ι → ℝ := fun i => (δ i : ℝ)
  set q : ι → ℝ := fun i => (p i : ℝ) - ax A tR i
  have hqR : ∀ i, q i = ((p i - ∑ j, A i j * t j : ℤ) : ℝ) := fun i => by
    simp only [q, ax, tR]; push_cast; ring
  have hq0 : ∀ i, q i ≤ 0 := fun i => by rw [hqR]; exact_mod_cast hq i
  -- the level of `q`
  have hlevq : ∑ i, dR i * q i = -L := by
    have h1 : ∑ i, dR i * ax A tR i = 0 := by
      rw [← bf_eq_sum_ax, bf_symm hA.gcm, bf_delta_right hA]
    simp only [q, mul_sub, sum_sub_distrib, h1, sub_zero, hLdef]; push_cast; ring
  -- coordinates of `q`
  set y' : ι → ℝ := y - tR + (t o : ℝ) • dR
  have hy'o : y' o = 0 := by simp [y', hyo, dR, tR, hδo]
  have hax' : ∀ j, j ≠ o → ax A y' j = q j := by
    intro j hj
    have hlin : ax A y' j = ax A y j - ax A tR j + (t o : ℝ) * ax A dR j := by
      simp only [ax, y', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_sub,
        sum_add_distrib, sum_sub_distrib, mul_sum]
      congr 1; exact sum_congr rfl fun k _ => by ring
    rw [hlin, hy j hj, ax_delta hA j]; simp [q]
  have hcore : qf A y' ≤ (m - 1) * L ^ 2 := by
    refine core_bound hA hδo hy'o (fun j hj => by rw [hax' j hj]; exact hq0 j) ?_
    rw [sum_congr rfl fun j hj => by rw [hax' j (ne_of_mem_erase hj)]]
    have h1 := add_sum_erase univ (fun i => dR i * q i) (mem_univ o)
    rw [hlevq] at h1
    have : dR o * q o ≤ 0 := by simp only [dR, hδo]; push_cast; linarith [hq0 o]
    have : ∑ j ∈ univ.erase o, (δ j : ℝ) * -q j = -∑ j ∈ univ.erase o, dR j * q j := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => by simp [dR]
    linarith
  -- `qf t = qf (y − y')`
  have hqt : qf A tR = qf A (y - y') := by
    have : y - y' = tR + (-(t o : ℝ)) • dR := by
      funext i; simp [y']; ring
    rw [this, qf_add_delta hA]
  have hmink := qf_sub_ge hA y y'
  rw [← hqt] at hmink
  -- numbers
  set K := qf A tR
  have hK0 : 0 ≤ K := qf_nonneg hA tR
  set r := Real.sqrt m * L
  have hsm : Real.sqrt m ^ 2 = m := Real.sq_sqrt (by linarith)
  have hsm1 : 1 ≤ Real.sqrt m := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hm1
  have hr0 : 0 < r := mul_pos (by linarith) hL0
  have hrsq : r ^ 2 = m * L ^ 2 := by simp only [r]; rw [mul_pow, hsm]
  have hsy : 16 * r < Real.sqrt (qf A y) := by
    rw [show 16 * r = Real.sqrt ((16 * r) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by rw [mul_pow, hrsq]; linarith)
  have hsy' : Real.sqrt (qf A y') ≤ r := by
    rw [show r = Real.sqrt (r ^ 2) by rw [Real.sqrt_sq hr0.le]]
    exact Real.sqrt_le_sqrt (by rw [hrsq]; nlinarith)
  set s := Real.sqrt K
  have hs2 : s ^ 2 = K := Real.sq_sqrt hK0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsK : 15 * r < s := by
    have h1 : (15 * r) ^ 2 < K := by nlinarith [Real.sqrt_nonneg (qf A y')]
    nlinarith
  -- the norm identity: `Σ (−q_i) t_i = K/2`
  have hKt : ∑ i, (-q i) * tR i = K / 2 := by
    have h1 : K = 2 * ∑ i, (p i : ℝ) * tR i := by
      simp only [K, tR]; rw [qf_cast, hnorm]; push_cast; ring
    have h2 : ∑ i, q i * tR i = ∑ i, (p i : ℝ) * tR i - K := by
      simp only [q, sub_mul, sum_sub_distrib]
      congr 1
      rw [show K = bf A tR tR from rfl, bf_eq_sum_ax]
      exact sum_congr rfl fun i _ => by ring
    rw [show ∑ i, (-q i) * tR i = -∑ i, q i * tR i by rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring,
      h2, h1]; ring
  -- a node with `t_a/δ_a ≥ K/(2L)`
  haveI : Nonempty ι := ⟨o⟩
  obtain ⟨a, -, ha⟩ := exists_max_image univ (fun i => tR i / dR i) univ_nonempty
  have hdpos : ∀ i, 0 < dR i := fun i => delta_pos hA i
  have hKa : K / 2 ≤ L * (tR a / dR a) := by
    rw [← hKt]
    have : ∑ i, (-q i) * tR i ≤ ∑ i, (-q i) * dR i * (tR a / dR a) := by
      refine sum_le_sum fun i _ => ?_
      have h1 := ha i (mem_univ i)
      have h2 : tR i ≤ dR i * (tR a / dR a) := by
        rw [div_le_iff₀ (hdpos i)] at h1; linarith
      nlinarith [hq0 i]
    rw [← sum_mul] at this
    have h3 : ∑ i, (-q i) * dR i = L := by
      rw [show ∑ i, (-q i) * dR i = -∑ i, dR i * q i by rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring,
        hlevq]; ring
    rwa [h3] at this
  intro i
  -- path bound from `a`
  have hp := path_bound hA tR a i
  have hpb : (tR a / dR a - tR i / dR i) ^ 2 ≤ m * K := by
    have : (Fintype.card ι - 1 : ℝ) * K ≤ m * K := by nlinarith
    linarith
  have hdiff : tR a / dR a - tR i / dR i ≤ Real.sqrt m * s := by
    rw [show Real.sqrt m * s = Real.sqrt (m * K) by rw [Real.sqrt_mul (by linarith)]]
    calc tR a / dR a - tR i / dR i ≤ |tR a / dR a - tR i / dR i| := le_abs_self _
      _ = Real.sqrt ((tR a / dR a - tR i / dR i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (m * K) := Real.sqrt_le_sqrt hpb
  -- `t_i/δ_i ≥ K/(2L) − √m s > 64 m L`
  have hti : 64 * m * L < tR i / dR i := by
    have h1 : K / (2 * L) ≤ tR a / dR a := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : 64 * m * L < K / (2 * L) - Real.sqrt m * s := by
      rw [lt_sub_iff_add_lt, lt_div_iff₀ (by linarith)]
      have : (64 * m * L + Real.sqrt m * s) * (2 * L) = 128 * r ^ 2 + 2 * r * s := by
        rw [hrsq]; simp only [r]; ring
      rw [this, ← hs2]
      nlinarith [mul_pos (sub_pos.2 hsK) (by linarith : 0 < s + 13 * r)]
    linarith
  have hti' : tR i / dR i ≤ tR i := by
    have h1 : (1 : ℝ) ≤ dR i := by simp only [dR]; exact_mod_cast hA.pos i
    have h0 : (0 : ℝ) ≤ tR i := by simp only [tR]; exact_mod_cast ht0 i
    rw [div_le_iff₀ (hdpos i)]; exact le_mul_of_one_le_right h0 h1
  exact lt_of_lt_of_le hti hti'

/-! ### The box `𝓑 = {0 ≤ v ≤ δ, vᵀAv = 2}` -/

/-- Membership in the box. -/
def InBox (A : Matrix ι ι ℤ) (δ : ι → ℤ) (v : ι → ℤ) : Prop := v ∈ S A ∧ ∀ i, v i ≤ δ i

/-- `pᵀv ≤ M` on the box. -/
def BoxLe (A : Matrix ι ι ℤ) (δ : ι → ℤ) (p : ι → ℤ) (M : ℤ) : Prop :=
  ∀ v, InBox A δ v → evG p v ≤ M

lemma e_inBox (hA : AffData A δ) (k : ι) : InBox A δ (e k) := by
  refine ⟨⟨fun i => ?_, Q_e_e hA.gcm k⟩, fun i => ?_⟩
  · simp only [e, Pi.single_apply]; split_ifs <;> omega
  · have := hA.pos i; simp only [e, Pi.single_apply]; split_ifs <;> omega

lemma refl_delta_sub (hA : AffData A δ) (k : ι) (v : ι → ℤ) :
    UGFinite.refl A k (δ - v) = δ - UGFinite.refl A k v := by
  unfold UGFinite.refl
  rw [sub_eq_add_neg δ v, Q_add_right, Q_neg_right, Q_delta_right hA]
  funext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma evG_sub_e (p : ι → ℤ) (v : ι → ℤ) (k : ι) : evG p (v - e k) = evG p v - p k := by
  rw [evG_sub, evG_e]

/-- A positive firing at any node keeps the box bound (level `≥ 0`). -/
theorem boxLe_fire (hA : AffData A δ) {p : ι → ℤ} {M : ℤ} {k : ι} (hk : 0 < p k) (hlev : evG p δ ≤ 0)
    (hb : BoxLe A δ p M) : BoxLe A δ (fireG A p k) M := by
  have hG := hA.gcm
  have hek : evG p (e k) ≤ M := hb _ (e_inBox hA k)
  rw [evG_e] at hek
  intro v hv
  by_cases h1 : v = e k
  · subst h1; rw [evG_e, fireG_apply_self hG]; linarith
  by_cases h2 : v = δ - e k
  · subst h2
    rw [evG_sub_e, evG_fire_delta hA, fireG_apply_self hG]; linarith
  rw [evG_fire hG]
  apply hb
  obtain ⟨hS, hne⟩ := refl_mem_aff hA hv.1 h1
  refine ⟨hS, fun i => ?_⟩
  have hdv : δ - v ∈ S A := by
    refine ⟨fun j => by have := hv.2 j; simp only [Pi.sub_apply]; omega, ?_⟩
    rw [Q_sub_self hG, Q_delta_left hA, Q_delta_left hA, hv.1.2]; norm_num
  have hdv' : δ - v ≠ e k := fun h => h2 (by rw [← h]; abel)
  have := (refl_mem_aff hA hdv hdv').1.1 i
  rw [refl_delta_sub hA] at this
  simp only [Pi.sub_apply] at this; omega

/-- Adding a nonnegative vector raises the box bound by its level. -/
theorem boxLe_add {p e' : ι → ℤ} {M : ℤ} (he : ∀ i, 0 ≤ e' i) (hb : BoxLe A δ p M) :
    BoxLe A δ (p + e') (M + evG e' δ) := by
  intro v hv
  rw [show evG (p + e') v = evG p v + evG e' v by
    simp only [evG, smul_eq_mul, Pi.add_apply, mul_add, sum_add_distrib]]
  have h1 := hb v hv
  have h2 : evG e' v ≤ evG e' δ := by
    unfold evG; refine sum_le_sum fun i _ => ?_
    simp only [smul_eq_mul]; exact mul_le_mul_of_nonneg_right (hv.2 i) (he i)
  linarith

/-- A nonpositive functional is bounded by `0` on the box. -/
theorem boxLe_nonpos {p : ι → ℤ} (hp : ∀ i, p i ≤ 0) : BoxLe A δ p 0 :=
  fun v hv => evG_nonpos hp hv.1.1

/-! ### Sorting on the positive definite block `F = ι ∖ {o}` -/

/-- The block `F = ι ∖ {o}` is positive definite. -/
lemma posDef_F (hA : AffData A δ) (o : ι) :
    PosDefZ (fun a b : {i : ι // i ≠ o} => A a b) := by
  classical
  intro x hx
  set x' : ι → ℤ := fun i => if h : i = o then 0 else x ⟨i, h⟩
  have hx' : x' ≠ 0 := fun h => hx (funext fun a => by
    have := congr_fun h a; simp only [x', dif_neg a.2, Pi.zero_apply] at this; exact this)
  have hQ : Q A x' x' = Q (fun a b : {i : ι // i ≠ o} => A a b) x x := by
    unfold Q
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ≠ o)]
    have hz : ∑ i : {i : ι // ¬ i ≠ o}, ∑ j, x' i * A i j * x' j = 0 :=
      sum_eq_zero fun i _ => by simp [x', show (i : ι) = o from not_not.1 i.2]
    rw [hz, add_zero]
    refine sum_congr rfl fun a _ => ?_
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ≠ o)]
    have hz' : ∑ j : {i : ι // ¬ i ≠ o}, x' a * A a j * x' j = 0 :=
      sum_eq_zero fun j _ => by simp [x', show (j : ι) = o from not_not.1 j.2]
    rw [hz', add_zero]
    refine sum_congr rfl fun b _ => ?_
    simp [x', dif_neg a.2, dif_neg b.2]
  rw [← hQ]; exact hA.proper x' hx' ⟨o, by simp [x']⟩

/-- Every positive play avoiding `o` has at most `4|ι|²` letters (the root count of `F`, `UGFinite.N_fire`). -/
lemma posPlay_F_le (hA : AffData A δ) (o : ι) (w : List ι) (p : ι → ℤ) (hw : ∀ k ∈ w, k ≠ o)
    (hpp : PosPlay A p w) : w.length ≤ 4 * Fintype.card ι ^ 2 := by
  classical
  set AF : Matrix {i : ι // i ≠ o} {i : ι // i ≠ o} ℤ := fun a b => A a b
  have hGF : GCM AF := ⟨fun a => hA.gcm.diag a, fun a b h => hA.gcm.off a b (fun e => h (Subtype.ext e)),
    fun a b => hA.gcm.symm a b⟩
  have hpd : PosDefZ AF := posDef_F hA o
  have key : ∀ (w : List ι) (p : ι → ℤ), (∀ k ∈ w, k ≠ o) → PosPlay A p w →
      w.length ≤ N hGF hpd (fun a => p a) := by
    intro w
    induction w with
    | nil => intro _ _ _; simp
    | cons k w ih =>
      intro p hw hpp
      have hko : k ≠ o := hw k (List.mem_cons_self ..)
      have h1 := ih (fireG A p k) (fun k' hk' => hw k' (List.mem_cons_of_mem _ hk')) hpp.2
      have h2 := N_fire hGF hpd (fun a => p a) (i := ⟨k, hko⟩) hpp.1
      have h3 : (fun a : {i : ι // i ≠ o} => fireG A p k a) = UGCharge.fire AF (fun a => p a) ⟨k, hko⟩ := by
        funext a; simp [fireG, UGCharge.fire, AF]
      rw [h3] at h1
      simp only [List.length_cons]; omega
  have h1 := key w p hw hpp
  have h2 := LinN.N_le_sq hGF hpd (fun a => p a)
  have h3 : Fintype.card {i : ι // i ≠ o} ≤ Fintype.card ι := Fintype.card_subtype_le _
  have h4 : Fintype.card {i : ι // i ≠ o} ^ 2 ≤ Fintype.card ι ^ 2 := Nat.pow_le_pow_left h3 2
  omega

/-- **A sort on `F`** exists. -/
theorem exists_F_sort (hA : AffData A δ) (o : ι) (p : ι → ℤ) :
    ∃ w : List ι, (∀ k ∈ w, k ≠ o) ∧ PosPlay A p w ∧ ∀ j, j ≠ o → playG A p w j ≤ 0 := by
  classical
  suffices h : ∀ (B : ℕ) (p : ι → ℤ), (∀ w : List ι, (∀ k ∈ w, k ≠ o) → PosPlay A p w → w.length ≤ B) →
      ∃ w : List ι, (∀ k ∈ w, k ≠ o) ∧ PosPlay A p w ∧ ∀ j, j ≠ o → playG A p w j ≤ 0 from
    h _ p fun w hw hpp => posPlay_F_le hA o w p hw hpp
  intro B
  induction B with
  | zero =>
    intro p hB
    refine ⟨[], by simp, trivial, fun j hj => ?_⟩
    by_contra hc; push Not at hc
    have := hB [j] (by simpa using hj) ⟨hc, trivial⟩
    simp at this
  | succ B ih =>
    intro p hB
    by_cases hall : ∀ j, j ≠ o → p j ≤ 0
    · exact ⟨[], by simp, trivial, hall⟩
    push Not at hall
    obtain ⟨k, hko, hk⟩ := hall
    obtain ⟨w, hw1, hw2, hw3⟩ := ih (fireG A p k) fun w hw hpp => by
      have := hB (k :: w) (by simpa [hko] using hw) ⟨hk, hpp⟩
      simp only [List.length_cons] at this; omega
    exact ⟨k :: w, by simpa [hko] using hw1, ⟨hk, hw2⟩, hw3⟩

lemma qf_sub_single (hA : GCM A) (y : ι → ℝ) (a : ℝ) (k : ι) :
    qf A (y - a • (Pi.single k (1 : ℝ) : ι → ℝ)) = qf A y - 2 * a * ax A y k + a ^ 2 * 2 := by
  rw [qf_sub hA]
  have h1 : bf A y (a • (Pi.single k (1 : ℝ) : ι → ℝ)) = a * ax A y k := by
    rw [bf_smul_right hA, bf_symm hA, bf_eq_sum_ax]
    simp [Pi.single_apply]
  have h2 : qf A (a • (Pi.single k (1 : ℝ) : ι → ℝ)) = a ^ 2 * 2 := by
    rw [qf_eq_bf, bf_smul_left, bf_smul_right hA, bf_eq_sum_ax]
    simp [Pi.single_apply, ax, hA.diag]; ring
  rw [h1, h2]; ring

/-- Along a positive play avoiding `o`: coordinates, `yᵀAy`, the box bound and the level are carried along. -/
lemma play_carry (hA : AffData A δ) {o : ι} {M : ℤ} : ∀ (w : List ι) (p : ι → ℤ) (y : ι → ℝ),
    (∀ k ∈ w, k ≠ o) → PosPlay A p w → BoxLe A δ p M → evG p δ ≤ 0 → y o = 0 →
    (∀ j, j ≠ o → ax A y j = p j) →
    ∃ y' : ι → ℝ, y' o = 0 ∧ (∀ j, j ≠ o → ax A y' j = playG A p w j) ∧ qf A y' = qf A y ∧
      BoxLe A δ (playG A p w) M ∧ evG (playG A p w) δ = evG p δ
  | [], p, y, _, _, hb, _, hyo, hy => ⟨y, hyo, hy, rfl, hb, rfl⟩
  | k :: w, p, y, hw, hpp, hb, hlev, hyo, hy => by
    have hko : k ≠ o := hw k (List.mem_cons_self ..)
    set y1 : ι → ℝ := y - (p k : ℝ) • (Pi.single k (1 : ℝ) : ι → ℝ)
    have hy1o : y1 o = 0 := by simp [y1, hyo, Pi.single_apply, Ne.symm hko]
    have hy1 : ∀ j, j ≠ o → ax A y1 j = fireG A p k j := by
      intro j hj
      simp only [ax, y1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib, Pi.single_apply,
        mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
      have := hy j hj; unfold ax at this; rw [this]
      simp [fireG]
    have hq1 : qf A y1 = qf A y := by
      rw [qf_sub_single hA.gcm, hy k hko]; ring
    obtain ⟨y', h1, h2, h3, h4, h5⟩ := play_carry hA w (fireG A p k) y1
      (fun k' hk' => hw k' (List.mem_cons_of_mem _ hk')) hpp.2 (boxLe_fire hA hpp.1 hlev hb)
      (by rw [evG_fire_delta hA]; exact hlev) hy1o hy1
    exact ⟨y', h1, h2, h3.trans hq1, h4, h5.trans (evG_fire_delta hA p k)⟩

/-- **The bound of Lemma 7.6(c)**: a functional bounded by `M ≥ 0` on the box, at level `−δᵀp ≥ 0`, has
`yᵀAy ≤ (m − 1)(M − δᵀp)²`. -/
theorem box_norm (hA : AffData A δ) {o : ι} (hδo : δ o = 1) {p : ι → ℤ} {M : ℤ} (hM : 0 ≤ M)
    (hb : BoxLe A δ p M) (hlev : evG p δ ≤ 0) {y : ι → ℝ} (hyo : y o = 0)
    (hy : ∀ j, j ≠ o → ax A y j = p j) :
    qf A y ≤ (Fintype.card ι - 1 : ℝ) * ((M - evG p δ : ℤ) : ℝ) ^ 2 := by
  obtain ⟨w, hw, hpp, hsort⟩ := exists_F_sort hA o p
  obtain ⟨y', h1, h2, h3, h4, h5⟩ := play_carry hA w p y hw hpp hb hlev hyo hy
  rw [← h3]
  set p' := playG A p w
  refine core_bound hA hδo h1 (fun j hj => by rw [h2 j hj]; exact_mod_cast hsort j hj) ?_
  rw [sum_congr rfl fun j hj => by rw [h2 j (ne_of_mem_erase hj)]]
  have ho : p' o ≤ M := by have := h4 _ (e_inBox hA o); rwa [evG_e] at this
  have hsplit : δ o • p' o + ∑ j ∈ univ.erase o, δ j • p' j = ∑ j, δ j • p' j :=
    add_sum_erase univ (fun j => δ j • p' j) (mem_univ o)
  have hev : evG p' δ = ∑ j, δ j • p' j := rfl
  rw [hδo, one_smul, ← hev, h5] at hsplit
  have : ∑ j ∈ univ.erase o, (δ j : ℝ) * -(p' j : ℝ) = ((-∑ j ∈ univ.erase o, δ j • p' j : ℤ) : ℝ) := by
    push_cast; rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => by simp
  rw [this]
  have hle : -∑ j ∈ univ.erase o, δ j • p' j ≤ M - evG p δ := by linarith
  exact_mod_cast hle

end QuiverMutation.SimpleDesc.EvictInc
