import QuiverMutation.Affine.Sort
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# LEVICT §7: the quadratic form of an affine block (model-free tools for Lemmas 7.2, 7.6)

`A` a symmetric GCM on a finite index type with affine data `AffData A δ` (`Affine/Roots.lean`). Real vectors
`x : ι → ℝ`, `qf A x = xᵀAx`.

* `qf_sos` (LPB Lemma 2.1, sum of squares): `2 xᵀAx = Σ_{i,j} (−A_ij) δ_i δ_j (x_i/δ_i − x_j/δ_j)²`;
* `reach_aff`: an affine block is connected (a disconnected one has a nonzero null vector with a zero coordinate);
* `path_bound`: `(x_i/δ_i − x_j/δ_j)² ≤ (|ι| − 1)·xᵀAx` (a simple path has `≤ |ι| − 1` edges, each with
  `−A_ab δ_a δ_b ≥ 1`; Cauchy–Schwarz along it);
* `bf_le`, `qf_sub_ge` (Cauchy–Schwarz and Minkowski for the positive semidefinite form);
* `core_bound`: if `y_o = 0`, `(Ay)_j ≤ 0` for `j ≠ o` and `Σ_{j≠o} δ_j (−(Ay)_j) ≤ L`, then `yᵀAy ≤ (|ι| − 1)L²`.
-/

namespace QuiverMutation.SimpleDesc.EvictInc

open Finset UGFinite Affine

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {δ : ι → ℤ}

/-- The real quadratic form `xᵀAx`. -/
def qf (A : Matrix ι ι ℤ) (x : ι → ℝ) : ℝ := ∑ i, ∑ j, (A i j : ℝ) * x i * x j

/-- The real bilinear form `xᵀAy`. -/
def bf (A : Matrix ι ι ℤ) (x y : ι → ℝ) : ℝ := ∑ i, ∑ j, (A i j : ℝ) * x i * y j

/-- `(Ax)_i`. -/
def ax (A : Matrix ι ι ℤ) (x : ι → ℝ) (i : ι) : ℝ := ∑ j, (A i j : ℝ) * x j

/-- The edge term `(−A_ij) δ_i δ_j (x_i/δ_i − x_j/δ_j)²`. -/
noncomputable def eterm (A : Matrix ι ι ℤ) (δ : ι → ℤ) (x : ι → ℝ) (i j : ι) : ℝ :=
  -(A i j : ℝ) * δ i * δ j * (x i / δ i - x j / δ j) ^ 2

lemma qf_eq_bf (x : ι → ℝ) : qf A x = bf A x x := rfl

lemma bf_eq_sum_ax (x y : ι → ℝ) : bf A x y = ∑ i, x i * ax A y i := by
  unfold bf ax
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]; exact sum_congr rfl fun j _ => by ring

lemma bf_symm (hA : GCM A) (x y : ι → ℝ) : bf A x y = bf A y x := by
  unfold bf
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hA.symm j i]; ring

lemma bf_add_left (x x' y : ι → ℝ) : bf A (x + x') y = bf A x y + bf A x' y := by
  unfold bf; rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by simp; ring

lemma bf_smul_left (c : ℝ) (x y : ι → ℝ) : bf A (c • x) y = c * bf A x y := by
  unfold bf; rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by simp; ring

lemma bf_neg_left (x y : ι → ℝ) : bf A (-x) y = -bf A x y := by
  have := bf_smul_left (A := A) (-1) x y
  simpa using this

lemma bf_sub_left (x x' y : ι → ℝ) : bf A (x - x') y = bf A x y - bf A x' y := by
  rw [sub_eq_add_neg, bf_add_left, bf_neg_left]; ring

lemma bf_add_right (hA : GCM A) (x y y' : ι → ℝ) : bf A x (y + y') = bf A x y + bf A x y' := by
  rw [bf_symm hA, bf_add_left, bf_symm hA y, bf_symm hA y']

lemma bf_sub_right (hA : GCM A) (x y y' : ι → ℝ) : bf A x (y - y') = bf A x y - bf A x y' := by
  rw [bf_symm hA, bf_sub_left, bf_symm hA y, bf_symm hA y']

lemma bf_smul_right (hA : GCM A) (c : ℝ) (x y : ι → ℝ) : bf A x (c • y) = c * bf A x y := by
  rw [bf_symm hA, bf_smul_left, bf_symm hA]

lemma ax_delta (hA : AffData A δ) (i : ι) : ax A (fun j => (δ j : ℝ)) i = 0 := by
  show ∑ j, (A i j : ℝ) * (δ j : ℝ) = 0
  have := hA.null i
  exact_mod_cast this

lemma bf_delta_right (hA : AffData A δ) (x : ι → ℝ) : bf A x (fun j => (δ j : ℝ)) = 0 := by
  rw [bf_eq_sum_ax]; simp [ax_delta hA]

lemma delta_pos (hA : AffData A δ) (i : ι) : (0 : ℝ) < δ i := by exact_mod_cast hA.pos i

/-- Adding a multiple of `δ` does not change the form. -/
lemma qf_add_delta (hA : AffData A δ) (x : ι → ℝ) (c : ℝ) :
    qf A (x + c • fun j => (δ j : ℝ)) = qf A x := by
  rw [qf_eq_bf, qf_eq_bf, bf_add_right hA.gcm, bf_smul_right hA.gcm, bf_delta_right hA, bf_add_left,
    bf_smul_left, bf_symm hA.gcm (fun j => (δ j : ℝ)) x, bf_delta_right hA]
  ring

/-- **Sum of squares** (LPB Lemma 2.1). -/
theorem qf_sos (hA : AffData A δ) (x : ι → ℝ) : 2 * qf A x = ∑ i, ∑ j, eterm A δ x i j := by
  have hd := delta_pos hA
  have h1 : ∀ i j, eterm A δ x i j = -((A i j : ℝ) * δ j) * (x i ^ 2 / δ i) + 2 * ((A i j : ℝ) * x i * x j) -
      ((A i j : ℝ) * δ i) * (x j ^ 2 / δ j) := by
    intro i j; unfold eterm
    have := (hd i).ne'; have := (hd j).ne'
    field_simp; ring
  simp_rw [h1, sum_sub_distrib, sum_add_distrib]
  have h2 : ∑ i, ∑ j, -((A i j : ℝ) * δ j) * (x i ^ 2 / δ i) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [← sum_mul, sum_neg_distrib]
    have := ax_delta hA i; unfold ax at this; rw [this]; simp
  have h3 : ∑ i, ∑ j, ((A i j : ℝ) * δ i) * (x j ^ 2 / δ j) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_mul]
    have := ax_delta hA j; unfold ax at this
    rw [show ∑ i, (A i j : ℝ) * δ i = ∑ i, (A j i : ℝ) * δ i from
      sum_congr rfl fun i _ => by rw [hA.gcm.symm i j], this]; simp
  rw [h2, h3, zero_add, sub_zero]
  simp_rw [← mul_sum]
  rfl

lemma eterm_nonneg (hA : AffData A δ) (x : ι → ℝ) (i j : ι) : 0 ≤ eterm A δ x i j := by
  unfold eterm
  by_cases h : i = j
  · subst h; simp
  · have h1 : (A i j : ℝ) ≤ 0 := by exact_mod_cast hA.gcm.off i j h
    have hi := delta_pos hA i; have hj := delta_pos hA j
    have : 0 ≤ -(A i j : ℝ) * δ i * δ j :=
      mul_nonneg (mul_nonneg (by linarith) hi.le) hj.le
    exact mul_nonneg this (sq_nonneg _)

lemma eterm_symm (hA : AffData A δ) (x : ι → ℝ) (i j : ι) : eterm A δ x i j = eterm A δ x j i := by
  unfold eterm; rw [hA.gcm.symm i j]; ring

lemma qf_nonneg (hA : AffData A δ) (x : ι → ℝ) : 0 ≤ qf A x := by
  have := qf_sos hA x
  have : 0 ≤ ∑ i, ∑ j, eterm A δ x i j := sum_nonneg fun i _ => sum_nonneg fun j _ => eterm_nonneg hA x i j
  linarith

/-! ### Connectivity and paths -/

/-- The graph of `A` (edges = nonzero off-diagonal entries). -/
def adjG (A : Matrix ι ι ℤ) (hA : GCM A) : SimpleGraph ι where
  Adj a b := a ≠ b ∧ A a b ≠ 0
  symm := fun a b h => ⟨h.1.symm, by rw [hA.symm]; exact h.2⟩
  loopless := ⟨fun a h => h.1 rfl⟩

/-- **An affine block is connected.** -/
theorem reach_aff (hA : AffData A δ) (u v : ι) : (adjG A hA.gcm).Reachable u v := by
  classical
  by_contra hnr
  set R := univ.filter fun b => (adjG A hA.gcm).Reachable u b with hR
  set x : ι → ℤ := fun i => if i ∈ R then δ i else 0 with hx
  have huR : u ∈ R := by simp [hR]
  have hvR : v ∉ R := by simp [hR, hnr]
  have hcross : ∀ i ∈ R, ∀ j ∉ R, A i j = 0 := by
    intro i hi j hj
    by_contra h
    have hij : i ≠ j := fun e => hj (e ▸ hi)
    simp only [hR, mem_filter, mem_univ, true_and] at hi hj
    exact hj (hi.trans (SimpleGraph.Adj.reachable ⟨hij, h⟩))
  have hAx : ∀ i ∈ R, ∑ j, A i j * x j = 0 := by
    intro i hi
    rw [← hA.null i]
    refine sum_congr rfl fun j _ => ?_
    simp only [hx]
    split_ifs with hj
    · rfl
    · rw [hcross i hi j hj]; simp
  have hQ : Q A x x = 0 := by
    unfold Q
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ R
    · rw [show ∑ j, x i * A i j * x j = x i * ∑ j, A i j * x j by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring,
        hAx i hi, mul_zero]
    · simp [hx, hi]
  have hne : x ≠ 0 := fun h => by
    have := congr_fun h u
    simp only [hx, if_pos huR, Pi.zero_apply] at this
    exact (hA.pos u).ne' this
  have := hA.proper x hne ⟨v, by simp [hx, hvR]⟩
  omega

/-- Cauchy–Schwarz along a walk. -/
lemma walk_cs (z : ι → ℝ) {hG : GCM A} : ∀ {u v : ι} (w : (adjG A hG).Walk u v),
    (z u - z v) ^ 2 ≤ w.length * (w.darts.map fun d => (z d.fst - z d.snd) ^ 2).sum
  | _, _, .nil => by simp
  | u, v, .cons (v := u') h p => by
    have ih := walk_cs z p
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons,
      Nat.cast_add, Nat.cast_one]
    set S := (p.darts.map fun d => (z d.fst - z d.snd) ^ 2).sum
    have hS : 0 ≤ S := List.sum_nonneg fun a ha => by
      simp only [List.mem_map] at ha; obtain ⟨d, -, rfl⟩ := ha; exact sq_nonneg _
    set k : ℝ := (p.length : ℝ)
    have hk : 0 ≤ k := Nat.cast_nonneg _
    have e : z u - z v = (z u - z u') + (z u' - z v) := by ring
    rw [e]
    set a := z u - z u'
    set b := z u' - z v
    rcases eq_or_lt_of_le hk with h0 | hpos
    · rw [← h0] at ih ⊢
      have : b ^ 2 ≤ 0 := by simpa using ih
      have hb : b = 0 := by nlinarith [sq_nonneg b]
      rw [hb]; nlinarith
    · have key : k * ((k + 1) * (a ^ 2 + S) - (a + b) ^ 2) ≥ 0 := by
        nlinarith [sq_nonneg (k * a - b)]
      have := (mul_nonneg_iff_of_pos_left hpos).1 key
      linarith

/-- The darts of a path, with their reverses, are distinct ordered pairs. -/
lemma path_pairs_nodup {hG : GCM A} {u v : ι} {w : (adjG A hG).Walk u v} (hw : w.IsPath) :
    (w.darts.map (fun d => (d.fst, d.snd)) ++ w.darts.map (fun d => (d.snd, d.fst))).Nodup := by
  have hdn : w.darts.Nodup := SimpleGraph.Walk.darts_nodup_of_support_nodup hw.support_nodup
  have hen : (w.darts.map SimpleGraph.Dart.edge).Nodup := hw.edges_nodup
  have hinj1 : ∀ d ∈ w.darts, ∀ d' ∈ w.darts, (d.fst, d.snd) = (d'.fst, d'.snd) → d = d' :=
    fun d _ d' _ h => by
      apply SimpleGraph.Dart.ext; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2
  have hinj2 : ∀ d ∈ w.darts, ∀ d' ∈ w.darts, (d.snd, d.fst) = (d'.snd, d'.fst) → d = d' :=
    fun d _ d' _ h => by
      apply SimpleGraph.Dart.ext; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  refine List.nodup_append.2 ⟨List.Nodup.map_on hinj1 hdn, List.Nodup.map_on hinj2 hdn, ?_⟩
  intro p hp q hq hpq
  simp only [List.mem_map] at hp hq
  obtain ⟨d, hd, rfl⟩ := hp
  obtain ⟨d', hd', rfl⟩ := hq
  simp only [Prod.mk.injEq] at hpq
  have hsw : d'.toProd = d.toProd.swap := Prod.ext hpq.2.symm hpq.1.symm
  have hedge : d.edge = d'.edge := by
    simp only [SimpleGraph.Dart.edge, hsw]; exact Sym2.eq_swap
  have := List.inj_on_of_nodup_map hen hd hd' hedge
  subst this
  exact d.adj.1 hpq.1

/-- Along a path, the edge terms sum to at most `xᵀAx`. -/
lemma path_eterm_le (hA : AffData A δ) (x : ι → ℝ) {u v : ι} {w : (adjG A hA.gcm).Walk u v} (hw : w.IsPath) :
    (w.darts.map fun d => eterm A δ x d.fst d.snd).sum ≤ qf A x := by
  classical
  set L := w.darts.map (fun d => (d.fst, d.snd)) ++ w.darts.map (fun d => (d.snd, d.fst))
  have hL := path_pairs_nodup hw
  have h1 : (L.map fun p => eterm A δ x p.1 p.2).sum = 2 * (w.darts.map fun d => eterm A δ x d.fst d.snd).sum := by
    simp only [L, List.map_append, List.map_map, List.sum_append]
    have : (w.darts.map ((fun p : ι × ι => eterm A δ x p.1 p.2) ∘ fun d => (d.snd, d.fst))) =
        w.darts.map ((fun p : ι × ι => eterm A δ x p.1 p.2) ∘ fun d => (d.fst, d.snd)) :=
      List.map_congr_left fun d _ => by simp [eterm_symm hA x d.snd d.fst]
    rw [this]; simp only [Function.comp_def]; ring
  have h2 : (L.map fun p => eterm A δ x p.1 p.2).sum ≤ ∑ p : ι × ι, eterm A δ x p.1 p.2 := by
    rw [← List.sum_toFinset _ hL]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => eterm_nonneg hA x p.1 p.2
  have h3 : ∑ p : ι × ι, eterm A δ x p.1 p.2 = 2 * qf A x := by
    rw [qf_sos hA, ← univ_product_univ, sum_product]
  linarith

/-- **The path bound.** -/
theorem path_bound (hA : AffData A δ) (x : ι → ℝ) (i j : ι) :
    (x i / δ i - x j / δ j) ^ 2 ≤ (Fintype.card ι - 1 : ℝ) * qf A x := by
  classical
  obtain ⟨w0⟩ := reach_aff hA i j
  set w := w0.bypass
  have hw : w.IsPath := SimpleGraph.Walk.bypass_isPath _
  set z : ι → ℝ := fun a => x a / δ a
  have hcs := walk_cs (hG := hA.gcm) z w
  have hlen : (w.length : ℝ) ≤ Fintype.card ι - 1 := by
    have := hw.length_lt
    have h1 : w.length + 1 ≤ Fintype.card ι := this
    have : ((w.length + 1 : ℕ) : ℝ) ≤ Fintype.card ι := by exact_mod_cast h1
    push_cast at this; linarith
  have hterm : (w.darts.map fun d => (z d.fst - z d.snd) ^ 2).sum ≤
      (w.darts.map fun d => eterm A δ x d.fst d.snd).sum := by
    refine List.sum_le_sum fun d _ => ?_
    have hadj := d.adj
    have h1 : (A d.fst d.snd : ℝ) ≤ -1 := by
      have := hA.gcm.off _ _ hadj.1
      have : A d.fst d.snd ≤ -1 := by have := hadj.2; omega
      exact_mod_cast this
    have ha := delta_pos hA d.fst; have hb := delta_pos hA d.snd
    have h1a : (1 : ℝ) ≤ δ d.fst := by exact_mod_cast hA.pos d.fst
    have h1b : (1 : ℝ) ≤ δ d.snd := by exact_mod_cast hA.pos d.snd
    unfold eterm
    have : (1 : ℝ) ≤ -(A d.fst d.snd : ℝ) * δ d.fst * δ d.snd := by
      have : (1 : ℝ) ≤ δ d.fst * δ d.snd := by nlinarith
      nlinarith
    have hsq := sq_nonneg (x d.fst / δ d.fst - x d.snd / δ d.snd)
    show (x d.fst / δ d.fst - x d.snd / δ d.snd) ^ 2 ≤ _
    nlinarith
  have hS : 0 ≤ (w.darts.map fun d => (z d.fst - z d.snd) ^ 2).sum := List.sum_nonneg fun a ha => by
    simp only [List.mem_map] at ha; obtain ⟨d, -, rfl⟩ := ha; exact sq_nonneg _
  have hqf := path_eterm_le hA x hw
  have hq0 := qf_nonneg hA x
  calc (x i / δ i - x j / δ j) ^ 2 = (z i - z j) ^ 2 := rfl
    _ ≤ w.length * (w.darts.map fun d => (z d.fst - z d.snd) ^ 2).sum := hcs
    _ ≤ (Fintype.card ι - 1 : ℝ) * qf A x := by
        apply mul_le_mul hlen (hterm.trans hqf) hS
        have : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
        linarith

/-! ### Cauchy–Schwarz, Minkowski -/

lemma qf_sub (hA : GCM A) (x y : ι → ℝ) : qf A (x - y) = qf A x - 2 * bf A x y + qf A y := by
  rw [qf_eq_bf (x - y), bf_sub_left, bf_sub_right hA, bf_sub_right hA, bf_symm hA y x, qf_eq_bf x, qf_eq_bf y]
  ring

/-- Cauchy–Schwarz for the semidefinite form. -/
lemma bf_le (hA : AffData A δ) (x y : ι → ℝ) : bf A x y ≤ Real.sqrt (qf A x) * Real.sqrt (qf A y) := by
  have hx := qf_nonneg hA x; have hy := qf_nonneg hA y
  set s := Real.sqrt (qf A x); set r := Real.sqrt (qf A y)
  have hs : s ^ 2 = qf A x := Real.sq_sqrt hx
  have hr : r ^ 2 = qf A y := Real.sq_sqrt hy
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have key : ∀ a b : ℝ, 0 ≤ a ^ 2 * qf A x - 2 * a * b * bf A x y + b ^ 2 * qf A y := by
    intro a b
    have := qf_nonneg hA (a • x - b • y)
    rwa [qf_sub hA.gcm, qf_eq_bf (a • x), qf_eq_bf (b • y), bf_smul_left, bf_smul_right hA.gcm, bf_smul_left,
      bf_smul_right hA.gcm, bf_smul_left, bf_smul_right hA.gcm, ← qf_eq_bf, ← qf_eq_bf,
      show a * (a * qf A x) - 2 * (a * (b * bf A x y)) + b * (b * qf A y) =
        a ^ 2 * qf A x - 2 * a * b * bf A x y + b ^ 2 * qf A y by ring] at this
  rcases eq_or_lt_of_le hr0 with hr' | hr'
  · -- `qf y = 0`: then `bf x y ≤ 0`
    have hy0 : qf A y = 0 := by rw [← hr, ← hr']; ring
    rw [← hr', mul_zero]
    by_contra hc; push Not at hc
    have := key (qf A x + 1) (1 / (2 * bf A x y) * (qf A x + 1) ^ 2 + 1)
    rw [hy0] at this
    have hb : 0 < bf A x y := hc
    have h2 : 2 * (qf A x + 1) * (1 / (2 * bf A x y) * (qf A x + 1) ^ 2 + 1) * bf A x y =
        (qf A x + 1) ^ 3 + 2 * (qf A x + 1) * bf A x y := by field_simp
    nlinarith
  · have := key r s
    rw [← hs, ← hr] at this
    have : 2 * r * s * bf A x y ≤ 2 * r * s * (s * r) := by nlinarith
    rcases eq_or_lt_of_le hs0 with hs' | hs'
    · -- `qf x = 0`, symmetric
      have hx0 : qf A x = 0 := by rw [← hs, ← hs']; ring
      rw [← hs', zero_mul]
      by_contra hc; push Not at hc
      have := key (1 / (2 * bf A x y) * (qf A y + 1) ^ 2 + 1) (qf A y + 1)
      rw [hx0] at this
      have h2 : 2 * (1 / (2 * bf A x y) * (qf A y + 1) ^ 2 + 1) * (qf A y + 1) * bf A x y =
          (qf A y + 1) ^ 3 + 2 * (qf A y + 1) * bf A x y := by field_simp
      nlinarith
    · have hrs : 0 < 2 * r * s := by positivity
      nlinarith

/-- **Minkowski**: `√Q(x − y) ≥ √Q(x) − √Q(y)`, in the squared form. -/
lemma qf_sub_ge (hA : AffData A δ) (x y : ι → ℝ) :
    (Real.sqrt (qf A x) - Real.sqrt (qf A y)) ^ 2 ≤ qf A (x - y) := by
  rw [qf_sub hA.gcm]
  have := bf_le hA x y
  have hx := Real.sq_sqrt (qf_nonneg hA x); have hy := Real.sq_sqrt (qf_nonneg hA y)
  nlinarith

/-! ### The core bound -/

/-- **CORE**: if `y_o = 0`, the pairings `(Ay)_j ≤ 0` off `o` and `Σ_{j≠o} δ_j (−(Ay)_j) ≤ L`, then
`yᵀAy ≤ (|ι| − 1) L²`. -/
theorem core_bound (hA : AffData A δ) {o : ι} (hδo : δ o = 1) {y : ι → ℝ} (hyo : y o = 0) {L : ℝ}
    (hneg : ∀ j, j ≠ o → ax A y j ≤ 0) (hsum : ∑ j ∈ univ.erase o, (δ j : ℝ) * -ax A y j ≤ L) :
    qf A y ≤ (Fintype.card ι - 1 : ℝ) * L ^ 2 := by
  set Q := qf A y
  have hQ0 : 0 ≤ Q := qf_nonneg hA y
  set m1 : ℝ := Fintype.card ι - 1
  have hm1 : 0 ≤ m1 := by
    have : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨o⟩
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast this
    simp only [m1]; linarith
  set M := Real.sqrt (m1 * Q)
  have hM : ∀ j, |y j| / δ j ≤ M := by
    intro j
    have h := path_bound hA y j o
    rw [hyo, zero_div, sub_zero] at h
    have hd := delta_pos hA j
    have : |y j / δ j| ≤ M := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h
    rwa [abs_div, abs_of_pos hd] at this
  have hL0 : 0 ≤ L := le_trans (sum_nonneg fun j hj => mul_nonneg (delta_pos hA j).le
    (by have := hneg j (ne_of_mem_erase hj); linarith)) hsum
  have hQle : Q ≤ L * M := by
    have h1 : Q = ∑ j ∈ univ.erase o, y j * ax A y j := by
      rw [show Q = bf A y y from rfl, bf_eq_sum_ax, ← add_sum_erase _ _ (mem_univ o), hyo, zero_mul, zero_add]
    have h2 : ∀ j ∈ univ.erase o, y j * ax A y j ≤ M * ((δ j : ℝ) * -ax A y j) := by
      intro j hj
      have hn := hneg j (ne_of_mem_erase hj)
      have hd := delta_pos hA j
      have hm := hM j
      have : |y j| ≤ M * δ j := by rwa [div_le_iff₀ hd] at hm
      have : y j * ax A y j ≤ |y j| * -ax A y j := by
        have := neg_abs_le (y j)
        nlinarith [abs_nonneg (y j)]
      nlinarith
    calc Q = ∑ j ∈ univ.erase o, y j * ax A y j := h1
      _ ≤ ∑ j ∈ univ.erase o, M * ((δ j : ℝ) * -ax A y j) := sum_le_sum h2
      _ = M * ∑ j ∈ univ.erase o, (δ j : ℝ) * -ax A y j := by rw [mul_sum]
      _ ≤ M * L := mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
      _ = L * M := by ring
  have hMsq : M ^ 2 = m1 * Q := Real.sq_sqrt (mul_nonneg hm1 hQ0)
  have : Q ^ 2 ≤ L ^ 2 * (m1 * Q) := by
    rw [← hMsq]; nlinarith [Real.sqrt_nonneg (m1 * Q)]
  rcases eq_or_lt_of_le hQ0 with h | h
  · rw [← h]; positivity
  · nlinarith

end QuiverMutation.SimpleDesc.EvictInc
