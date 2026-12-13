import QuiverMutation.SimpleDesc.Aff
import QuiverMutation.UGPattern

/-!
# SDESC: path estimates (Lemmas 7.1 and 7.3)

* `path_bound` (**Lemma 7.1**): on a connected indefinite block `J`, a nonnegative `T` with `G T ≥ −b` on `J`
  satisfies `T ≤ (2310 |J| + |J|²) b` (pattern lemma `UGPattern.pattern_lemma` + a spanning tree);
* `affine_bound` (**Lemma 7.3**, core): on an affine block with null vector `d`, with `c = min_J T/d` attained at
  `j₀`, `0 ≤ T_j − c d_j ≤ d_j √(2|J| F)` for `F = TᵀGT` (sum of squares + Cauchy–Schwarz along a tree).
-/

namespace QuiverMutation.SimpleDesc

open Finset UGFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℤ}

lemma G_le_neg_one (hG : GCM G) {a b : ι} (hab : a ≠ b) (h : G a b ≠ 0) : G a b ≤ -1 := by
  have := hG.off a b hab; omega

/-- `(G T)_p ≤ 2 T_p − T_a` for a neighbour `a` (all `T ≥ 0`). -/
lemma gv_le_one (hG : GCM G) {T : ι → ℤ} (hT0 : ∀ c, 0 ≤ T c) {p a : ι} (hap : a ≠ p) (hpa : G p a ≠ 0) :
    gv G T p ≤ 2 * T p - T a := by
  unfold gv
  rw [← Finset.sum_erase_add _ _ (mem_univ p), ← Finset.sum_erase_add _ _ (mem_erase.2 ⟨hap, mem_univ a⟩)]
  have h1 : ∑ c ∈ (univ.erase p).erase a, G p c * T c ≤ 0 := Finset.sum_nonpos fun c hc => by
    have hcp : c ≠ p := (mem_erase.1 (mem_erase.1 hc).2).1
    exact mul_nonpos_of_nonpos_of_nonneg (hG.off p c (Ne.symm hcp)) (hT0 c)
  have h2 := G_le_neg_one hG (Ne.symm hap) hpa
  have h3 := hT0 a
  rw [hG.diag p]
  nlinarith

/-- `(G T)_p ≤ 2 T_p − T_a − T_b` for two distinct neighbours. -/
lemma gv_le_two (hG : GCM G) {T : ι → ℤ} (hT0 : ∀ c, 0 ≤ T c) {p a b : ι} (hap : a ≠ p) (hbp : b ≠ p)
    (hab : a ≠ b) (hpa : G p a ≠ 0) (hpb : G p b ≠ 0) : gv G T p ≤ 2 * T p - T a - T b := by
  unfold gv
  have hb1 : b ∈ (univ.erase p).erase a := mem_erase.2 ⟨Ne.symm hab, mem_erase.2 ⟨hbp, mem_univ b⟩⟩
  rw [← Finset.sum_erase_add _ _ (mem_univ p), ← Finset.sum_erase_add _ _ (mem_erase.2 ⟨hap, mem_univ a⟩),
    ← Finset.sum_erase_add _ _ hb1]
  have h1 : ∑ c ∈ ((univ.erase p).erase a).erase b, G p c * T c ≤ 0 := Finset.sum_nonpos fun c hc => by
    have hcp : c ≠ p := (mem_erase.1 (mem_erase.1 (mem_erase.1 hc).2).2).1
    exact mul_nonpos_of_nonpos_of_nonneg (hG.off p c (Ne.symm hcp)) (hT0 c)
  have h2 := G_le_neg_one hG (Ne.symm hap) hpa
  have h2' := G_le_neg_one hG (Ne.symm hbp) hpb
  have h3 := hT0 a; have h3' := hT0 b
  rw [hG.diag p]
  nlinarith

/-- In a tree, the grandparent differs from the vertex. -/
lemma Tree.par_par_ne {J : Finset ι} {u : ι} {par : ι → ι} {anc : ι → Finset ι}
    (hT : Tree G J u par anc) {v : ι} (hv : v ∈ J) (hvu : v ≠ u) (hpu : par v ≠ u) : par (par v) ≠ v := by
  intro e
  obtain ⟨h1, -, h3, h4⟩ := hT.step v hv hvu
  obtain ⟨-, -, h3', -⟩ := hT.step (par v) h1 hpu
  apply h4
  rw [h3', e, h3]
  exact mem_insert_of_mem (mem_insert_self _ _)

/-- **Lemma 7.1 (path estimate).** -/
theorem path_bound (hG : GCM G) {J : Finset ι} (hJ : CutConn G J) (hnp : ¬ PSDJ G J) {T : ι → ℤ}
    (hT0 : ∀ c, 0 ≤ T c) (hTs : ∀ c, c ∉ J → T c = 0) {b : ℤ} (hb : 0 ≤ b)
    (hlow : ∀ l ∈ J, -b ≤ gv G T l) : ∀ v ∈ J, T v ≤ (2310 * J.card + J.card ^ 2) * b := by
  obtain ⟨K, hKJ, hKne, hKc, v, hw⟩ := UGPattern.pattern_lemma hG J hnp
  -- `Σ_K T ≤ 2310 b`
  have e1 : ∑ k ∈ K, v k * gv G T k = ∑ c, T c * ∑ k ∈ K, v k * G k c := by
    unfold gv
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ c, T c * ∑ k ∈ K, v k * G k c ≤ -∑ c ∈ K, T c := by
    rw [← Finset.sum_add_sum_compl K]
    have h1 : ∑ c ∈ K, T c * ∑ k ∈ K, v k * G k c ≤ ∑ c ∈ K, -T c :=
      Finset.sum_le_sum fun c hc => by nlinarith [hw.col c hc, hT0 c]
    have h2 : ∑ c ∈ Kᶜ, T c * ∑ k ∈ K, v k * G k c ≤ 0 := Finset.sum_nonpos fun c hc =>
      mul_nonpos_of_nonneg_of_nonpos (hT0 c) (Finset.sum_nonpos fun k hk =>
        mul_nonpos_of_nonneg_of_nonpos (by have := hw.pos k hk; omega)
          (hG.off k c (fun e => (mem_compl.1 hc) (e ▸ hk))))
    rw [Finset.sum_neg_distrib] at h1; linarith
  have e3 : -(2310 * b) ≤ ∑ k ∈ K, v k * gv G T k := by
    have h1 : ∑ k ∈ K, v k * (-b) ≤ ∑ k ∈ K, v k * gv G T k := Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (hlow k (hKJ hk)) (by have := hw.pos k hk; omega)
    have h2 : ∑ k ∈ K, v k ≤ 231 * K.card := by
      have := Finset.sum_le_sum fun k hk => hw.le k hk
      simpa [mul_comm] using this
    have h3 : ∑ k ∈ K, v k * (-b) = -((∑ k ∈ K, v k) * b) := by rw [Finset.sum_mul]; simp [mul_neg]
    have h4 : (∑ k ∈ K, v k) * b ≤ 2310 * b := mul_le_mul_of_nonneg_right (by omega) hb
    linarith
  have hsumK : ∑ c ∈ K, T c ≤ 2310 * b := by linarith
  obtain ⟨u, hu⟩ := hKne
  have hTu : T u ≤ 2310 * b :=
    (Finset.single_le_sum (fun c _ => hT0 c) hu).trans hsumK
  have huJ := hKJ hu
  obtain ⟨par, anc, hT⟩ := exists_tree (fun a b => hG.symm a b) hJ huJ
  -- the tree estimate
  have claim : ∀ v ∈ J, 2 * T v ≤ 2 * (((anc v).card : ℤ) + 1) * T u + ((anc v).card : ℤ) *
      (((anc v).card : ℤ) + 1) * b ∧ (v ≠ u → T v - T (par v) ≤ T u + ((anc v).card : ℤ) * b) := by
    refine hT.induction _ ⟨by rw [hT.root]; simp, fun h => absurd rfl h⟩ ?_
    intro x hx hxu ih
    obtain ⟨h1, h2, h3, h4⟩ := hT.step x hx hxu
    have hcard : ((anc x).card : ℤ) = (anc (par x)).card + 1 := by
      rw [h3, card_insert_of_notMem h4]; push_cast; ring
    have hxp : x ≠ par x := fun e => h4 (by rw [← e, h3]; exact mem_insert_self _ _)
    have hsym2 : G (par x) x ≠ 0 := by rw [hG.symm]; exact h2
    rw [hcard]
    by_cases hpu : par x = u
    · have hroot : (anc (par x)).card = 0 := by rw [hpu, hT.root]; simp
      rw [hroot]
      have := gv_le_one hG hT0 hxp hsym2
      have := hlow (par x) h1
      rw [hpu] at *
      push_cast
      constructor <;> [linarith; (intro _; linarith)]
    · obtain ⟨g1, g2, -, g4⟩ := hT.step (par x) h1 hpu
      have hgx := hT.par_par_ne hx hxu hpu
      have hgp : par (par x) ≠ par x := fun e => g4 (by
        obtain ⟨-, -, g3, -⟩ := hT.step (par x) h1 hpu
        rw [e, g3]; exact mem_insert_self _ _)
      have hgv := gv_le_two hG hT0 hxp hgp (Ne.symm hgx) hsym2 g2
      have := hlow (par x) h1
      obtain ⟨ih1, ih2⟩ := ih
      have ih2 := ih2 hpu
      set k : ℤ := ((anc (par x)).card : ℤ)
      constructor
      · nlinarith
      · intro _; nlinarith
  intro x hx
  obtain ⟨c1, -⟩ := claim x hx
  have hk := hT.card_anc huJ hx
  set k : ℤ := ((anc x).card : ℤ)
  set N : ℤ := (J.card : ℤ)
  have hkN : k + 1 ≤ N := by simp only [k, N]; exact_mod_cast hk
  have hk0 : 0 ≤ k := by simp [k]
  have m1 : (k + 1) * T u ≤ N * (2310 * b) :=
    mul_le_mul hkN hTu (hT0 u) (by omega)
  have m2 : k * (k + 1) * b ≤ N ^ 2 * b :=
    mul_le_mul_of_nonneg_right (by nlinarith) hb
  nlinarith

/-! ### Affine blocks: sum of squares and the tree Cauchy–Schwarz bound -/

/-- **Sum of squares (Lemma 3.1).** `(d u)ᵀ G (d u) = −½ Σ G_jl d_j d_l (u_j − u_l)²`. -/
lemma sos_identity (hG : GCM G) {J : Finset ι} {d : ι → ℤ} (hA : AffB G J d) (u : ι → ℝ) :
    ∑ j, ∑ l, ((d j : ℝ) * u j) * (G j l : ℝ) * ((d l : ℝ) * u l) =
      -(1 / 2) * ∑ j, ∑ l, (G j l : ℝ) * d j * d l * (u j - u l) ^ 2 := by
  have key1 : ∀ j, (d j : ℝ) * ∑ l, (G j l : ℝ) * d l = 0 := by
    intro j
    by_cases hj : j ∈ J
    · have := hA.null j hj
      unfold gv at this
      have : ∑ l, (G j l : ℝ) * d l = 0 := by exact_mod_cast this
      rw [this, mul_zero]
    · rw [hA.supp j hj]; simp
  have key2 : ∀ l, (d l : ℝ) * ∑ j, (G j l : ℝ) * d j = 0 := by
    intro l
    have : ∑ j, (G j l : ℝ) * d j = ∑ j, (G l j : ℝ) * d j :=
      Finset.sum_congr rfl fun j _ => by rw [hG.symm j l]
    rw [this]; exact key1 l
  have hA1 : ∑ j, ∑ l, (G j l : ℝ) * d j * d l * u j ^ 2 = 0 := by
    have : ∀ j, ∑ l, (G j l : ℝ) * d j * d l * u j ^ 2 = u j ^ 2 * ((d j : ℝ) * ∑ l, (G j l : ℝ) * d l) := by
      intro j; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [this, key1, mul_zero, Finset.sum_const_zero]
  have hA3 : ∑ j, ∑ l, (G j l : ℝ) * d j * d l * u l ^ 2 = 0 := by
    rw [Finset.sum_comm]
    have : ∀ l, ∑ j, (G j l : ℝ) * d j * d l * u l ^ 2 = u l ^ 2 * ((d l : ℝ) * ∑ j, (G j l : ℝ) * d j) := by
      intro l; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [this, key2, mul_zero, Finset.sum_const_zero]
  have hexp : ∑ j, ∑ l, (G j l : ℝ) * d j * d l * (u j - u l) ^ 2 =
      ∑ j, ∑ l, (G j l : ℝ) * d j * d l * u j ^ 2 -
        2 * ∑ j, ∑ l, ((d j : ℝ) * u j) * (G j l : ℝ) * ((d l : ℝ) * u l) +
        ∑ j, ∑ l, (G j l : ℝ) * d j * d l * u l ^ 2 := by
    rw [Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hexp, hA1, hA3]; ring

/-- **Lemma 7.3 (core).** With `c = min_J T/d` (attained at `j₀`), `0 ≤ T_j − c d_j ≤ d_j √(2|J| F)` on `J`,
`F = TᵀGT`. -/
theorem affine_bound (hG : GCM G) {J : Finset ι} {d : ι → ℤ} (hA : AffB G J d) (hJne : J.Nonempty)
    {T : ι → ℤ} (hTs : ∀ c, c ∉ J → T c = 0) (hT0 : ∀ c, 0 ≤ T c) :
    ∃ c : ℝ, 0 ≤ c ∧ (∃ j0 ∈ J, (T j0 : ℝ) = c * d j0) ∧ ∀ j ∈ J, 0 ≤ (T j : ℝ) - c * d j ∧
      (T j : ℝ) - c * d j ≤ d j * Real.sqrt (2 * J.card * (Q G T T : ℝ)) := by
  obtain ⟨j0, hj0, hmin⟩ := J.exists_min_image (fun j => (T j : ℝ) / d j) hJne
  have hdpos : ∀ j ∈ J, (0 : ℝ) < d j := fun j hj => by exact_mod_cast hA.pos j hj
  set c : ℝ := (T j0 : ℝ) / d j0 with hc
  set u : ι → ℝ := fun j => (T j : ℝ) / d j with hu
  have hTu : ∀ j, (T j : ℝ) = d j * u j := by
    intro j
    by_cases hj : j ∈ J
    · simp only [u]; field_simp [(hdpos j hj).ne']
    · simp [u, hTs j hj, hA.supp j hj]
  have hc0 : 0 ≤ c := div_nonneg (by exact_mod_cast hT0 j0) (hdpos j0 hj0).le
  have hcu : ∀ j ∈ J, c ≤ u j := fun j hj => hmin j hj
  -- `F` as a sum of squares
  have hF : (Q G T T : ℝ) = -(1 / 2) * ∑ j, ∑ l, (G j l : ℝ) * d j * d l * (u j - u l) ^ 2 := by
    rw [← sos_identity hG hA u]
    unfold Q; push_cast
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [hTu j, hTu l]
  have hterm : ∀ j l, 0 ≤ -((G j l : ℝ) * d j * d l * (u j - u l) ^ 2) := by
    intro j l
    by_cases hjl : j = l
    · subst hjl; simp
    · have h1 : (G j l : ℝ) ≤ 0 := by exact_mod_cast hG.off j l hjl
      have h2 : (0 : ℝ) ≤ d j := by
        by_cases hj : j ∈ J
        · exact (hdpos j hj).le
        · rw [hA.supp j hj]; simp
      have h3 : (0 : ℝ) ≤ d l := by
        by_cases hl : l ∈ J
        · exact (hdpos l hl).le
        · rw [hA.supp l hl]; simp
      have := mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.2 h1) h2) h3) (sq_nonneg (u j - u l))
      linarith
  have h2F : ∑ j, ∑ l, -((G j l : ℝ) * d j * d l * (u j - u l) ^ 2) = 2 * (Q G T T : ℝ) := by
    rw [hF]; simp only [Finset.sum_neg_distrib]; ring
  obtain ⟨par, anc, hT⟩ := exists_tree (fun a b => hG.symm a b) hA.conn hj0
  -- tree edges carry at most `2F`
  have hedges : ∑ v ∈ J.erase j0, (u v - u (par v)) ^ 2 ≤ 2 * (Q G T T : ℝ) := by
    rw [← h2F]
    calc ∑ v ∈ J.erase j0, (u v - u (par v)) ^ 2
        ≤ ∑ v ∈ J.erase j0, ∑ l, -((G v l : ℝ) * d v * d l * (u v - u l) ^ 2) := by
          refine Finset.sum_le_sum fun v hv => ?_
          obtain ⟨hvu, hvJ⟩ := mem_erase.1 hv
          obtain ⟨h1, h2, -, -⟩ := hT.step v hvJ hvu
          have hvp : v ≠ par v := by
            intro e; obtain ⟨-, -, h3, h4⟩ := hT.step v hvJ hvu
            exact h4 (by rw [← e, h3]; exact mem_insert_self _ _)
          refine le_trans ?_ (Finset.single_le_sum (fun l _ => hterm v l) (mem_univ (par v)))
          have hG1 : (G v (par v) : ℝ) ≤ -1 := by exact_mod_cast G_le_neg_one hG hvp h2
          have hd1 : (1 : ℝ) ≤ d v := by exact_mod_cast hA.pos v hvJ
          have hd2 : (1 : ℝ) ≤ d (par v) := by exact_mod_cast hA.pos (par v) h1
          have hsq := sq_nonneg (u v - u (par v))
          have : (1 : ℝ) ≤ -(G v (par v) : ℝ) * d v * d (par v) :=
            one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hd1) hd2
          nlinarith
      _ ≤ ∑ v, ∑ l, -((G v l : ℝ) * d v * d l * (u v - u l) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
            Finset.sum_nonneg fun l _ => hterm v l
  have hF0 : 0 ≤ (Q G T T : ℝ) := by
    have h0 : (0 : ℝ) ≤ ∑ v ∈ J.erase j0, (u v - u (par v)) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
    linarith [hedges]
  -- Cauchy–Schwarz along the tree
  have hcs : ∀ v ∈ J, (u v - c) ^ 2 ≤ (anc v).card * ∑ a ∈ anc v, (u a - u (par a)) ^ 2 := by
    have hu0 : u j0 = c := rfl
    refine hT.induction _ (by rw [hT.root, hu0]; simp) ?_
    intro v hv hvu ih
    obtain ⟨h1, -, h3, h4⟩ := hT.step v hv hvu
    rw [h3, card_insert_of_notMem h4, Finset.sum_insert h4]
    set k : ℝ := ((anc (par v)).card : ℝ)
    set S := ∑ a ∈ anc (par v), (u a - u (par a)) ^ 2
    set y := u (par v) - c
    set Δ := u v - u (par v)
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg _
    have e : u v - c = y + Δ := by simp only [y, Δ]; ring
    rw [e]; push_cast
    rcases Nat.eq_zero_or_pos (anc (par v)).card with hk | hk
    · have hk' : k = 0 := by simp [k, hk]
      rw [hk'] at ih
      have : y = 0 := by nlinarith [sq_nonneg y]
      rw [this, hk]; simp only [Nat.cast_zero, zero_add, one_mul]; nlinarith [sq_nonneg Δ]
    · have hkpos : (0 : ℝ) < k := by simp only [k]; exact_mod_cast hk
      have hmain : k * (y + Δ) ^ 2 ≤ k * ((k + 1) * (Δ ^ 2 + S)) := by
        nlinarith [sq_nonneg (y - k * Δ), mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ k + 1)]
      exact le_of_mul_le_mul_left hmain hkpos
  refine ⟨c, hc0, ⟨j0, hj0, by rw [hc, div_mul_cancel₀ _ (hdpos j0 hj0).ne']⟩, fun j hj => ?_⟩
  have hyj : 0 ≤ u j - c := by linarith [hcu j hj]
  have hTj : (T j : ℝ) - c * d j = d j * (u j - c) := by rw [hTu j]; ring
  rw [hTj]
  refine ⟨mul_nonneg (hdpos j hj).le hyj, mul_le_mul_of_nonneg_left ?_ (hdpos j hj).le⟩
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  have hsub : anc j ⊆ J.erase j0 := hT.sub j hj
  have hS : ∑ a ∈ anc j, (u a - u (par a)) ^ 2 ≤ 2 * (Q G T T : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => sq_nonneg _).trans hedges
  have hcard : ((anc j).card : ℝ) ≤ J.card := by
    have := card_le_card hsub; rw [card_erase_of_mem hj0] at this
    have : (anc j).card ≤ J.card := by omega
    exact_mod_cast this
  have hS0 : 0 ≤ ∑ a ∈ anc j, (u a - u (par a)) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  calc (u j - c) ^ 2 ≤ (anc j).card * ∑ a ∈ anc j, (u a - u (par a)) ^ 2 := hcs j hj
    _ ≤ J.card * (2 * (Q G T T : ℝ)) := mul_le_mul hcard hS hS0 (Nat.cast_nonneg _)
    _ = 2 * J.card * (Q G T T : ℝ) := by ring

end QuiverMutation.SimpleDesc
