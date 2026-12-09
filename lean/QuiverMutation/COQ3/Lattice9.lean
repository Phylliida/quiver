import QuiverMutation.COQ2.FewVertexLattice
import QuiverMutation.COQ.BraidGcd

/-!
# Alexander lattices of the quivers `Q_m` and `Q_{m,δ}` ([FN, Ex 9.5, 9.6])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).

A column `(p, q, r)` of the matrices in [FN] stands for the polynomial `pp p q r = p + q t + r t²`.

* `Q_m` ([FN, Ex 7.10, 9.5]): `U = [[1, -m, 2], [0, 1, -m], [0, 0, 1]]`, i.e. `quiv3 m m (-2)`.
  **`fn_ex_9_5`**: `𝐝_2(Q_m, t)` is the `ℤ`-span of the six columns, equivalently of the four
  columns displayed in [FN]. **`fn_ex_9_5_distinct`**: the lattices are distinct for distinct
  positive `m`.
* `Q_{m,δ}` ([FN, Ex 9.6]): `U = [[1, -m, m - δ], [0, 1, -2], [0, 0, 1]]`, i.e. `quiv3 m 2 (δ - m)`.
  **`fn_ex_9_6`**: `𝐝_2(Q_{m,δ}, t)` is the `ℤ`-span of the nine columns, equivalently of the eight
  columns displayed in [FN] (for all integers `m`, `δ`). **`fn_ex_9_6_delta_10`**: for `δ = 10` and
  `m, m' ∈ {0, …, 5}`, `𝐝_2(Q_{m,10}, t) = 𝐝_2(Q_{m',10}, t)` iff `m = m'` or `{m, m'} = {0, 4}` or
  `{m, m'} = {1, 5}`. **`fn_ex_9_6_gcd`**: the multisets of gcd's ([FN, Def 19.16]) of `Q_{0,10}` and
  `Q_{4,10}`, and of `Q_{1,10}` and `Q_{5,10}`, differ.
-/

namespace QuiverMutation.COQ3

open Polynomial QuiverMutation QuiverMutation.COQ QuiverMutation.COQ2

/-- The eight columns of the simplified matrix of [FN, Ex 9.6]. -/
def eightCols (m δ : ℤ) : Set ℤ[X] :=
  {pp 1 2 1, pp 0 (2*δ-m) (-m), pp 0 (δ+m) (m-δ), pp 0 (δ*m-m^2+2) (-2), pp 0 (m^2-4) 0,
    pp 0 (δ^2) 0, pp 0 (4*δ) 0, pp 0 (2*δ*m) 0}

/-- Hermite normal forms of the lattices `𝐝_2(Q_{m,10}, t)` (`m = 0, 4`; `1, 5`; `2`; `3`). -/
def hnfA : Set ℤ[X] := {pp 1 0 3, pp 0 2 2, pp 0 0 4}
def hnfB : Set ℤ[X] := {pp 1 0 0, pp 0 1 0, pp 0 0 1}
def hnfC : Set ℤ[X] := {pp 1 0 19, pp 0 2 2, pp 0 0 20}
def hnfD : Set ℤ[X] := {pp 1 0 4, pp 0 1 1, pp 0 0 5}

/-! ### Tools -/

lemma mem_span_combo {S : Set ℤ[X]} (l : List (ℤ × ℤ[X])) (hl : ∀ q ∈ l, q.2 ∈ S) {p : ℤ[X]}
    (hp : p = (l.map fun q => q.1 • q.2).sum) : p ∈ Submodule.span ℤ S := by
  subst hp
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (hl q (by simp))))
      (ih fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'))

lemma pp_sub (a b c a' b' c' : ℤ) : pp a b c - pp a' b' c' = pp (a - a') (b - b') (c - c') := by
  simp only [pp, map_sub]; ring

lemma pp_zsmul (k a b c : ℤ) : k • pp a b c = pp (k * a) (k * b) (k * c) := by
  simp only [pp, zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, map_mul]; ring

lemma pp_eq_zero {a b c : ℤ} (ha : a = 0) (hb : b = 0) (hc : c = 0) : pp a b c = 0 := by
  simp [pp, ha, hb, hc]

/-- Proves `pp a b c - k₁ • pp … - ⋯ = 0` coefficientwise. -/
macro "combo_tac" : tactic => `(tactic| (
  (try simp only [pp_zsmul, pp_sub])
  exact pp_eq_zero (by ring) (by ring) (by ring)))

lemma ms_step {S : Set ℤ[X]} {p : ℤ[X]} (k : ℤ) (g : ℤ[X]) (hg : g ∈ S)
    (h : p - k • g ∈ Submodule.span ℤ S) : p ∈ Submodule.span ℤ S := by
  have := Submodule.add_mem _ h (Submodule.smul_mem _ k (Submodule.subset_span hg))
  rwa [sub_add_cancel] at this

lemma ms_zero {S : Set ℤ[X]} {p : ℤ[X]} (h : p = 0) : p ∈ Submodule.span ℤ S := by
  rw [h]; exact Submodule.zero_mem _

/-- Proves `g ∈ {g₁, …, g_k}` for a syntactic occurrence of `g`, without deciding polynomial
equalities. -/
macro "mem_tac" : tactic => `(tactic| (
  (try simp only [eightCols, hnfA, hnfB, hnfC, hnfD])
  repeat (first
    | with_reducible exact Set.mem_insert _ _
    | with_reducible exact Set.mem_singleton _
    | apply Set.mem_insert_of_mem)))

lemma span_eq_of {S T : Set ℤ[X]} (h1 : ∀ g ∈ S, g ∈ Submodule.span ℤ T)
    (h2 : ∀ g ∈ T, g ∈ Submodule.span ℤ S) : Submodule.span ℤ S = Submodule.span ℤ T :=
  le_antisymm (Submodule.span_le.2 h1) (Submodule.span_le.2 h2)

lemma pp_coeff0 (a b c : ℤ) : (pp a b c).coeff 0 = a := by
  simp only [pp, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow]; norm_num
lemma pp_coeff1 (a b c : ℤ) : (pp a b c).coeff 1 = b := by
  simp only [pp, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow]; norm_num
lemma pp_coeff2 (a b c : ℤ) : (pp a b c).coeff 2 = c := by
  simp only [pp, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow]; norm_num

/-- A linear functional `a c₀ + b c₁ + c c₂` that is divisible by `N` on a spanning set is divisible by
`N` on the whole span. -/
lemma dvd_of_mem_span {S : Set ℤ[X]} (N a b c : ℤ)
    (hS : ∀ g ∈ S, N ∣ a * g.coeff 0 + b * g.coeff 1 + c * g.coeff 2) {p : ℤ[X]}
    (hp : p ∈ Submodule.span ℤ S) : N ∣ a * p.coeff 0 + b * p.coeff 1 + c * p.coeff 2 := by
  induction hp using Submodule.span_induction with
  | mem g hg => exact hS g hg
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [coeff_add]
    have := dvd_add hx hy
    convert this using 1; ring
  | smul k x _ hx =>
    simp only [zsmul_eq_mul, coeff_intCast_mul, Int.cast_id]
    have := dvd_mul_of_dvd_right hx k
    convert this using 1; ring

/-! ### `Q_m` ([FN, Ex 9.5]) -/

/-- **[FN, Ex 9.5]** `𝐝_2(Q_m, t)` is the `ℤ`-span of the columns of the `3 × 6` matrix, or equivalently of
the `3 × 4` matrix, displayed in [FN] (valid for every integer `m`). -/
theorem fn_ex_9_5 (m : ℤ) :
    alexLattice (companion (quiv3 m m (-2))) 2 = Submodule.span ℤ {pp 1 (m^2-2) 1, pp 1 2 1,
      pp 0 (-m) (-m), pp 0 (m^2-2) 2, pp 0 (m^3-4*m) 0, pp 0 (-8+2*m^2) 0} ∧
    alexLattice (companion (quiv3 m m (-2))) 2 =
      Submodule.span ℤ {pp 1 2 1, pp 0 2 2, pp 0 m m, pp 0 (m^2-4) 0} := by
  have h0 := (fn_ex_9_2_lattices m m (-2)).2.1
  rw [fn_ex_9_2_d2_spans] at h0
  have h1 : Submodule.span ℤ {pp 1 (m^2-2) 1, pp 1 (m^2-2) 1, pp 1 ((-2)^2-2) 1,
      pp 0 (m+m*(-2)) (-m), pp 0 (m+m*(-2)) (-m), pp 0 ((-2)+m*m) (-(-2)),
      pp 0 (m^3+2*m*(-2)) 0, pp 0 (m^3+2*m*(-2)) 0, pp 0 ((-2)^3+2*m*m) 0} =
      Submodule.span ℤ ({pp 1 (m^2-2) 1, pp 1 2 1, pp 0 (-m) (-m), pp 0 (m^2-2) 2,
        pp 0 (m^3-4*m) 0, pp 0 (-8+2*m^2) 0} : Set ℤ[X]) := by
    apply span_eq_of
    · intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ms_step (1) (pp 1 (m^2-2) 1) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 1 (m^2-2) 1) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 1 2 1) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (-m) (-m)) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (-m) (-m)) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (m^2-2) 2) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (m^3-4*m) 0) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (m^3-4*m) 0) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (-8+2*m^2) 0) (by mem_tac) (ms_zero (by combo_tac))
    · intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ms_step (1) (pp 1 (m^2-2) 1) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 1 ((-2)^2-2) 1) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (m+m*(-2)) (-m)) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 ((-2)+m*m) (-(-2))) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (m^3+2*m*(-2)) 0) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 ((-2)^3+2*m*m) 0) (by mem_tac) (ms_zero (by combo_tac))
  have h2 : Submodule.span ℤ ({pp 1 (m^2-2) 1, pp 1 2 1, pp 0 (-m) (-m), pp 0 (m^2-2) 2,
      pp 0 (m^3-4*m) 0, pp 0 (-8+2*m^2) 0} : Set ℤ[X]) =
      Submodule.span ℤ {pp 1 2 1, pp 0 2 2, pp 0 m m, pp 0 (m^2-4) 0} := by
    apply span_eq_of
    · intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ms_step (1) (pp 1 2 1) (by mem_tac) (ms_step (1) (pp 0 (m^2-4) 0) (by mem_tac) (ms_zero (by combo_tac)))
      · exact ms_step (1) (pp 1 2 1) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (-1) (pp 0 m m) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 2 2) (by mem_tac) (ms_step (1) (pp 0 (m^2-4) 0) (by mem_tac) (ms_zero (by combo_tac)))
      · exact ms_step (m) (pp 0 (m^2-4) 0) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (2) (pp 0 (m^2-4) 0) (by mem_tac) (ms_zero (by combo_tac))
    · intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact ms_step (1) (pp 1 2 1) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (m^2-2) 2) (by mem_tac) (ms_step (-1) (pp 1 (m^2-2) 1) (by mem_tac) (ms_step (1) (pp 1 2 1) (by mem_tac) (ms_zero (by combo_tac))))
      · exact ms_step (-1) (pp 0 (-m) (-m)) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 1 (m^2-2) 1) (by mem_tac) (ms_step (-1) (pp 1 2 1) (by mem_tac) (ms_zero (by combo_tac)))
  exact ⟨h0.trans h1, (h0.trans h1).trans h2⟩

/-- In `𝐝_2(Q_m, t)`, the coefficients satisfy `(m² - 4) ∣ c₁ - c₂ - c₀`. -/
lemma dvd_of_mem_d2_Qm {m : ℤ} {p : ℤ[X]}
    (hp : p ∈ alexLattice (companion (quiv3 m m (-2))) 2) :
    m ^ 2 - 4 ∣ (-1) * p.coeff 0 + 1 * p.coeff 1 + (-1) * p.coeff 2 := by
  rw [(fn_ex_9_5 m).2] at hp
  refine dvd_of_mem_span _ _ _ _ (fun g hg => ?_) hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp only [pp_coeff0, pp_coeff1, pp_coeff2] <;>
    norm_num

/-- **[FN, Ex 9.5]** The Alexander lattices `𝐝_2(Q_m, t)` are distinct for different positive integers
`m`. -/
theorem fn_ex_9_5_distinct {m m' : ℤ} (hm : 0 < m) (hm' : 0 < m')
    (h : alexLattice (companion (quiv3 m m (-2))) 2 = alexLattice (companion (quiv3 m' m' (-2))) 2) :
    m = m' := by
  have mem : ∀ k : ℤ, pp 0 (k^2-4) 0 ∈ alexLattice (companion (quiv3 k k (-2))) 2 := fun k => by
    rw [(fn_ex_9_5 k).2]; exact Submodule.subset_span (by simp)
  have d1 := dvd_of_mem_d2_Qm (h ▸ mem m)
  have d2 := dvd_of_mem_d2_Qm (h.symm ▸ mem m')
  simp only [pp_coeff0, pp_coeff1, pp_coeff2] at d1 d2
  norm_num at d1 d2
  rcases Int.natAbs_eq_natAbs_iff.1 (Int.natAbs_eq_of_dvd_dvd d2 d1) with e | e
  · have : (m - m') * (m + m') = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h1 | h1 <;> linarith
  · have hm2 : m ≤ 2 := by nlinarith
    have hm2' : m' ≤ 2 := by nlinarith
    interval_cases m <;> interval_cases m' <;> first | rfl | norm_num at e

/-! ### `Q_{m,δ}` ([FN, Ex 9.6]) -/

/-- **[FN, Ex 9.6]** `𝐝_2(Q_{m,δ}, t)` is the column `ℤ`-span of the `3 × 9` matrix, and of the
simplified `3 × 8` matrix (`eightCols`), displayed in [FN] (for all integers `m`, `δ`). -/
theorem fn_ex_9_6 (m δ : ℤ) :
    alexLattice (companion (quiv3 m 2 (δ - m))) 2 = Submodule.span ℤ {pp 1 (m^2-2) 1, pp 1 2 1,
      pp 1 ((δ-m)^2-2) 1, pp 0 (2*δ-m) (-m), pp 0 (δ*m-m^2+2) (-2), pp 0 (δ+m) (m-δ),
      pp 0 (m^3+4*δ-4*m) 0, pp 0 (8+2*δ*m-2*m^2) 0, pp 0 ((δ-m)^3+4*m) 0} ∧
    alexLattice (companion (quiv3 m 2 (δ - m))) 2 = Submodule.span ℤ {pp 1 2 1, pp 0 (2*δ-m) (-m),
      pp 0 (δ+m) (m-δ), pp 0 (δ*m-m^2+2) (-2), pp 0 (m^2-4) 0, pp 0 (δ^2) 0, pp 0 (4*δ) 0,
      pp 0 (2*δ*m) 0} := by
  have h0 := (fn_ex_9_2_lattices m 2 (δ - m)).2.1
  rw [fn_ex_9_2_d2_spans] at h0
  have h1 : Submodule.span ℤ {pp 1 (m^2-2) 1, pp 1 (2^2-2) 1, pp 1 ((δ-m)^2-2) 1,
      pp 0 (m+2*(δ-m)) (-m), pp 0 (2+m*(δ-m)) (-2), pp 0 ((δ-m)+m*2) (-(δ-m)),
      pp 0 (m^3+2*2*(δ-m)) 0, pp 0 (2^3+2*m*(δ-m)) 0, pp 0 ((δ-m)^3+2*m*2) 0} =
      Submodule.span ℤ ({pp 1 (m^2-2) 1, pp 1 2 1, pp 1 ((δ-m)^2-2) 1, pp 0 (2*δ-m) (-m),
        pp 0 (δ*m-m^2+2) (-2), pp 0 (δ+m) (m-δ), pp 0 (m^3+4*δ-4*m) 0, pp 0 (8+2*δ*m-2*m^2) 0,
        pp 0 ((δ-m)^3+4*m) 0} : Set ℤ[X]) := by
    apply span_eq_of
    · intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ms_step (1) (pp 1 (m^2-2) 1) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 1 2 1) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 1 ((δ-m)^2-2) 1) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (2*δ-m) (-m)) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (δ*m-m^2+2) (-2)) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (δ+m) (m-δ)) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (m^3+4*δ-4*m) 0) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (8+2*δ*m-2*m^2) 0) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 ((δ-m)^3+4*m) 0) (by mem_tac) (ms_zero (by combo_tac))
    · intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ms_step (1) (pp 1 (m^2-2) 1) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 1 (2^2-2) 1) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 1 ((δ-m)^2-2) 1) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (m+2*(δ-m)) (-m)) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (2+m*(δ-m)) (-2)) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 ((δ-m)+m*2) (-(δ-m))) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (m^3+2*2*(δ-m)) 0) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (2^3+2*m*(δ-m)) 0) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 ((δ-m)^3+2*m*2) 0) (by mem_tac) (ms_zero (by combo_tac))
  have h2 : Submodule.span ℤ ({pp 1 (m^2-2) 1, pp 1 2 1, pp 1 ((δ-m)^2-2) 1, pp 0 (2*δ-m) (-m),
        pp 0 (δ*m-m^2+2) (-2), pp 0 (δ+m) (m-δ), pp 0 (m^3+4*δ-4*m) 0, pp 0 (8+2*δ*m-2*m^2) 0,
        pp 0 ((δ-m)^3+4*m) 0} : Set ℤ[X]) = Submodule.span ℤ (eightCols m δ) := by
    apply span_eq_of
    · intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ms_step (1) (pp 1 2 1) (by mem_tac) (ms_step (1) (pp 0 (m^2-4) 0) (by mem_tac) (ms_zero (by combo_tac)))
      · exact ms_step (1) (pp 1 2 1) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 1 2 1) (by mem_tac) (ms_step (1) (pp 0 (δ^2) 0) (by mem_tac) (ms_step (-1) (pp 0 (2*δ*m) 0) (by mem_tac) (ms_step (1) (pp 0 (m^2-4) 0) (by mem_tac) (ms_zero (by combo_tac)))))
      · exact ms_step (1) (pp 0 (2*δ-m) (-m)) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (δ*m-m^2+2) (-2)) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (δ+m) (m-δ)) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (4*δ) 0) (by mem_tac) (ms_step (m) (pp 0 (m^2-4) 0) (by mem_tac) (ms_zero (by combo_tac)))
      · exact ms_step (1) (pp 0 (2*δ*m) 0) (by mem_tac) (ms_step (-2) (pp 0 (m^2-4) 0) (by mem_tac) (ms_zero (by combo_tac)))
      · exact ms_step (δ - 3*m) (pp 0 (δ^2) 0) (by mem_tac) (ms_step (3*δ - m) (pp 0 (m^2-4) 0) (by mem_tac) (ms_step (3) (pp 0 (4*δ) 0) (by mem_tac) (ms_zero (by combo_tac))))
    · intro g hg
      simp only [eightCols, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ms_step (1) (pp 1 2 1) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (2*δ-m) (-m)) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (δ+m) (m-δ)) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 0 (δ*m-m^2+2) (-2)) (by mem_tac) (ms_zero (by combo_tac))
      · exact ms_step (1) (pp 1 (m^2-2) 1) (by mem_tac) (ms_step (-1) (pp 1 2 1) (by mem_tac) (ms_zero (by combo_tac)))
      · exact ms_step (1) (pp 1 ((δ-m)^2-2) 1) (by mem_tac) (ms_step (1) (pp 1 (m^2-2) 1) (by mem_tac) (ms_step (-2) (pp 1 2 1) (by mem_tac) (ms_step (1) (pp 0 (8+2*δ*m-2*m^2) 0) (by mem_tac) (ms_zero (by combo_tac)))))
      · exact ms_step (1) (pp 0 (m^3+4*δ-4*m) 0) (by mem_tac) (ms_step (-m) (pp 1 (m^2-2) 1) (by mem_tac) (ms_step (m) (pp 1 2 1) (by mem_tac) (ms_zero (by combo_tac))))
      · exact ms_step (1) (pp 0 (8+2*δ*m-2*m^2) 0) (by mem_tac) (ms_step (2) (pp 1 (m^2-2) 1) (by mem_tac) (ms_step (-2) (pp 1 2 1) (by mem_tac) (ms_zero (by combo_tac))))
  exact ⟨h0.trans h1, (h0.trans h1).trans h2⟩

/-! #### The case `δ = 10` -/

lemma span_eight_0 : Submodule.span ℤ (eightCols 0 10) = Submodule.span ℤ hnfA := by
  apply span_eq_of
  · intro g hg
    simp only [eightCols, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ms_step (1) (pp 1 0 3) (by mem_tac) (ms_step (1) (pp 0 2 2) (by mem_tac) (ms_step (-1) (pp 0 0 4) (by mem_tac) (ms_zero (by combo_tac))))
    · exact ms_step (10) (pp 0 2 2) (by mem_tac) (ms_step (-5) (pp 0 0 4) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (5) (pp 0 2 2) (by mem_tac) (ms_step (-5) (pp 0 0 4) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (1) (pp 0 2 2) (by mem_tac) (ms_step (-1) (pp 0 0 4) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (-2) (pp 0 2 2) (by mem_tac) (ms_step (1) (pp 0 0 4) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (50) (pp 0 2 2) (by mem_tac) (ms_step (-25) (pp 0 0 4) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (20) (pp 0 2 2) (by mem_tac) (ms_step (-10) (pp 0 0 4) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_zero (by combo_tac)
  · intro g hg
    simp only [hnfA, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact ms_step (1) (pp 1 2 1) (by mem_tac) (ms_step (-1) (pp 0 (10*0-0^2+2) (-2)) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (-1) (pp 0 (10*0-0^2+2) (-2)) (by mem_tac) (ms_step (-1) (pp 0 (0^2-4) 0) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (-2) (pp 0 (10*0-0^2+2) (-2)) (by mem_tac) (ms_step (-1) (pp 0 (0^2-4) 0) (by mem_tac) (ms_zero (by combo_tac)))

lemma span_eight_1 : Submodule.span ℤ (eightCols 1 10) = Submodule.span ℤ hnfB := by
  apply span_eq_of
  · intro g hg
    simp only [eightCols, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ms_step (1) (pp 1 0 0) (by mem_tac) (ms_step (2) (pp 0 1 0) (by mem_tac) (ms_step (1) (pp 0 0 1) (by mem_tac) (ms_zero (by combo_tac))))
    · exact ms_step (19) (pp 0 1 0) (by mem_tac) (ms_step (-1) (pp 0 0 1) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (11) (pp 0 1 0) (by mem_tac) (ms_step (-9) (pp 0 0 1) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (11) (pp 0 1 0) (by mem_tac) (ms_step (-2) (pp 0 0 1) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (-3) (pp 0 1 0) (by mem_tac) (ms_zero (by combo_tac))
    · exact ms_step (100) (pp 0 1 0) (by mem_tac) (ms_zero (by combo_tac))
    · exact ms_step (40) (pp 0 1 0) (by mem_tac) (ms_zero (by combo_tac))
    · exact ms_step (20) (pp 0 1 0) (by mem_tac) (ms_zero (by combo_tac))
  · intro g hg
    simp only [hnfB, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact ms_step (1) (pp 1 2 1) (by mem_tac) (ms_step (17) (pp 0 (2*10-1) (-1)) (by mem_tac) (ms_step (2) (pp 0 (10+1) (1-10)) (by mem_tac) (ms_step (-17) (pp 0 (10*1-1^2+2) (-2)) (by mem_tac) (ms_step (-60) (pp 0 (1^2-4) 0) (by mem_tac) (ms_step (-17) (pp 0 (2*10*1) 0) (by mem_tac) (ms_zero (by combo_tac)))))))
    · exact ms_step (-9) (pp 0 (2*10-1) (-1)) (by mem_tac) (ms_step (-1) (pp 0 (10+1) (1-10)) (by mem_tac) (ms_step (9) (pp 0 (10*1-1^2+2) (-2)) (by mem_tac) (ms_step (32) (pp 0 (1^2-4) 0) (by mem_tac) (ms_step (9) (pp 0 (2*10*1) 0) (by mem_tac) (ms_zero (by combo_tac))))))
    · exact ms_step (1) (pp 0 (2*10-1) (-1)) (by mem_tac) (ms_step (-1) (pp 0 (10*1-1^2+2) (-2)) (by mem_tac) (ms_step (-4) (pp 0 (1^2-4) 0) (by mem_tac) (ms_step (-1) (pp 0 (2*10*1) 0) (by mem_tac) (ms_zero (by combo_tac)))))

lemma span_eight_2 : Submodule.span ℤ (eightCols 2 10) = Submodule.span ℤ hnfC := by
  apply span_eq_of
  · intro g hg
    simp only [eightCols, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ms_step (1) (pp 1 0 19) (by mem_tac) (ms_step (1) (pp 0 2 2) (by mem_tac) (ms_step (-1) (pp 0 0 20) (by mem_tac) (ms_zero (by combo_tac))))
    · exact ms_step (9) (pp 0 2 2) (by mem_tac) (ms_step (-1) (pp 0 0 20) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (6) (pp 0 2 2) (by mem_tac) (ms_step (-1) (pp 0 0 20) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (9) (pp 0 2 2) (by mem_tac) (ms_step (-1) (pp 0 0 20) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_zero (by combo_tac)
    · exact ms_step (50) (pp 0 2 2) (by mem_tac) (ms_step (-5) (pp 0 0 20) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (20) (pp 0 2 2) (by mem_tac) (ms_step (-2) (pp 0 0 20) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (20) (pp 0 2 2) (by mem_tac) (ms_step (-2) (pp 0 0 20) (by mem_tac) (ms_zero (by combo_tac)))
  · intro g hg
    simp only [hnfC, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact ms_step (1) (pp 1 2 1) (by mem_tac) (ms_step (-1) (pp 0 (2*10-2) (-2)) (by mem_tac) (ms_step (-2) (pp 0 (10+2) (2-10)) (by mem_tac) (ms_step (1) (pp 0 (4*10) 0) (by mem_tac) (ms_zero (by combo_tac)))))
    · exact ms_step (-1) (pp 0 (2*10-2) (-2)) (by mem_tac) (ms_step (-1) (pp 0 (10^2) 0) (by mem_tac) (ms_step (3) (pp 0 (4*10) 0) (by mem_tac) (ms_zero (by combo_tac))))
    · exact ms_step (-2) (pp 0 (2*10-2) (-2)) (by mem_tac) (ms_step (-2) (pp 0 (10+2) (2-10)) (by mem_tac) (ms_step (-1) (pp 0 (10^2) 0) (by mem_tac) (ms_step (4) (pp 0 (4*10) 0) (by mem_tac) (ms_zero (by combo_tac)))))

lemma span_eight_3 : Submodule.span ℤ (eightCols 3 10) = Submodule.span ℤ hnfD := by
  apply span_eq_of
  · intro g hg
    simp only [eightCols, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ms_step (1) (pp 1 0 4) (by mem_tac) (ms_step (2) (pp 0 1 1) (by mem_tac) (ms_step (-1) (pp 0 0 5) (by mem_tac) (ms_zero (by combo_tac))))
    · exact ms_step (17) (pp 0 1 1) (by mem_tac) (ms_step (-4) (pp 0 0 5) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (13) (pp 0 1 1) (by mem_tac) (ms_step (-4) (pp 0 0 5) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (23) (pp 0 1 1) (by mem_tac) (ms_step (-5) (pp 0 0 5) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (5) (pp 0 1 1) (by mem_tac) (ms_step (-1) (pp 0 0 5) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (100) (pp 0 1 1) (by mem_tac) (ms_step (-20) (pp 0 0 5) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (40) (pp 0 1 1) (by mem_tac) (ms_step (-8) (pp 0 0 5) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (60) (pp 0 1 1) (by mem_tac) (ms_step (-12) (pp 0 0 5) (by mem_tac) (ms_zero (by combo_tac)))
  · intro g hg
    simp only [hnfD, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact ms_step (1) (pp 1 2 1) (by mem_tac) (ms_step (2) (pp 0 (2*10-3) (-3)) (by mem_tac) (ms_step (-1) (pp 0 (10+3) (3-10)) (by mem_tac) (ms_step (-1) (pp 0 (10*3-3^2+2) (-2)) (by mem_tac) (ms_zero (by combo_tac)))))
    · exact ms_step (-1) (pp 0 (2*10-3) (-3)) (by mem_tac) (ms_step (1) (pp 0 (10*3-3^2+2) (-2)) (by mem_tac) (ms_step (-1) (pp 0 (3^2-4) 0) (by mem_tac) (ms_zero (by combo_tac))))
    · exact ms_step (-1) (pp 0 (10+3) (3-10)) (by mem_tac) (ms_step (1) (pp 0 (10*3-3^2+2) (-2)) (by mem_tac) (ms_step (-2) (pp 0 (3^2-4) 0) (by mem_tac) (ms_zero (by combo_tac))))

lemma span_eight_4 : Submodule.span ℤ (eightCols 4 10) = Submodule.span ℤ hnfA := by
  apply span_eq_of
  · intro g hg
    simp only [eightCols, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ms_step (1) (pp 1 0 3) (by mem_tac) (ms_step (1) (pp 0 2 2) (by mem_tac) (ms_step (-1) (pp 0 0 4) (by mem_tac) (ms_zero (by combo_tac))))
    · exact ms_step (8) (pp 0 2 2) (by mem_tac) (ms_step (-5) (pp 0 0 4) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (7) (pp 0 2 2) (by mem_tac) (ms_step (-5) (pp 0 0 4) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (13) (pp 0 2 2) (by mem_tac) (ms_step (-7) (pp 0 0 4) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (6) (pp 0 2 2) (by mem_tac) (ms_step (-3) (pp 0 0 4) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (50) (pp 0 2 2) (by mem_tac) (ms_step (-25) (pp 0 0 4) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (20) (pp 0 2 2) (by mem_tac) (ms_step (-10) (pp 0 0 4) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (40) (pp 0 2 2) (by mem_tac) (ms_step (-20) (pp 0 0 4) (by mem_tac) (ms_zero (by combo_tac)))
  · intro g hg
    simp only [hnfA, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact ms_step (1) (pp 1 2 1) (by mem_tac) (ms_step (-1) (pp 0 (10*4-4^2+2) (-2)) (by mem_tac) (ms_step (2) (pp 0 (4^2-4) 0) (by mem_tac) (ms_zero (by combo_tac))))
    · exact ms_step (-1) (pp 0 (10+4) (4-10)) (by mem_tac) (ms_step (2) (pp 0 (10*4-4^2+2) (-2)) (by mem_tac) (ms_step (-3) (pp 0 (4^2-4) 0) (by mem_tac) (ms_zero (by combo_tac))))
    · exact ms_step (-1) (pp 0 (10+4) (4-10)) (by mem_tac) (ms_step (1) (pp 0 (10*4-4^2+2) (-2)) (by mem_tac) (ms_step (-1) (pp 0 (4^2-4) 0) (by mem_tac) (ms_zero (by combo_tac))))

lemma span_eight_5 : Submodule.span ℤ (eightCols 5 10) = Submodule.span ℤ hnfB := by
  apply span_eq_of
  · intro g hg
    simp only [eightCols, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ms_step (1) (pp 1 0 0) (by mem_tac) (ms_step (2) (pp 0 1 0) (by mem_tac) (ms_step (1) (pp 0 0 1) (by mem_tac) (ms_zero (by combo_tac))))
    · exact ms_step (15) (pp 0 1 0) (by mem_tac) (ms_step (-5) (pp 0 0 1) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (15) (pp 0 1 0) (by mem_tac) (ms_step (-5) (pp 0 0 1) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (27) (pp 0 1 0) (by mem_tac) (ms_step (-2) (pp 0 0 1) (by mem_tac) (ms_zero (by combo_tac)))
    · exact ms_step (21) (pp 0 1 0) (by mem_tac) (ms_zero (by combo_tac))
    · exact ms_step (100) (pp 0 1 0) (by mem_tac) (ms_zero (by combo_tac))
    · exact ms_step (40) (pp 0 1 0) (by mem_tac) (ms_zero (by combo_tac))
    · exact ms_step (100) (pp 0 1 0) (by mem_tac) (ms_zero (by combo_tac))
  · intro g hg
    simp only [hnfB, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact ms_step (1) (pp 1 2 1) (by mem_tac) (ms_step (47) (pp 0 (2*10-5) (-5)) (by mem_tac) (ms_step (-117) (pp 0 (10*5-5^2+2) (-2)) (by mem_tac) (ms_step (232) (pp 0 (5^2-4) 0) (by mem_tac) (ms_step (-39) (pp 0 (10^2) 0) (by mem_tac) (ms_step (37) (pp 0 (4*10) 0) (by mem_tac) (ms_zero (by combo_tac)))))))
    · exact ms_step (-24) (pp 0 (2*10-5) (-5)) (by mem_tac) (ms_step (60) (pp 0 (10*5-5^2+2) (-2)) (by mem_tac) (ms_step (-119) (pp 0 (5^2-4) 0) (by mem_tac) (ms_step (20) (pp 0 (10^2) 0) (by mem_tac) (ms_step (-19) (pp 0 (4*10) 0) (by mem_tac) (ms_zero (by combo_tac))))))
    · exact ms_step (1) (pp 0 (2*10-5) (-5)) (by mem_tac) (ms_step (-3) (pp 0 (10*5-5^2+2) (-2)) (by mem_tac) (ms_step (6) (pp 0 (5^2-4) 0) (by mem_tac) (ms_step (-1) (pp 0 (10^2) 0) (by mem_tac) (ms_step (1) (pp 0 (4*10) 0) (by mem_tac) (ms_zero (by combo_tac))))))


/-- The class of `m ∈ {0, …, 5}`: `{0, 4}`, `{1, 5}`, `{2}`, `{3}`. -/
def cls10 : ℕ → Fin 4
  | 0 => 0 | 4 => 0 | 1 => 1 | 5 => 1 | 2 => 2 | _ => 3

/-- The Hermite normal form attached to a class. -/
def hnfOf : Fin 4 → Set ℤ[X]
  | 0 => hnfA | 1 => hnfB | 2 => hnfC | 3 => hnfD

lemma d2_10_eq (m : ℕ) (hm : m ≤ 5) :
    alexLattice (companion (quiv3 (m : ℤ) 2 (10 - m))) 2 = Submodule.span ℤ (hnfOf (cls10 m)) := by
  rw [(fn_ex_9_6 m 10).2]
  change Submodule.span ℤ (eightCols (m : ℤ) 10) = _
  interval_cases m
  · exact span_eight_0
  · exact span_eight_1
  · exact span_eight_2
  · exact span_eight_3
  · exact span_eight_4
  · exact span_eight_5

lemma hnf_dvd (S : Set ℤ[X]) (N a b c : ℤ) (hS : ∀ g ∈ S, N ∣ a * g.coeff 0 + b * g.coeff 1 + c * g.coeff 2)
    (p : ℤ[X]) (hp : ¬ N ∣ a * p.coeff 0 + b * p.coeff 1 + c * p.coeff 2) :
    p ∉ Submodule.span ℤ S := fun h => hp (dvd_of_mem_span N a b c hS h)

lemma hnfA_dvd : ∀ g ∈ hnfA, (4 : ℤ) ∣ (-3) * g.coeff 0 + (-1) * g.coeff 1 + 1 * g.coeff 2 := by
  intro g hg
  simp only [hnfA, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl <;> simp only [pp_coeff0, pp_coeff1, pp_coeff2] <;> norm_num

lemma hnfC_dvd : ∀ g ∈ hnfC, (20 : ℤ) ∣ (-19) * g.coeff 0 + (-1) * g.coeff 1 + 1 * g.coeff 2 := by
  intro g hg
  simp only [hnfC, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl <;> simp only [pp_coeff0, pp_coeff1, pp_coeff2] <;> norm_num

lemma hnfD_dvd : ∀ g ∈ hnfD, (5 : ℤ) ∣ (-4) * g.coeff 0 + (-1) * g.coeff 1 + 1 * g.coeff 2 := by
  intro g hg
  simp only [hnfD, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl <;> simp only [pp_coeff0, pp_coeff1, pp_coeff2] <;> norm_num

lemma sep {S T : Set ℤ[X]} {t : ℤ[X]} (h : Submodule.span ℤ S = Submodule.span ℤ T)
    (hp : t ∈ Submodule.span ℤ S) (hn : t ∉ Submodule.span ℤ T) : False := hn (h ▸ hp)

lemma hnf_inj {i j : Fin 4} (h : Submodule.span ℤ (hnfOf i) = Submodule.span ℤ (hnfOf j)) :
    i = j := by
  have p1B : pp 0 0 1 ∈ Submodule.span ℤ hnfB := Submodule.subset_span (by mem_tac)
  have p4A : pp 0 0 4 ∈ Submodule.span ℤ hnfA := Submodule.subset_span (by mem_tac)
  have p5D : pp 0 0 5 ∈ Submodule.span ℤ hnfD := Submodule.subset_span (by mem_tac)
  have n1A := hnf_dvd _ _ _ _ _ hnfA_dvd (pp 0 0 1) (by simp only [pp_coeff0, pp_coeff1, pp_coeff2]; norm_num)
  have n1C := hnf_dvd _ _ _ _ _ hnfC_dvd (pp 0 0 1) (by simp only [pp_coeff0, pp_coeff1, pp_coeff2]; norm_num)
  have n1D := hnf_dvd _ _ _ _ _ hnfD_dvd (pp 0 0 1) (by simp only [pp_coeff0, pp_coeff1, pp_coeff2]; norm_num)
  have n4C := hnf_dvd _ _ _ _ _ hnfC_dvd (pp 0 0 4) (by simp only [pp_coeff0, pp_coeff1, pp_coeff2]; norm_num)
  have n4D := hnf_dvd _ _ _ _ _ hnfD_dvd (pp 0 0 4) (by simp only [pp_coeff0, pp_coeff1, pp_coeff2]; norm_num)
  have n5C := hnf_dvd _ _ _ _ _ hnfC_dvd (pp 0 0 5) (by simp only [pp_coeff0, pp_coeff1, pp_coeff2]; norm_num)
  fin_cases i <;> fin_cases j <;> simp only [hnfOf] at h <;>
    first
    | rfl
    | exact (sep h p1B n1A).elim | exact (sep h.symm p1B n1A).elim
    | exact (sep h p4A n4C).elim | exact (sep h.symm p4A n4C).elim
    | exact (sep h p4A n4D).elim | exact (sep h.symm p4A n4D).elim
    | exact (sep h p1B n1C).elim | exact (sep h.symm p1B n1C).elim
    | exact (sep h p1B n1D).elim | exact (sep h.symm p1B n1D).elim
    | exact (sep h p5D n5C).elim | exact (sep h.symm p5D n5C).elim

/-- **[FN, Ex 9.6]** For `δ = 10` and `m, m' ∈ {0, …, 5}`, the only coincidences between the Alexander
lattices `𝐝_2(Q_{m,10}, t)` are `𝐝_2(Q_{0,10}, t) = 𝐝_2(Q_{4,10}, t)` and
`𝐝_2(Q_{1,10}, t) = 𝐝_2(Q_{5,10}, t)`. -/
theorem fn_ex_9_6_delta_10 (m m' : ℕ) (hm : m ≤ 5) (hm' : m' ≤ 5) :
    alexLattice (companion (quiv3 (m : ℤ) 2 (10 - m))) 2 =
        alexLattice (companion (quiv3 (m' : ℤ) 2 (10 - m'))) 2 ↔
      m = m' ∨ (m = 0 ∧ m' = 4) ∨ (m = 4 ∧ m' = 0) ∨ (m = 1 ∧ m' = 5) ∨ (m = 5 ∧ m' = 1) := by
  rw [d2_10_eq m hm, d2_10_eq m' hm']
  constructor
  · intro h
    have key := hnf_inj h
    interval_cases m <;> interval_cases m' <;> simp_all [cls10]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl

/-- **[FN, Ex 9.6]** (with [FN, Obs 19.15, Def 19.16]) The coinciding pairs are distinguished by their
multisets of gcd's: `𝐝(U_{Q_{0,10}}) ≠ 𝐝(U_{Q_{4,10}})` and `𝐝(U_{Q_{1,10}}) ≠ 𝐝(U_{Q_{5,10}})`. -/
theorem fn_ex_9_6_gcd :
    dMulti (companion (quiv3 0 2 (10 - 0))) ≠ dMulti (companion (quiv3 4 2 (10 - 4))) ∧
      dMulti (companion (quiv3 1 2 (10 - 1))) ≠ dMulti (companion (quiv3 5 2 (10 - 5))) := by
  constructor <;> decide

end QuiverMutation.COQ3
