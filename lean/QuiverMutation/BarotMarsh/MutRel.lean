import QuiverMutation.BarotMarsh.Key
import QuiverMutation.FiniteType.BGZExc

/-!
# Barot–Marsh: the elements `t_i` satisfy (R1), (R2) of `W(μ_k B)` ([BM, Lemma 5.1, Prop. 5.2])

For `B` skew-symmetric and 2-finite, `k` a vertex and `x` satisfying the relations of `W(B)`, set
`t_i = x_k x_i x_k` if there is an arrow `i → k` (`b_ik > 0`), `t_i = x_i` otherwise (`tGen`). Here:
* entries of `μ_k B` (`mut_row`, `mut_col`, `mut_entry`);
* `IsRep.conj`, `cycleWord_conj`, `cycleWord_congr`;
* (R1) `tGen_sq`, (R2) `tGen_r2` ([BM, Lemma 5.1] and cases (a), (b) of [BM, Prop. 5.2]).
-/

namespace QuiverMutation

namespace BarotMarsh

open FiniteType

variable {n : ℕ}

/-! ### Entries of a mutation -/

lemma mut_row (B : Mat n) (k j : Fin n) : mutate k B k j = -B k j := by simp [mutate]

lemma mut_col (B : Mat n) (i k : Fin n) : mutate k B i k = -B i k := by simp [mutate]

lemma mut_entry (B : Mat n) {k i j : Fin n} (hi : i ≠ k) (hj : j ≠ k) :
    mutate k B i j = B i j + pos (B i k) * pos (B k j) - pos (-B i k) * pos (-B k j) := by
  simp [mutate, hi, hj]

/-- `mB` of the mutated matrix in the row of `k`. -/
lemma mB_mut_k (B : Mat n) (k j : Fin n) : mB (mutate k B) k j = mB B k j := by
  unfold mB; rw [mut_row]; simp [abs_neg]

lemma diag_zero {B : Mat n} (hB : IsSkew B) (i : Fin n) : B i i = 0 := by have := hB i i; omega

/-! ### Conjugation and congruence of cycle words -/

section Conj

variable {G : Type*} [Group G]

lemma cycleWord_congr {x y : Fin n → G} {ℓ : ℕ} {w : Fin ℓ → Fin n} (h : ∀ i, x (w i) = y (w i)) :
    cycleWord x w = cycleWord y w := by
  unfold cycleWord
  congr 1
  · congr 1; apply List.map_congr_left; intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha; exact h i
  · congr 1; apply List.map_congr_left; intro a ha
    have : a ∈ List.ofFn w := List.mem_of_mem_tail (List.mem_of_mem_dropLast (List.mem_reverse.1 ha))
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 this; exact h i

lemma list_prod_conj (c : G) (L : List G) : (L.map fun a => c * a * c⁻¹).prod = c * L.prod * c⁻¹ := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.prod_cons, ih]; group

lemma cycleWord_conj (x : Fin n → G) (c : G) {ℓ : ℕ} (w : Fin ℓ → Fin n) :
    cycleWord (fun i => c * x i * c⁻¹) w = c * cycleWord x w * c⁻¹ := by
  unfold cycleWord
  have e : ∀ L : List (Fin n), (L.map fun i => c * x i * c⁻¹).prod = c * (L.map x).prod * c⁻¹ := by
    intro L
    rw [← list_prod_conj, List.map_map]; rfl
  rw [e, e]; group

lemma IsRep.conj {B : Mat n} {x : Fin n → G} (h : IsRep B x) (c : G) : IsRep B (fun i => c * x i * c⁻¹) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, fun ℓ w hw => ?_⟩
  · have := h.r1 i
    calc c * x i * c⁻¹ * (c * x i * c⁻¹) = c * (x i * x i) * c⁻¹ := by group
      _ = 1 := by rw [this]; group
  · have e : c * x i * c⁻¹ * (c * x j * c⁻¹) = c * (x i * x j) * c⁻¹ := by group
    rw [e, conj_pow, h.r2 i j hij]; group
  · rw [cycleWord_conj, conj_pow, h.r3 ℓ w hw]; group

/-- For involutions, `(ab)^m = 1` iff `(ba)^m = 1`. -/
lemma pow_swap {a b : G} (ha : a * a = 1) (hb : b * b = 1) {m : ℕ} (h : (a * b) ^ m = 1) :
    (b * a) ^ m = 1 := by
  have e : b * a = (a * b)⁻¹ := by rw [_root_.mul_inv_rev, inv_of_sq ha, inv_of_sq hb]
  rw [e, inv_pow, h, inv_one]

end Conj

/-! ### The elements `t_i` -/

section T

variable {G : Type*} [Group G]

/-- `t_i` [BM, §5]: `x_k x_i x_k` if there is an arrow `i → k` in `B`, `x_i` otherwise. -/
def tGen (B : Mat n) (k : Fin n) (x : Fin n → G) (i : Fin n) : G :=
  if 0 < B i k then x k * x i * x k else x i

variable {B : Mat n} {k : Fin n} {x : Fin n → G}

lemma tGen_pos {i : Fin n} (h : 0 < B i k) : tGen B k x i = x k * x i * x k := if_pos h

lemma tGen_nonpos {i : Fin n} (h : ¬ 0 < B i k) : tGen B k x i = x i := if_neg h

lemma tGen_k (hB : IsSkew B) : tGen B k x k = x k := tGen_nonpos (by rw [diag_zero hB]; exact lt_irrefl 0)

variable (hB : IsSkew B) (h2 : TwoFinite B) (hx : IsRep B x)
include hB hx

omit hB in
/-- Generators not joined commute. -/
lemma IsRep.comm {i j : Fin n} (h : B i j = 0) : x i * x j = x j * x i :=
  comm_of_nonadj hx.r1 hx.r2 h

omit hB in
lemma IsRep.braid {i j : Fin n} (hij : i ≠ j) (h : |B i j| = 1) : x i * x j * x i = x j * x i * x j :=
  braid_of_adj hx.r1 hx.r2 hij h

omit hB in
lemma IsRep.conj_self {i j : Fin n} (h : x i * x j = x j * x i) : x i * x j * x i = x j := by
  rw [h, mul_assoc, hx.r1, mul_one]

lemma tGen_eq_conj_of_nonadj {i : Fin n} (h : B i k = 0) : tGen B k x i = x k * x i * x k := by
  rw [tGen_nonpos (by rw [h]; exact lt_irrefl 0)]
  exact (hx.conj_self (hx.comm (by rw [hB, h, neg_zero]))).symm

omit hB in
/-- (R1) for the `t_i`. -/
lemma tGen_sq (i : Fin n) : tGen B k x i * tGen B k x i = 1 := by
  unfold tGen
  split_ifs
  · calc x k * x i * x k * (x k * x i * x k) = x k * x i * (x k * x k) * x i * x k := by group
      _ = 1 := by rw [hx.r1, mul_one, mul_assoc (x k), hx.r1, mul_one, hx.r1]
  · exact hx.r1 i

include h2

omit h2 in
/-- (R2) for pairs `k, j` ([BM, Lemma 5.1 (a)]). -/
lemma tGen_r2_k {j : Fin n} (hj : k ≠ j) : (tGen B k x k * tGen B k x j) ^ mB (mutate k B) k j = 1 := by
  rw [tGen_k hB, mB_mut_k]
  by_cases hjk : 0 < B j k
  · rw [tGen_pos hjk]
    have e : x k * (x k * x j * x k) = x j * x k := by rw [← mul_assoc, ← mul_assoc, hx.r1, one_mul]
    rw [e]
    exact pow_swap (hx.r1 k) (hx.r1 j) (hx.r2 k j hj)
  · rw [tGen_nonpos hjk]; exact hx.r2 k j hj

/-- (R2) for `i, j ≠ k` with `t_j = x_j` ([BM, Lemma 5.1 (b)], Prop. 5.2 cases (a)(ii), (b)). -/
lemma tGen_r2_core {i j : Fin n} (hi : i ≠ k) (hj : j ≠ k) (hij : i ≠ j) (hjk : ¬ 0 < B j k) :
    (tGen B k x i * tGen B k x j) ^ mB (mutate k B) i j = 1 := by
  rw [tGen_nonpos hjk]
  have hb := h2.abs_le
  have hb' := (h2.mutate k).abs_le
  have hBij := mut_entry B hi hj
  by_cases hik : 0 < B i k
  · rw [tGen_pos hik]
    have hik1 : B i k = 1 := by have := hb i k; rw [abs_le] at this; omega
    rcases abs_le_one_cases (hb j k) with hjk' | hjk' | hjk'
    · -- `i → k → j`
      have hkj : B k j = 1 := by rw [hB, hjk']; norm_num
      have hBij' : mutate k B i j = B i j + 1 := by rw [hBij, hik1, hkj]; simp [pos]
      rcases abs_le_one_cases (hb i j) with e | e | e
      · -- the oriented triangle `i → k → j → i`: `B'_ij = 0`, use its cycle relation
        have hm : mB (mutate k B) i j = 2 := by unfold mB; rw [hBij', e]; simp
        rw [hm]
        have hji : B j i = 1 := by rw [hB, e]; norm_num
        have hcyc : IsCycle1 B ![i, k, j] := by
          refine ⟨tri_chordless hi (Ne.symm hj) hij (by rw [hik1]; norm_num) (by rw [hkj]; norm_num)
            (by rw [hji]; norm_num), fun a => ?_⟩
          fin_cases a <;> simp [finRotate_apply, hik1, hkj, hji]
        have hr := hx.r3 3 ![i, k, j] hcyc
        have hw : cycleWord x ![i, k, j] = x i * x k * x j * x k := by
          simp [cycleWord, List.ofFn_succ, mul_assoc]
        rw [hw] at hr
        have e2 : x k * x i * x k * x j = x k * (x i * x k * x j * x k) * (x k)⁻¹ := by
          rw [inv_of_sq (hx.r1 k)]
          calc x k * x i * x k * x j = x k * x i * x k * x j * (x k * x k) := by rw [hx.r1, mul_one]
            _ = _ := by group
        rw [e2, conj_pow, hr]; group
      · -- `B'_ij = 1`: `t_i t_j` is conjugate to `x_k x_j`
        have hm : mB (mutate k B) i j = 3 := by unfold mB; rw [hBij', e]; simp
        rw [hm]
        have hbr := hx.braid (Ne.symm hi) (show |B k i| = 1 by rw [hB, hik1]; norm_num)
        have hc := hx.comm e
        have e2 : x k * x i * x k * x j = x i * (x k * x j) * (x i)⁻¹ := by
          rw [hbr, inv_of_sq (hx.r1 i), mul_assoc (x i * x k) (x i) (x j), hc]; group
        have hkj3 : (x k * x j) ^ 3 = 1 := by
          have := hx.r2 k j (Ne.symm hj)
          rwa [mB, if_neg (by rw [hkj]; norm_num), if_pos (by rw [hkj]; norm_num)] at this
        rw [e2, conj_pow, hkj3]; group
      · exfalso
        have := hb' i j; rw [hBij', e, abs_le] at this; omega
    · -- `j` not joined to `k`: `t_i t_j` is conjugate to `x_i x_j`, same entry
      have hkj : B k j = 0 := by rw [hB, hjk']; norm_num
      have hsame : mutate k B i j = B i j := by rw [hBij, hkj]; simp [pos]
      have hc := hx.comm hkj
      have e2 : x k * x i * x k * x j = x k * (x i * x j) * (x k)⁻¹ := by
        rw [inv_of_sq (hx.r1 k), mul_assoc (x k * x i), hc]; group
      rw [e2, conj_pow, mB, hsame, ← mB, hx.r2 i j hij]; group
    · omega
  · -- `t_i = x_i`: the entry is unchanged
    rw [tGen_nonpos hik]
    have hsame : mutate k B i j = B i j := by
      apply mutate_apply_of_same hB hi hj
      left; constructor
      · rw [hB]; omega
      · rw [hB]; omega
    rw [mB, hsame, ← mB]; exact hx.r2 i j hij

/-- (R2) for the `t_i` with respect to `μ_k B`. -/
lemma tGen_r2 {i j : Fin n} (hij : i ≠ j) : (tGen B k x i * tGen B k x j) ^ mB (mutate k B) i j = 1 := by
  have hs := tGen_sq hx (k := k)
  have hB' : IsSkew (mutate k B) := mutate_isSkew hB
  by_cases hi : i = k
  · subst hi; exact tGen_r2_k hB hx hij
  by_cases hj : j = k
  · subst hj
    rw [mB_symm hB']
    exact pow_swap (hs _) (hs _) (tGen_r2_k hB hx (Ne.symm hij))
  by_cases hjk : 0 < B j k
  · by_cases hik : 0 < B i k
    · -- both arrows into `k`: conjugate by `x_k`, same entry
      rw [tGen_pos hik, tGen_pos hjk]
      have hsame : mutate k B i j = B i j := by
        apply mutate_apply_of_same hB hi hj
        right; constructor
        · rw [hB]; omega
        · rw [hB]; omega
      have e2 : x k * x i * x k * (x k * x j * x k) = x k * (x i * x j) * (x k)⁻¹ := by
        rw [inv_of_sq (hx.r1 k)]
        calc x k * x i * x k * (x k * x j * x k) = x k * x i * (x k * x k) * x j * x k := by group
          _ = _ := by rw [hx.r1]; group
      rw [e2, conj_pow, mB, hsame, ← mB, hx.r2 i j hij]; group
    · rw [mB_symm hB']
      exact pow_swap (hs _) (hs _) (tGen_r2_core hB h2 hx hj hi (Ne.symm hij) hik)
  · exact tGen_r2_core hB h2 hx hi hj hij hjk

end T

end BarotMarsh

end QuiverMutation
