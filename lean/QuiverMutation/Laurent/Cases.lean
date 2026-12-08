import QuiverMutation.Laurent.Local

/-!
# The three-step lemma: explicit computation (Laurent phenomenon, part 5)

For a seed `s` with skew `B` and an integer left inverse, and `i ≠ j`, we compute
`u = x_j(t₂)` and `v = x_i(t₃)` (`lu`, `lv`) as elements `U, V` of `DZ = ℤ[x^{±1}, y^{±1}]`, and
show that the evaluation `ev` (which has kernel `(P_i)`) does not kill them:

* `b = b_ij > 0` (`case_pos`): `u = (N₊ + N₋ z^b)/x_j` and
  `v = mono'·x_i + K₋ N₋ z^{b−1} G / x_j` with `G = Σ_{k<b} u^k w^{b−1−k}`, `w = N₊/x_j`, using the
  exponent identity `key_exp`; `ev(u)` is a monomial, `ev(v)` is a monomial (`b ≥ 2`) or a sum of
  two monomials with `x_i`-exponents `1` and `0` (`b = 1`);
* `b = 0` (`case_zero`): `u = P_j / x_j`, `v = x_i`, and `ev(P_j) ≠ 0` because `λ_i(b̃_j) = 0`;
* `b < 0`: the symmetry `(B, C) ↦ (−B, −C)` (`negSeed`), which does not change any exchange
  binomial.

The result is the three-step lemma `local_lemma`: `subI s i (Dsub) ∩ subF s i j (Dsub) ⊆ Dsub`,
i.e. a Laurent polynomial in the clusters of both `t₁` and `t₃` is a Laurent polynomial in the
cluster of `t₀` [FZ I, Lemma 3.3 and end of proof of Thm 3.2].

[FZ I] S. Fomin, A. Zelevinsky, *Cluster algebras I*, arXiv:math/0104151, §3.
-/

namespace QuiverMutation.Laurent

open QuiverMutation QuiverMutation.FK AddMonoidAlgebra

variable {n : ℕ}

lemma algebraMap_exchPoly (s : Seed n) (k : Fin n) :
    algebraMap (LPoly n) (Amb n) (exchPoly s.B s.C k) =
      mon (posL (col s k)) + mon (posL (-col s k)) := by
  rw [← iD_PZ_col, PZ, map_add, iD_tz, iD_tz]

@[simp] lemma col_fst (s : Seed n) (k r : Fin n) : (col s k).1 r = s.B r k := rfl
@[simp] lemma col_snd (s : Seed n) (k r : Fin n) : (col s k).2 r = s.C r k := rfl
@[simp] lemma posL_fst (e : LExp n) (r : Fin n) : (posL e).1 r = pos (e.1 r) := rfl
@[simp] lemma posL_snd (e : LExp n) (r : Fin n) : (posL e).2 r = pos (e.2 r) := rfl
lemma offK_fst (k : Fin n) (e : LExp n) (r : Fin n) :
    (offK k e).1 r = if r = k then 0 else e.1 r := by
  split_ifs with h
  · subst h; exact offK_fst_self r e
  · exact offK_fst_ne h e
lemma dx_fst (k r : Fin n) : (dx k).1 r = if r = k then 1 else 0 := by
  simp [dx, Pi.single_apply]
@[simp] lemma dx_snd (k : Fin n) : (dx k).2 = 0 := rfl

lemma pos_neg_sub (a : ℤ) : pos (-a) = pos a - a := by unfold pos; omega

lemma mutB (k : Fin n) (s : Seed n) (r t : Fin n) : (s.mutate k).B r t =
    if r = k ∨ t = k then -s.B r t
    else s.B r t + pos (s.B r k) * pos (s.B k t) - pos (-s.B r k) * pos (-s.B k t) := rfl

lemma mutC (k : Fin n) (s : Seed n) (r t : Fin n) : (s.mutate k).C r t =
    if t = k then -s.C r t
    else s.C r t + pos (s.C r k) * pos (s.B k t) - pos (-s.C r k) * pos (-s.B k t) := rfl

section General

variable {s : Seed n} {i j : Fin n} (hs : IsSkew s.B) (hij : i ≠ j)
include hs hij

/-- `u = (x^{p₊'} z^{[−b]₊} + x^{p₋'} z^{[b]₊}) / x_j`. -/
lemma lu_eq : lu s i j = (mon (offK i (posL (col (s.mutate i) j))) * lz s i ^ pos (-s.B i j) +
    mon (offK i (posL (-col (s.mutate i) j))) * lz s i ^ pos (s.B i j)) / xinit j := by
  unfold lu
  rw [lz, zk, map_div₀, subI_xinit_ne s (diag0 hs i) (Ne.symm hij), algebraMap_exchPoly, map_add,
    subI_mon s (diag0 hs i), subI_mon s (diag0 hs i)]
  simp [mutB]

/-- `v = (x^{q₊'} u^{[−b]₊} + x^{q₋'} u^{[b]₊}) / z`. -/
lemma lv_eq : lv s i j = (mon (offK j (posL (col ((s.mutate i).mutate j) i))) *
      lu s i j ^ pos (-s.B i j) +
    mon (offK j (posL (-col ((s.mutate i).mutate j) i))) * lu s i j ^ pos (s.B i j)) / lz s i := by
  have hji : s.B j i = -s.B i j := hs i j
  have h2 : ∀ (e : LExp n), e = posL (col ((s.mutate i).mutate j) i) ∨
      e = posL (-col ((s.mutate i).mutate j) i) → (offK j e).1 i = 0 := by
    rintro e (rfl | rfl) <;> rw [offK_fst_ne hij] <;> simp [diag2 hs i, pos]
  unfold lv
  rw [lz, zk, map_div₀, map_div₀, subI_xinit_ne (s.mutate i) (diag1 hs j) hij,
    subI_xinit_self s (diag0 hs i), algebraMap_exchPoly, map_add, map_add,
    subI_mon (s.mutate i) (diag1 hs j), subI_mon (s.mutate i) (diag1 hs j), map_mul, map_mul,
    map_zpow₀, map_zpow₀, subI_mon_of_eq_zero s (diag0 hs i) (h2 _ (Or.inl rfl)),
    subI_mon_of_eq_zero s (diag0 hs i) (h2 _ (Or.inr rfl))]
  simp [mutB, hij, Ne.symm hij, hji]
  rfl

end General

/-! ### Nonvanishing of `ev` on exchange binomials -/

lemma ev_PZ_ne_zero {β : LExp n} {lam : LExp n →+ ℤ} {c : LExp n} (hc : proj β lam c ≠ 0) :
    ev β lam (PZ c) ≠ 0 := by
  rw [PZ, map_add, tz, tz, ev_single, ev_single]
  refine single_add_single_ne_zero (fun h => hc ?_) (by simp) _
  have e := posL_eq c
  rw [e, map_add] at h
  simpa using h

/-! ### The case `b_ij = 0` -/

section Zero

variable {s : Seed n} {i j : Fin n} (hs : IsSkew s.B) (hij : i ≠ j) (hb : s.B i j = 0)
include hs hij hb

omit hs in
lemma col_s1_of_zero : col (s.mutate i) j = col s j := by
  ext r
  · simp only [col_fst, mutB, Ne.symm hij, or_false, hb]
    split_ifs with h
    · subst h; rw [hb, neg_zero]
    · simp [pos]
  · simp [col_snd, mutC, Ne.symm hij, hb, pos]

lemma col_s2_of_zero : col ((s.mutate i).mutate j) i = -col s i := by
  have hji : s.B j i = 0 := by rw [hs i j, hb, neg_zero]
  have h1 : (s.mutate i).B j i = 0 := by rw [mutB, if_pos (Or.inr rfl), hji, neg_zero]
  have hp0 : pos 0 = 0 := by simp [pos]
  ext r
  · simp only [col_fst, Prod.fst_neg, Pi.neg_apply]
    rw [mutB j (s.mutate i) r i, h1, neg_zero, hp0, mul_zero, mul_zero, sub_zero, add_zero,
      mutB i s r i, if_pos (Or.inr rfl)]
    split_ifs with h
    · rcases h with h | h
      · subst h; rw [hji, neg_zero, neg_zero]
      · exact absurd h hij
    · rfl
  · simp only [col_snd, Prod.snd_neg, Pi.neg_apply]
    rw [mutC j (s.mutate i) r i, if_neg hij, h1, neg_zero, hp0, mul_zero, mul_zero, sub_zero,
      add_zero, mutC i s r i, if_pos rfl]

/-- `b = 0`: `u = P_j / x_j` and `v = x_i`. -/
theorem case_zero {lam : Fin n → (LExp n →+ ℤ)}
    (hlam : ∀ a b, lam a (col s b) = if a = b then 1 else 0) :
    ∃ U V : DZ n, iD U = lu s i j ∧ iD V = lv s i j ∧
      ev (col s i) (lam i) U ≠ 0 ∧ ev (col s i) (lam i) V ≠ 0 := by
  have hji : s.B j i = 0 := by rw [hs i j, hb, neg_zero]
  refine ⟨PZ (col s j) * tz (-dx j), tz (dx i), ?_, ?_, ?_, ?_⟩
  · rw [lu_eq hs hij, hb, col_s1_of_zero hij hb]
    have h1 : (posL (col s j)).1 i = 0 := by simp [hb, pos]
    have h2 : (posL (-col s j)).1 i = 0 := by simp [hb, pos]
    simp only [offK_of_eq_zero h1, offK_of_eq_zero h2, neg_zero]
    rw [show pos 0 = 0 by simp [pos], zpow_zero, mul_one, mul_one, map_mul, iD_tz, mon_neg,
      mon_dx, ← div_eq_mul_inv, ← algebraMap_exchPoly, ← iD_PZ_col]
  · rw [lv_eq hs hij, hb, col_s2_of_zero hs hij hb, neg_neg]
    have h1 : (posL (-col s i)).1 j = 0 := by simp [hji, pos]
    have h2 : (posL (col s i)).1 j = 0 := by simp [hji, pos]
    simp only [offK_of_eq_zero h1, offK_of_eq_zero h2, neg_zero]
    rw [show pos 0 = 0 by simp [pos], zpow_zero, mul_one, mul_one, add_comm,
      ← algebraMap_exchPoly, lz, zk, iD_tz, mon_dx]
    field_simp [xinit_ne_zero i, algebraMap_LPoly_ne_zero (exchPoly_ne_zero s.B s.C i)]
  · rw [map_mul]
    refine mul_ne_zero (ev_PZ_ne_zero ?_) (ev_tz_ne_zero _ _ _)
    rw [proj_apply, hlam i j, if_neg hij, zero_smul, sub_zero]
    intro h
    have := hlam j j
    rw [h, map_zero, if_pos rfl] at this
    exact zero_ne_one this
  · exact ev_tz_ne_zero _ _ _

end Zero

/-! ### The case `b_ij > 0` -/

section Pos

variable {s : Seed n} {i j : Fin n} (hs : IsSkew s.B) (hij : i ≠ j) (c : ℕ)
  (hc : s.B i j = c + 1)
include hs hij hc

omit hij in
lemma s1B_ji : (s.mutate i).B j i = c + 1 := by
  rw [mutB, if_pos (Or.inr rfl), hs i j, hc, neg_neg]

omit hs hij in
lemma s1B_ij : (s.mutate i).B i j = -(c + 1) := by
  rw [mutB, if_pos (Or.inl rfl), hc]

lemma s2B_ri {r : Fin n} (hrj : r ≠ j) :
    ((s.mutate i).mutate j).B r i = -s.B r i + pos ((s.mutate i).B r j) * (c + 1) := by
  have h1 : pos ((c : ℤ) + 1) = c + 1 := by unfold pos; omega
  have h2 : pos (-((c : ℤ) + 1)) = 0 := by unfold pos; omega
  rw [mutB, if_neg (by tauto), s1B_ji hs c hc, mutB, if_pos (Or.inr rfl), h1, h2]
  ring

lemma s2C_ri (r : Fin n) :
    ((s.mutate i).mutate j).C r i = -s.C r i + pos ((s.mutate i).C r j) * (c + 1) := by
  have h1 : pos ((c : ℤ) + 1) = c + 1 := by unfold pos; omega
  have h2 : pos (-((c : ℤ) + 1)) = 0 := by unfold pos; omega
  rw [mutC, if_neg hij, s1B_ji hs c hc, mutC, if_pos rfl, h1, h2]
  ring

/-- **The exponent identity** behind `R = C · P(Q(0)/u)` [FZ I, (3.4)] for principal
coefficients: `[−b̃''_i]₊' + b·([b̃'_j]₊' − e_j) = [b̃''_i]₊' + b̃_i` (`'`: coordinate zeroed). -/
lemma key_exp :
    offK j (posL (-col ((s.mutate i).mutate j) i)) +
      (c + 1) • (offK i (posL (col (s.mutate i) j)) - dx j) =
    offK j (posL (col ((s.mutate i).mutate j) i)) + col s i := by
  ext r
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, offK_fst, dx_fst, posL_fst, Prod.fst_neg, Pi.neg_apply, col_fst]
    simp only [nsmul_eq_mul]
    by_cases hrj : r = j
    · subst hrj
      simp only [if_true, if_neg (Ne.symm hij), diag1 hs r, hs i r, hc]
      simp [pos]
    · by_cases hri : r = i
      · subst hri
        simp [hrj, diag2 hs r, diag0 hs r, pos]
      · simp only [if_neg hrj, if_neg hri, sub_zero]
        have ha := s2B_ri hs hij c hc hrj
        have hp := pos_neg_sub (((s.mutate i).mutate j).B r i)
        push_cast
        linear_combination hp - ha
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, offK_snd, dx_snd, posL_snd, Prod.snd_neg, Pi.neg_apply, col_snd, sub_zero]
    simp only [nsmul_eq_mul]
    have ha := s2C_ri hs hij c hc r
    have hp := pos_neg_sub (((s.mutate i).mutate j).C r i)
    push_cast
    linear_combination hp - ha

/-- **`b = b_ij > 0`**: explicit `U, V ∈ ℤ[x^{±1}, y^{±1}]` for `u, v`, not killed by `ev`. -/
theorem case_pos (lam : LExp n →+ ℤ) (hlam : lam (col s i) = 1) :
    ∃ U V : DZ n, iD U = lu s i j ∧ iD V = lv s i j ∧
      ev (col s i) lam U ≠ 0 ∧ ev (col s i) lam V ≠ 0 := by
  set p1 := offK i (posL (col (s.mutate i) j)) with hp1
  set p2 := offK i (posL (-col (s.mutate i) j)) with hp2
  set q1 := offK j (posL (col ((s.mutate i).mutate j) i)) with hq1
  set q2 := offK j (posL (-col ((s.mutate i).mutate j) i)) with hq2
  set Z : DZ n := PZ (col s i) * tz (-dx i) with hZdef
  set W : DZ n := tz (p1 - dx j) with hW
  set U : DZ n := (tz p1 + tz p2 * Z ^ (c + 1)) * tz (-dx j) with hUdef
  set G : DZ n := ∑ k ∈ Finset.range (c + 1), U ^ k * W ^ (c + 1 - 1 - k) with hG
  set m' := q1 - posL (-col s i) with hm'
  set V : DZ n := tz (m' + dx i) + tz (q2 + p2 - dx j) * Z ^ c * G with hVdef
  have hpos1 : pos (s.B i j) = c + 1 := by rw [hc]; unfold pos; omega
  have hpos2 : pos (-s.B i j) = 0 := by rw [hc]; unfold pos; omega
  have hcast : ((c : ℤ) + 1) = ((c + 1 : ℕ) : ℤ) := by push_cast; ring
  have hZ : iD Z = lz s i := (zk_eq_iD s i).symm
  have hU : iD U = lu s i j := by
    rw [lu_eq hs hij, hpos1, hpos2, zpow_zero, mul_one, hcast, zpow_natCast]
    simp only [hUdef, map_mul, map_add, map_pow, iD_tz, hZ, mon_neg, mon_dx]
    rw [div_eq_mul_inv]
  have hVZ : tz q1 + tz q2 * U ^ (c + 1) = V * Z := by
    have h1 : tz (m' + dx i) * Z = tz (q1 + col s i) + tz q1 := by
      have e0 : tz (m' + dx i) * Z = tz m' * PZ (col s i) := by
        rw [hZdef, tz_add]
        calc tz m' * tz (dx i) * (PZ (col s i) * tz (-dx i))
            = tz m' * PZ (col s i) * (tz (-dx i) * tz (dx i)) := by ring
          _ = _ := by rw [tz_neg_mul, mul_one]
      rw [e0, PZ, mul_add, ← tz_add, ← tz_add]
      congr 2
      · rw [hm', posL_eq (col s i)]; abel
      · rw [hm']; abel
    have h2 : tz (q1 + col s i) = tz q2 * W ^ (c + 1) := by
      rw [hW, tz_pow, ← tz_add, ← key_exp hs hij c hc]
    have h3 : U - W = tz p2 * Z ^ (c + 1) * tz (-dx j) := by
      rw [hUdef, hW, sub_eq_add_neg p1, tz_add]; ring
    have h4 : G * (U - W) = U ^ (c + 1) - W ^ (c + 1) := geom_sum₂_mul U W (c + 1)
    have h5 : tz (q2 + p2 - dx j) = tz q2 * tz p2 * tz (-dx j) := by
      rw [sub_eq_add_neg, tz_add, tz_add]
    rw [hVdef]
    linear_combination -h1 - h2 - tz q2 * h4 + tz q2 * G * h3 - Z ^ (c + 1) * G * h5
  have hV : iD V = lv s i j := by
    have hZ0 : iD Z ≠ 0 := by rw [hZ]; exact lz_ne_zero s i
    rw [lv_eq hs hij, hpos1, hpos2, zpow_zero, mul_one, hcast, zpow_natCast, ← hU, ← hZ,
      ← iD_tz, ← iD_tz, ← map_pow, ← map_mul, ← map_add, hVZ, map_mul, mul_div_assoc,
      div_self hZ0, mul_one]
  have hevZ : ev (col s i) lam Z = 0 := by
    rw [hZdef, map_mul, ev_PZ hlam, zero_mul]
  have hβi : (col s i).1 i = 0 := diag0 hs i
  refine ⟨U, V, hU, hV, ?_, ?_⟩
  · rw [hUdef, map_mul, map_add, map_mul, map_pow, hevZ, zero_pow (Nat.succ_ne_zero c), mul_zero,
      add_zero]
    exact mul_ne_zero (ev_tz_ne_zero _ _ _) (ev_tz_ne_zero _ _ _)
  · rcases c with _ | c
    · -- `b = 1`: two monomials with `x_i`-exponents `1` and `0`
      have hG1 : G = 1 := by rw [hG]; simp
      rw [hVdef, hG1, pow_zero, mul_one, mul_one, map_add, tz, tz, ev_single, ev_single]
      refine single_add_single_ne_zero (fun h => ?_) (by simp) _
      have := congrArg (fun e : LExp n => e.1 i) h
      simp only [proj_fst_of_eq_zero lam hβi] at this
      have e1 : (m' + dx i).1 i = 1 := by
        rw [hm', hq1]
        simp [offK_fst, dx_fst, diag2 hs i, diag0 hs i, pos]
      have e2 : (q2 + p2 - dx j).1 i = 0 := by
        rw [hq2, hp2]
        simp [offK_fst, dx_fst, hij, diag2 hs i]
        simp [pos]
      rw [e1, e2] at this
      exact one_ne_zero this
    · -- `b ≥ 2`: one monomial
      rw [hVdef, map_add, map_mul, map_mul, map_pow, hevZ, zero_pow (Nat.succ_ne_zero c), mul_zero,
        zero_mul, add_zero]
      exact ev_tz_ne_zero _ _ _

end Pos

/-! ### The symmetry `(B, C) ↦ (−B, −C)` -/

/-- The seed `(−B; −C)`: it has the same exchange binomials as `(B; C)`. -/
def negSeed (s : Seed n) : Seed n := ⟨-s.B, -s.C⟩

lemma negSeed_mutate (s : Seed n) (k : Fin n) : (negSeed s).mutate k = negSeed (s.mutate k) := by
  cases s with
  | mk B C =>
  simp only [negSeed, Seed.mutate, Seed.mk.injEq]
  constructor
  · ext r t
    simp only [mutate, Matrix.neg_apply, neg_neg]
    split_ifs <;> ring
  · ext r t
    simp only [Matrix.neg_apply, neg_neg]
    split_ifs <;> ring

lemma exchPoly_neg (B C : Mat n) (k : Fin n) : exchPoly (-B) (-C) k = exchPoly B C k := by
  simp only [exchPoly, Matrix.neg_apply, neg_neg]
  exact add_comm _ _

lemma subI_negSeed (s : Seed n) (k : Fin n) : subI (negSeed s) k = subI s k := by
  simp only [subI, exchSubst, negSeed, exchPoly_neg]

lemma subF_negSeed (s : Seed n) (i j : Fin n) : subF (negSeed s) i j = subF s i j := by
  simp only [subF, negSeed_mutate, subI_negSeed]

/-! ### The three-step lemma -/

theorem local_lemma_nonneg {s : Seed n} {i j : Fin n} (hs : IsSkew s.B) (hL : HasLeftInv s)
    (hij : i ≠ j) (hb : 0 ≤ s.B i j) {w : Amb n} (h1 : w ∈ (Dsub n).map (subI s i))
    (h2 : w ∈ (Dsub n).map (subF s i j)) : w ∈ Dsub n := by
  obtain ⟨lam, hlam⟩ := exists_lam hL
  have hli : lam i (col s i) = 1 := by rw [hlam, if_pos rfl]
  have hP := prime_PZ hli
  obtain ⟨U, V, hU, hV, hevU, hevV⟩ : ∃ U V : DZ n, iD U = lu s i j ∧ iD V = lv s i j ∧
      ev (col s i) (lam i) U ≠ 0 ∧ ev (col s i) (lam i) V ≠ 0 := by
    rcases hb.eq_or_lt with h | h
    · exact case_zero hs hij h.symm hlam
    · obtain ⟨c, hc⟩ : ∃ c : ℕ, s.B i j = c + 1 := ⟨(s.B i j - 1).toNat, by omega⟩
      exact case_pos hs hij c hc (lam i) hli
  exact inter_subset_of_coprime hs hij hP hU hV (not_PZ_dvd_of_ev_ne_zero hli hevU)
    (not_PZ_dvd_of_ev_ne_zero hli hevV) h1 h2

/-- **The three-step lemma** [FZ I, Lemma 3.3 + end of proof of Thm 3.2], for principal-coefficient
seeds: for a seed `s` with skew-symmetric `B` whose extended exchange matrix has an integer left
inverse, and `i ≠ j`, an element of `ℚ(x, y)` that is a Laurent polynomial (over `ℤ[y^{±1}]`) both in
the cluster of `μ_i s` and in the cluster of `μ_i μ_j μ_i s` is a Laurent polynomial in the cluster
of `s`. -/
theorem local_lemma {s : Seed n} {i j : Fin n} (hs : IsSkew s.B) (hL : HasLeftInv s)
    (hij : i ≠ j) {w : Amb n} (h1 : w ∈ (Dsub n).map (subI s i))
    (h2 : w ∈ (Dsub n).map (subF s i j)) : w ∈ Dsub n := by
  rcases le_or_gt 0 (s.B i j) with hb | hb
  · exact local_lemma_nonneg hs hL hij hb h1 h2
  · refine local_lemma_nonneg (s := negSeed s) ?_ ?_ hij ?_ (by rwa [subI_negSeed])
      (by rwa [subF_negSeed])
    · intro a b
      simp only [negSeed, Matrix.neg_apply, hs a b, neg_neg]
    · obtain ⟨L1, L2, hL⟩ := hL
      exact ⟨-L1, -L2, by simp [negSeed, hL]⟩
    · simp only [negSeed, Matrix.neg_apply]; omega

end QuiverMutation.Laurent
