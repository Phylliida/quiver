import QuiverMutation.SkewUG.FastFinS

/-!
# Random access into the family of sorts (SKEWAFF2)

The family `Qfam p b δ t = q(t) − ε b`, `q(t) = −b/b(δ) + t v`, `v = p − ℓ b / b(δ)` (`Affine/Family.lean`) has
level `−1` for every `t`, so its sorts are finite; they grow with `t` (`Qfam_monoS`) and their roots are positive
for the actual positions `p` while `ℓ ≥ 0` or `t ≤ 1/|ℓ|` (`Qfam_actualS`).

* `famL`, `famP`: the integer data of `Qfam p b δ t = lx (famL t) (famP t) (−b)` (`lx_fam`);
* `tailW`: greedy firing of lexicographically positive coordinates, returning the word (`tailW_complete`);
* **`raS_core`**: with shear words `W a` (`x ↦ x − k_a ⟨e_a^∨, x⟩ δ`) and coefficients `cvS`
  (`Σ_a cvS_a r_a = b(δ) p − ℓ b`), the exponents `s_a = −round(t cvS_a / (b(δ) k_a))` and the tail word `wt`
  of `Qfam t` after the prefix give a word `prefixW W s ++ wt` with the extended action of a sort of `Qfam t`.
  The tail is short: its roots have height `≤ 2 m K b(δ)` (`tail_ht_leS`).
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite Affine

variable {m : ℕ} {R : Matrix (Fin m) (Fin m) ℤ} {e δ0 c0 : Fin m → ℤ}

/-! ### The integer form of the family -/

/-- `L = den t · b(δ)`. -/
def famL (b δ : Fin m → ℤ) (t : ℚ) : ℤ := t.den * bdel b δ

/-- `p_t = num t · b(δ) · p − (den t + num t · ℓ) · b`. -/
def famP (p b δ : Fin m → ℤ) (t : ℚ) : Fin m → ℤ :=
  fun j => t.num * bdel b δ * p j - (t.den + t.num * lev p δ) * b j

lemma famL_pos {b δ : Fin m → ℤ} (hbd : 0 < bdel b δ) (t : ℚ) : 0 < famL b δ t :=
  mul_pos (by exact_mod_cast t.den_pos) hbd

lemma lx_fam {p b δ : Fin m → ℤ} (hbd : 0 < bdel b δ) (t : ℚ) :
    lx (famL b δ t : ℚ) (famP p b δ t) (fun j => -b j) = Qfam p b δ t := by
  funext j
  simp only [lx, lexF, Qfam, qfam, vvec, famL, famP]
  have hden : (0 : ℚ) < t.den := by exact_mod_cast t.den_pos
  have hbd' : (0 : ℚ) < bdel b δ := by exact_mod_cast hbd
  have ht : t = (t.num : ℚ) / t.den := (Rat.num_div_den t).symm
  congr 1
  · conv_rhs => rw [ht]
    push_cast
    field_simp
    try ring

lemma lev_famP {p b δ : Fin m → ℤ} (t : ℚ) :
    ∑ j, δ j * famP p b δ t j = -famL b δ t := by
  have h1 : ∀ j, δ j * famP p b δ t j =
      t.num * bdel b δ * (δ j * p j) - (t.den + t.num * lev p δ) * (b j * δ j) := by
    intro j; simp only [famP]; ring
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [famL]
  have e1 : ∑ i, δ i * p i = lev p δ := rfl
  have e2 : ∑ i, b i * δ i = bdel b δ := rfl
  rw [e1, e2]; ring

/-! ### The tail, returning the word -/

/-- Greedy firing of lexicographically positive coordinates of `(p, β)`; returns the fired word. -/
def tailW (R : Matrix (Fin m) (Fin m) ℤ) : ℕ → (Fin m → ℤ) → (Fin m → ℤ) → Option (List (Fin m))
  | 0, p, β => if ∀ j, lexPos (p j) (β j) = false then some [] else none
  | f + 1, p, β =>
    match (List.finRange m).find? (fun j => lexPos (p j) (β j)) with
    | none => some []
    | some j => (tailW R f (fireG R.transpose p j) (fireG R.transpose β j)).map fun w => j :: w

theorem tailW_complete {e : Fin m → ℤ} (h : SGCM R e) {L : ℚ} (hL : 0 < L) :
    ∀ (f : ℕ) (p β : Fin m → ℤ), (NsetS R (lx L p β)).Finite → (NsetS R (lx L p β)).ncard ≤ f →
      ∃ w, tailW R f p β = some w ∧ Sorted R.transpose (lx L p β) w := by
  intro f
  induction f with
  | zero =>
    intro p β hf hn
    have he : NsetS R (lx L p β) = ∅ := (Set.ncard_eq_zero hf).1 (by omega)
    have hle := (NsetS_eq_empty_iff _).1 he
    refine ⟨[], ?_, trivial, hle⟩
    simp only [tailW]
    rw [if_pos]
    intro j
    by_contra hj
    have := (lexPos_iff hL _ _).1 (by simpa using hj)
    exact absurd (hle j) (not_le.2 this)
  | succ f ih =>
    intro p β hf hn
    simp only [tailW]
    split
    · rename_i hnone
      have hle : ∀ j, lx L p β j ≤ 0 := by
        intro j
        by_contra hj; push Not at hj
        have := List.find?_eq_none.1 hnone j (List.mem_finRange j)
        exact this ((lexPos_iff hL _ _).2 hj)
      exact ⟨[], rfl, trivial, hle⟩
    · rename_i j hj
      have hj' : lexPos (p j) (β j) = true := by simpa using List.find?_some hj
      have hpos : 0 < lx L p β j := (lexPos_iff hL _ _).1 hj'
      have hf' := (NsetS_fire_finite_iff h hpos).2 hf
      have hn' := NsetS_fire_ncard h hpos hf
      rw [fireG_lx] at hf' hn'
      obtain ⟨w, hw, hs⟩ := ih _ _ hf' (by omega)
      refine ⟨j :: w, ?_, ⟨hpos, ?_⟩, ?_⟩
      · rw [hw]; rfl
      · rw [fireG_lx]; exact hs.1
      · simp only [playG_cons]; rw [fireG_lx]; exact hs.2

/-! ### The tail is short -/

/-- The exponents of the prefix at `t`. -/
def sExp (cvS : Fin (m - 1) → ℚ) (kk : Fin (m - 1) → ℤ) (bd : ℤ) (t : ℚ) : Fin (m - 1) → ℤ :=
  fun a => -round (t * cvS a / ((bd * kk a : ℤ) : ℚ))

lemma tail_ht_leS (hA : AffDataS R e δ0) {p b : Fin m → ℤ} (hb : ∀ j, 0 < b j) {t : ℚ}
    (cvS : Fin (m - 1) → ℚ)
    (hcv : ∀ j, ∑ a, cvS a * R (emb a) j = ((bdel b δ0 * p j - lev p δ0 * b j : ℤ) : ℚ))
    (kk : Fin (m - 1) → ℤ) (hk1 : ∀ a, 1 ≤ kk a) (hkK : ∀ a, kk a ≤ Kper m)
    {z : Fin m → ℤ} (hz : z ∈ Spos R)
    (hzp : 0 ≤ ∑ j, z j * (famP p b δ0 t j + famL b δ0 t *
      ∑ a, sExp cvS kk (bdel b δ0) t a * kk a * R (emb a) j)) :
    ht z ≤ 2 * m * Kper m * bdel b δ0 := by
  obtain ⟨hzr, hz0⟩ := hz
  have hbd : 0 < bdel b δ0 := Finset.sum_pos' (fun j _ => (mul_pos (hb j) (hA.pos j)).le)
    ⟨⟨0, by
      by_contra h0
      have : m = 0 := by omega
      subst this
      exact absurd hzr (fun h => (h.ne_zero hA.sgcm) (funext fun i => i.elim0))⟩, Finset.mem_univ _,
      mul_pos (hb _) (hA.pos _)⟩
  set bd := bdel b δ0 with hbd_def
  set ℓ := lev p δ0 with hℓ
  have hbdq : (0 : ℚ) < bd := by exact_mod_cast hbd
  have hden : (0 : ℚ) < t.den := by exact_mod_cast t.den_pos
  have htq : (t.num : ℚ) = t * t.den := by
    have := Rat.num_div_den t
    field_simp at this ⊢
    linarith
  set pc : Fin (m - 1) → ℤ := fun a => pairC R z (emb a) with hpc
  have hpc4 : ∀ a, |pc a| ≤ 4 := fun a => abs_pair_le4 hA hzr (emb a)
  -- `Σ z (b(δ) p − ℓ b) = Σ cvS pc`
  have hD : ((∑ j, z j * (bd * p j - ℓ * b j) : ℤ) : ℚ) = ∑ a, cvS a * pc a := by
    push_cast
    simp only [show ∀ j, (z j : ℚ) * ((bd : ℚ) * p j - ℓ * b j) = (z j : ℚ) * ((bd * p j - ℓ * b j : ℤ) : ℚ)
      from fun j => by push_cast; ring, ← hcv, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hpc, pairC]; push_cast
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  set bz : ℤ := ∑ j, b j * z j with hbz
  have hbz_ge : ht z ≤ bz := by
    unfold ht; rw [hbz]
    exact Finset.sum_le_sum fun j _ => by have := hb j; have := hz0 j; nlinarith
  -- the sum in `hzp`
  set Dz : ℤ := ∑ j, z j * (bd * p j - ℓ * b j) with hDz
  set Sz : ℤ := ∑ a, sExp cvS kk bd t a * kk a * pc a with hSz
  have i1 : ∑ j, z j * famP p b δ0 t j = t.num * Dz - t.den * bz := by
    rw [hDz, hbz, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [famP]; ring
  have i2 : ∑ j, z j * (famL b δ0 t * ∑ a, sExp cvS kk bd t a * kk a * R (emb a) j) = famL b δ0 t * Sz := by
    rw [hSz]
    simp only [hpc, pairC, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
  have hsum : ((∑ j, z j * (famP p b δ0 t j + famL b δ0 t *
      ∑ a, sExp cvS kk bd t a * kk a * R (emb a) j) : ℤ) : ℚ) =
      t.den * (∑ a, (t * cvS a + bd * kk a * sExp cvS kk bd t a) * pc a - bz) := by
    rw [show (∑ j, z j * (famP p b δ0 t j + famL b δ0 t * ∑ a, sExp cvS kk bd t a * kk a * R (emb a) j)) =
      t.num * Dz - t.den * bz + famL b δ0 t * Sz by rw [← i1, ← i2, ← Finset.sum_add_distrib]
                                                    exact Finset.sum_congr rfl fun j _ => by ring]
    have hSzq : (Sz : ℚ) = ∑ a, (sExp cvS kk bd t a : ℚ) * kk a * pc a := by rw [hSz]; push_cast; rfl
    simp only [famL]
    push_cast
    rw [hD, hSzq, htq]
    simp only [Finset.mul_sum, mul_sub]
    have : ∀ a, (t.den : ℚ) * ((t * cvS a + bd * kk a * sExp cvS kk bd t a) * pc a) =
        t * t.den * (cvS a * pc a) + t.den * bd * (sExp cvS kk bd t a * kk a * pc a) := fun a => by ring
    simp only [this, Finset.sum_add_distrib]
    ring
  have hres : ∀ a, |t * cvS a + bd * kk a * sExp cvS kk bd t a| ≤ (bd * kk a : ℚ) / 2 := by
    intro a
    have hk : (0 : ℚ) < kk a := by exact_mod_cast (by have := hk1 a; omega : (0 : ℤ) < kk a)
    have hD' : (0 : ℚ) < bd * kk a := mul_pos hbdq hk
    set u := t * cvS a / ((bd * kk a : ℤ) : ℚ) with hu
    have hcast : ((bd * kk a : ℤ) : ℚ) = bd * kk a := by push_cast; ring
    have hcv' : t * cvS a = (bd * kk a) * u := by rw [hu, hcast]; field_simp
    have hs : (sExp cvS kk bd t a : ℚ) = -(round u : ℚ) := by simp [sExp, hu]
    rw [hs, hcv', show (bd : ℚ) * kk a * u + bd * kk a * -(round u : ℚ) = (bd * kk a) * (u - round u) by ring,
      abs_mul, abs_of_pos hD']
    have := abs_sub_round u
    nlinarith
  have hzq : (0 : ℚ) ≤ ((∑ j, z j * (famP p b δ0 t j + famL b δ0 t *
      ∑ a, sExp cvS kk bd t a * kk a * R (emb a) j) : ℤ) : ℚ) := by exact_mod_cast hzp
  rw [hsum] at hzq
  have hin : (bz : ℚ) ≤ ∑ a, (t * cvS a + bd * kk a * sExp cvS kk bd t a) * pc a := by
    have := (mul_nonneg_iff_of_pos_left hden).1 hzq
    linarith
  have h2 : ∑ a, (t * cvS a + bd * kk a * sExp cvS kk bd t a) * pc a ≤ ∑ a : Fin (m - 1), (bd * kk a : ℚ) / 2 * 4 := by
    refine Finset.sum_le_sum fun a _ => ?_
    have h4 : |(pc a : ℚ)| ≤ 4 := by exact_mod_cast hpc4 a
    have hk : (0 : ℚ) ≤ bd * kk a := by
      have : (0 : ℚ) < kk a := by exact_mod_cast (by have := hk1 a; omega : (0 : ℤ) < kk a)
      positivity
    calc (t * cvS a + bd * kk a * sExp cvS kk bd t a) * pc a
        ≤ |(t * cvS a + bd * kk a * sExp cvS kk bd t a) * pc a| := le_abs_self _
      _ = |t * cvS a + bd * kk a * sExp cvS kk bd t a| * |(pc a : ℚ)| := abs_mul _ _
      _ ≤ (bd * kk a : ℚ) / 2 * 4 := mul_le_mul (hres a) h4 (abs_nonneg _) (by linarith)
  have h3 : ∑ a : Fin (m - 1), (bd * kk a : ℚ) / 2 * 4 ≤ 2 * m * Kper m * bd := by
    calc ∑ a : Fin (m - 1), (bd * kk a : ℚ) / 2 * 4 ≤ ∑ _a : Fin (m - 1), (2 * bd * Kper m : ℚ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have : (kk a : ℚ) ≤ Kper m := by exact_mod_cast hkK a
          nlinarith
      _ = ((m - 1 : ℕ) : ℚ) * (2 * bd * Kper m) := by simp
      _ ≤ (m : ℚ) * (2 * bd * Kper m) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.sub_le m 1
      _ = 2 * m * Kper m * bd := by ring
  have : (ht z : ℚ) ≤ 2 * m * Kper m * bd := by
    have : (ht z : ℚ) ≤ bz := by exact_mod_cast hbz_ge
    linarith
  exact_mod_cast this


/-! ### Random access -/

lemma bdel_pos (hA : AffDataS R e δ0) (hm : 0 < m) {b : Fin m → ℤ} (hb : ∀ j, 0 < b j) : 0 < bdel b δ0 :=
  Finset.sum_pos (fun j _ => mul_pos (hb j) (hA.pos j)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- **Random access into the family.** The prefix of shear powers at the rounded exponents, followed by the greedy
tail, has the extended action of a sort of `Qfam p b δ0 t`. -/
theorem raS_core (hA : AffDataS R e δ0) (hc : ∑ a, c0 a * δ0 a = 1) (hm : 0 < m) {p b : Fin m → ℤ}
    (hb : ∀ j, 0 < b j) (t : ℚ) (W : Fin (m - 1) → List (Fin m)) (kk : Fin (m - 1) → ℤ)
    (hWs : ∀ a z, rrW R (W a) z = z - (kk a * pairC R z (emb a)) • δ0) (hk1 : ∀ a, 1 ≤ kk a)
    (hkK : ∀ a, kk a ≤ Kper m) (cvS : Fin (m - 1) → ℚ)
    (hcv : ∀ j, ∑ a, cvS a * R (emb a) j = ((bdel b δ0 * p j - lev p δ0 * b j : ℤ) : ℚ)) (f : ℕ)
    (hf : (2 * m * Kper m * (bdel b δ0).toNat + 1) * (m + 1) ^ 10 ≤ f) :
    ∃ wt w1, tailW R f (playG R.transpose (famP p b δ0 t) (prefixW W (sExp cvS kk (bdel b δ0) t)))
        (playG R.transpose (fun j => -b j) (prefixW W (sExp cvS kk (bdel b δ0) t))) = some wt ∧
      Sorted R.transpose (Qfam p b δ0 t) w1 ∧
      mats R.transpose w1 = mats R.transpose (prefixW W (sExp cvS kk (bdel b δ0) t) ++ wt) := by
  have h := hA.sgcm
  have hbd := bdel_pos hA hm hb
  set s := sExp cvS kk (bdel b δ0) t with hs
  set E := prefixW W s with hE
  have hL : (0 : ℚ) < (famL b δ0 t : ℚ) := by exact_mod_cast famL_pos hbd t
  have hp' : playG R.transpose (famP p b δ0 t) E = fun j => famP p b δ0 t j + famL b δ0 t *
      ∑ a, s a * kk a * R (emb a) j := by
    rw [hE, play_prefixW hA W kk hWs s, evG_int]
    funext j
    rw [show ∑ i, δ0 i * famP p b δ0 t i = -famL b δ0 t from lev_famP t]
    ring
  set N : ℕ := 2 * m * Kper m * (bdel b δ0).toNat with hN
  obtain ⟨hfin, hcard⟩ := tail_ncard (β := playG R.transpose (fun j => -b j) E) hA hc hL N
    (p := playG R.transpose (famP p b δ0 t) E) fun z hz hzp => by
      rw [hp'] at hzp
      have := tail_ht_leS hA hb cvS hcv kk hk1 hkK hz hzp
      have hN' : ((N : ℕ) : ℤ) = 2 * m * Kper m * bdel b δ0 := by
        rw [hN]; push_cast; rw [Int.toNat_of_nonneg hbd.le]
      rw [hN']; exact this
  obtain ⟨wt, hwt, hsort⟩ := tailW_complete h hL f _ _ hfin (hcard.trans (by rw [hN]; exact hf))
  have hQ : lx (famL b δ0 t : ℚ) (famP p b δ0 t) (fun j => -b j) = Qfam p b δ0 t := lx_fam hbd t
  have hplay : playG R.transpose (Qfam p b δ0 t) E =
      lx (famL b δ0 t : ℚ) (playG R.transpose (famP p b δ0 t) E) (playG R.transpose (fun j => -b j) E) := by
    rw [← hQ, playG_lx]
  have hact : IsAct R.transpose (playG R.transpose (Qfam p b δ0 t) E) (mats R.transpose wt) :=
    ⟨wt, by rw [hplay]; exact hsort, rfl⟩
  obtain ⟨w1, hw1, hw1m⟩ := isAct_wordS hA (Qfam_level hbd t) (Qfam_regularS h hb t) E hact
  exact ⟨wt, w1, hwt, hw1, by rw [hw1m, mats_append]⟩

end SkewUG

end QuiverMutation
