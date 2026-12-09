import QuiverMutation.Positivity.Trunc

/-!
# Primitive vectors and the algebra of positive ray logarithms

* `exists_prim`: every `a ∈ ℕⁿ∖0` is `t • w` with `w` primitive; `prim_unique`.
* `posRay_add`, `posRay_trunc`, `posRay_dir_smul`, `pushPS_posRay`.
* `eqUpTo_of_posMod`, `posMod_of_eqUpTo`: positivity modulo degree `> d` in terms of the logarithm.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ}

/-! ### Primitive vectors -/

lemma par_trans {a w u : Fin n →₀ ℕ} (hw : w ≠ 0) (h1 : Par a w) (h2 : Par w u) : Par a u := by
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra h; push_neg at h; exact hw (Finsupp.ext h)
  intro i j
  have hk' : (w k : ℤ) ≠ 0 := by exact_mod_cast hk
  apply mul_left_cancel₀ hk'
  have e1 := h2 i k
  have e2 := h2 j k
  have e3 := h1 i j
  linear_combination (a j : ℤ) * e1 + (u k : ℤ) * e3 - (a i : ℤ) * e2

lemma exists_ne_of_ne_zero {w : Fin n →₀ ℕ} (hw : w ≠ 0) : ∃ k, w k ≠ 0 := by
  by_contra h; push_neg at h; exact hw (Finsupp.ext h)

/-- Every nonzero `a ∈ ℕⁿ` is a multiple of a primitive vector. -/
theorem exists_prim {a : Fin n →₀ ℕ} (ha : a ≠ 0) : ∃ w, IsPrim w ∧ ∃ t : ℕ, a = t • w := by
  classical
  have hex : ∃ k, ∃ u : Fin n →₀ ℕ, u ≠ 0 ∧ Par a u ∧ tdeg u = k := ⟨_, a, ha, fun i j => by ring, rfl⟩
  obtain ⟨w, hw0, hwa, hwk⟩ := Nat.find_spec hex
  have hmin : ∀ u : Fin n →₀ ℕ, u ≠ 0 → Par a u → tdeg w ≤ tdeg u := fun u hu hau => by
    rw [hwk]; exact Nat.find_min' hex ⟨u, hu, hau, rfl⟩
  have key : ∀ u, u ≠ 0 → Par w u → ∃ t : ℕ, u = t • w := by
    intro u hu hwu
    obtain ⟨k, hk⟩ := exists_ne_of_ne_zero hw0
    have hkpos : 0 < w k := Nat.pos_of_ne_zero hk
    set q := u k / w k
    set r := u k % w k
    have hukr : u k = q * w k + r := by rw [mul_comm]; exact (Nat.div_add_mod (u k) (w k)).symm
    have hr : r < w k := Nat.mod_lt _ hkpos
    have hpar : ∀ i, u i * w k = u k * w i := fun i => by have := hwu i k; exact_mod_cast this
    have hle : ∀ i, q * w i ≤ u i := by
      intro i
      have : q * w i * w k ≤ u i * w k := by
        rw [hpar i, hukr]; nlinarith
      exact Nat.le_of_mul_le_mul_right this hkpos
    -- the remainder vector
    set u' := u - q • w with hu'
    have hu'i : ∀ i, (u' i : ℤ) = u i - q * w i := fun i => by
      simp only [hu', Finsupp.coe_tsub, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      push_cast [hle i]; ring
    have hu'par : ∀ i, (u' i : ℤ) * w k = r * w i := by
      intro i
      rw [hu'i]
      have h1 : ((u i * w k : ℕ) : ℤ) = ((u k * w i : ℕ) : ℤ) := by rw [hpar i]
      have h2 : ((u k : ℕ) : ℤ) = q * w k + r := by exact_mod_cast hukr
      push_cast at h1
      rw [h2] at h1
      linear_combination h1
    by_cases hr0 : r = 0
    · refine ⟨q, Finsupp.ext fun i => ?_⟩
      have := hu'par i
      rw [hr0] at this
      have hz : (u' i : ℤ) = 0 := by
        have hk' : (w k : ℤ) ≠ 0 := by exact_mod_cast hk
        have h' : (u' i : ℤ) * w k = 0 := by rw [this]; simp
        rcases mul_eq_zero.1 h' with h | h
        · exact h
        · exact absurd h hk'
      rw [hu'i] at hz
      simp only [Finsupp.smul_apply, smul_eq_mul]
      omega
    · exfalso
      have hu'k : (u' k : ℤ) = r := by
        have := hu'par k
        have hk' : (w k : ℤ) ≠ 0 := by exact_mod_cast hk
        exact mul_right_cancel₀ hk' this
      have hu'0 : u' ≠ 0 := by
        intro h; rw [h] at hu'k; simp at hu'k; exact hr0 (by exact_mod_cast hu'k.symm)
      have hwu' : Par w u' := by
        intro i j
        have hk' : (w k : ℤ) ≠ 0 := by exact_mod_cast hk
        apply mul_left_cancel₀ hk'
        linear_combination (w j : ℤ) * hu'par i - (w i : ℤ) * hu'par j
      have hau' : Par a u' := par_trans hw0 hwa hwu'
      have hlt : tdeg u' < tdeg w := by
        rw [tdeg_eq_sum, tdeg_eq_sum]
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩
        · have h1 := hu'par i
          by_contra hlt
          push_neg at hlt
          have hk' : (0 : ℤ) < w k := by exact_mod_cast hkpos
          have hr' : (r : ℤ) < w k := by exact_mod_cast hr
          have hlt' : (w i : ℤ) < u' i := by exact_mod_cast hlt
          have hwi : (0 : ℤ) ≤ w i := by positivity
          nlinarith [mul_nonneg (show (0:ℤ) ≤ u' i - w i - 1 by linarith) hk'.le,
            mul_nonneg (show (0:ℤ) ≤ w k - r by linarith) hwi]
        · have : (u' k : ℤ) < w k := by rw [hu'k]; exact_mod_cast hr
          exact_mod_cast this
      exact absurd (hmin u' hu'0 hau') (not_le.2 hlt)
  refine ⟨w, ⟨hw0, key⟩, ?_⟩
  exact key a ha (par_symm' hwa)

/-- Parallel primitive vectors are equal. -/
lemma prim_unique {w w' : Fin n →₀ ℕ} (hw : IsPrim w) (hw' : IsPrim w') (h : Par w w') : w = w' := by
  obtain ⟨t, ht⟩ := hw.2 w' hw'.1 h
  obtain ⟨s, hs⟩ := hw'.2 w hw.1 (par_symm' h)
  have e : tdeg w = s * t * tdeg w := by
    conv_lhs => rw [hs, ht, smul_smul]
    simp [map_nsmul, mul_comm]
  have h1 : 1 ≤ tdeg w := one_le_tdeg hw.1
  have hst : s * t = 1 := by
    rcases Nat.lt_or_ge (s * t) 1 with h | h
    · have : s * t = 0 := by omega
      rw [this] at e; omega
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · exact h'.symm
      · nlinarith
  have : t = 1 := Nat.eq_one_of_mul_eq_one_left hst
  rw [ht, this, one_smul]

/-! ### Algebra of `posRay` -/

lemma posRay_add (v : Fin n →₀ ℕ) (c c' : ℕ → ℕ) (N : ℕ) :
    posRay v c N + posRay v c' N = posRay v (c + c') N := by
  simp only [posRay, ← Finset.sum_add_distrib, ← add_smul, Pi.add_apply, Nat.cast_add, add_div]

lemma posRay_trunc (v : Fin n →₀ ℕ) (c : ℕ → ℕ) {N N' : ℕ} (h : N ≤ N') :
    posRay v (fun s => if s ≤ N then c s else 0) N' = posRay v c N := by
  rw [posRay, posRay]
  symm
  calc ∑ t ∈ Icc 1 N, ((c t : ℚ) / t) • liH (t • v)
      = ∑ t ∈ Icc 1 N, (((if t ≤ N then c t else 0 : ℕ) : ℚ) / t) • liH (t • v) :=
        Finset.sum_congr rfl fun s hs => by rw [if_pos (Finset.mem_Icc.1 hs).2]
    _ = _ := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right h) fun s hs hs' => ?_
        rw [if_neg]; · simp
        intro hsN; exact hs' (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hs).1, hsN⟩)

/-- A positive log on the ray of `m • v` is a positive log on the ray of `v`. -/
lemma posRay_dir_smul (v : Fin n →₀ ℕ) (c : ℕ → ℕ) (N : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    posRay (m • v) c N = posRay v (fun u => if m ∣ u then m * c (u / m) else 0) (N * m) := by
  classical
  rw [posRay, posRay]
  have himg : (Icc 1 N).image (· * m) = (Icc 1 (N * m)).filter (m ∣ ·) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨by nlinarith, Nat.mul_le_mul_right _ h2⟩, Dvd.intro_left s rfl⟩
    · rintro ⟨⟨h1, h2⟩, s, rfl⟩
      refine ⟨s, ⟨?_, ?_⟩, mul_comm _ _⟩
      · rcases Nat.eq_zero_or_pos s with h | h
        · subst h; simp at h1
        · exact h
      · rw [mul_comm] at h2; exact Nat.le_of_mul_le_mul_right h2 (by omega)
  have hinj : Set.InjOn (· * m) (Icc 1 N : Set ℕ) := fun a _ b _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega) h
  symm
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 (N * m)) (m ∣ ·)]
  rw [Finset.sum_eq_zero (s := (Icc 1 (N * m)).filter (¬ m ∣ ·)) (fun u hu => by
    rw [if_neg (Finset.mem_filter.1 hu).2]; simp), add_zero, ← himg, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
  rw [if_pos (Dvd.intro_left s rfl), Nat.mul_div_cancel _ (by omega)]
  have e1 : (s * m) • v = s • m • v := by rw [mul_smul]
  rw [e1]
  congr 1
  push_cast
  have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [div_eq_div_iff (mul_ne_zero hs0 hm0) hs0]; ring

section Push
variable {j k : ℕ} {v : Fin j → (Fin k →₀ ℕ)} (hv : ∀ a, v a ≠ 0)

lemma pushPS_posRay {x : Fin j →₀ ℕ} (hx : x ≠ 0) (c : ℕ → ℕ) (N : ℕ) :
    pushPS hv (posRay x c N) = posRay (pushE v x) c N := by
  rw [posRay, posRay, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs1 : s ≠ 0 := by have := (Finset.mem_Icc.1 hs).1; omega
  rw [map_smul, pushPS_liH hv (by simpa [hs1] using hx), map_nsmul]

end Push

/-! ### Positivity in terms of the logarithm -/

variable {B : Mat n} (hB : IsSkew B)

include hB in
lemma eqUpTo_of_posMod {d : ℕ} {v : Fin n →₀ ℕ} {W : (OpFam n)ˣ} (hW : W ∈ G B (Sall n) AddClosed.sall)
    (h : PosMod hB d v W) : ∃ (c : ℕ → ℕ) (N : ℕ), EqUpTo d (logG B W.val) (posRay v c N) := by
  obtain ⟨c, N, hc⟩ := h
  refine ⟨c, N, ?_⟩
  have h1 := (mem_geS_iff_eqUpTo AddClosed.sall hW (posU_mem hB v c N) d).1 hc
  have hl := log_exists hB AddClosed.sall hW
  have h2 := log_eqUpTo hB AddClosed.sall hl.1 (posRay_coeff_zero v c N) hl.2.1 (fun a ha _ => ha)
    (e := d) fun m => by
      rw [hl.2.2]
      have := h1 m
      rwa [posU, expU_val] at this
  exact (EqUpTo.of_degGe h2).symm

include hB in
lemma posMod_of_eqUpTo {d : ℕ} {v : Fin n →₀ ℕ} {W : (OpFam n)ˣ} (hW : W ∈ G B (Sall n) AddClosed.sall)
    {c : ℕ → ℕ} {N : ℕ} (h : EqUpTo d (logG B W.val) (posRay v c N)) : PosMod hB d v W := by
  refine ⟨c, N, inv_mul_mem_geS AddClosed.sall hW (posU_mem hB v c N) fun m => ?_⟩
  have hl := log_exists hB AddClosed.sall hW
  rw [posU, expU_val]
  conv_lhs => rw [← hl.2.2]
  exact (expG_eqUpTo_of B (degGe_one_of_coeff_zero (posRay_coeff_zero v c N)) h.degGe m 1)

end QuiverMutation.Positivity
