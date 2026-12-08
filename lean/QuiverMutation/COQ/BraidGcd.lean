import QuiverMutation.COQ.Braid

/-!
# The multiset of gcd's is constant on signed braid orbits ([FN, Prop 19.17])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604.

For `U ∈ 𝒰(n, ℤ)`, `d_r(U)` is the gcd of the non-diagonal entries of the `r`-th row and column
(`dGcd`, [FN, Def 19.16]: `u_{1r}, …, u_{r-1,r}, u_{r,r+1}, …, u_{rn}`), and `𝐝(U)` the multiset of
the `d_r(U)` (`dMulti`). **`fn_prop_19_17`**: `𝐝` is constant on `B_n^±`-orbits. The proof follows
[FN]: `ρ_i` changes signs only, and `σ_k` exchanges `d_k` and `d_{k+1}` while fixing the others
(each entry changes by a multiple of `u_{k,k+1}`, which itself survives up to sign, [FN, Lemma 19.18]).
-/

namespace QuiverMutation.COQ

open Matrix QuiverMutation

variable {n : ℕ}

/-- **[FN, Def 19.16]** `d_r(U) = gcd(u_{1r}, …, u_{r-1,r}, u_{r,r+1}, …, u_{rn})`. -/
def dGcd (U : Mat n) (r : Fin n) : ℤ :=
  gcd ((Finset.univ.filter (· < r)).gcd fun i => U i r) ((Finset.univ.filter (r < ·)).gcd fun j => U r j)

/-- **[FN, Def 19.16]** The multiset `𝐝(U) = {d_1(U), …, d_n(U)}`. -/
def dMulti (U : Mat n) : Multiset ℤ := Finset.univ.val.map (dGcd U)

lemma dvd_dGcd_iff (U : Mat n) (r : Fin n) (c : ℤ) :
    c ∣ dGcd U r ↔ (∀ i, i < r → c ∣ U i r) ∧ (∀ j, r < j → c ∣ U r j) := by
  simp [dGcd, dvd_gcd_iff, Finset.dvd_gcd_iff]

lemma dGcd_eq_of_dvd {U V : Mat n} {r r' : Fin n} (h : ∀ c, c ∣ dGcd U r ↔ c ∣ dGcd V r') :
    dGcd U r = dGcd V r' :=
  Int.dvd_antisymm (Int.gcd_nonneg _ _) (Int.gcd_nonneg _ _) ((h _).1 dvd_rfl) ((h _).2 dvd_rfl)

lemma dGcd_rhoM (W : Mat n) (i r : Fin n) : dGcd (rhoM W i) r = dGcd W r := by
  apply dGcd_eq_of_dvd
  intro c
  have key : ∀ a b, c ∣ rhoM W i a b ↔ c ∣ W a b := by
    intro a b; rw [rhoM_apply]
    split_ifs <;> simp [dvd_neg]
  rw [dvd_dGcd_iff, dvd_dGcd_iff]
  simp only [key]

/-- [FN, proof of Prop 19.17] `d_r(σ_k U) = d_{s_k(r)}(U)`. -/
lemma dGcd_sigmaM {W : Mat n} (hW : IsUnitri W) {k k1 : Fin n} (hk : k1.val = k.val + 1)
    (r : Fin n) : dGcd (sigmaM W k k1) r = dGcd W (Equiv.swap k k1 r) := by
  have hkk1 : k < k1 := Fin.lt_def.2 (by omega)
  have hne : k ≠ k1 := hkk1.ne
  set u := W k k1
  set W' := sigmaM W k k1
  -- the entries of `W'`
  have E1 : ∀ b, b ≠ k → b ≠ k1 → W' k1 b = W k b := by
    intro b hb hb1; simp only [W', sigmaM_apply, Equiv.swap_apply_right, hb, Ne.symm hne,
      if_false, false_and, Equiv.swap_apply_of_ne_of_ne hb hb1]; ring
  have E2 : ∀ b, b ≠ k → b ≠ k1 → W' k b = W k1 b - u * W k b := by
    intro b hb hb1; simp only [W', sigmaM_apply, Equiv.swap_apply_left, hb, if_true, if_false,
      and_false, Equiv.swap_apply_of_ne_of_ne hb hb1]; ring
  have E3 : ∀ a, a ≠ k → a ≠ k1 → W' a k1 = W a k := by
    intro a ha ha1; simp only [W', sigmaM_apply, Equiv.swap_apply_right, ha, Ne.symm hne,
      if_false, false_and, Equiv.swap_apply_of_ne_of_ne ha ha1]; ring
  have E4 : ∀ a, a ≠ k → a ≠ k1 → W' a k = W a k1 - u * W a k := by
    intro a ha ha1; simp only [W', sigmaM_apply, Equiv.swap_apply_left, ha, if_true, if_false,
      false_and, Equiv.swap_apply_of_ne_of_ne ha ha1]; ring
  have E5 : ∀ a b, a ≠ k → a ≠ k1 → b ≠ k → b ≠ k1 → W' a b = W a b := by
    intro a b ha ha1 hb hb1; simp only [W', sigmaM_apply, ha, hb, if_false, false_and,
      Equiv.swap_apply_of_ne_of_ne ha ha1, Equiv.swap_apply_of_ne_of_ne hb hb1]; ring
  have E6 : W' k k1 = -u := by
    simp only [W', sigmaM_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, if_true,
      Ne.symm hne, if_false, and_false, hW.diag, hW.lower k1 k hkk1]; ring
  -- positions relative to `k`, `k1`
  have lt_iff : ∀ x : Fin n, x ≠ k → x ≠ k1 → (x < k ↔ x < k1) := by
    intro x hx hx1
    have h1 : x.val ≠ k.val := fun e => hx (Fin.ext e)
    have h2 : x.val ≠ k1.val := fun e => hx1 (Fin.ext e)
    rw [Fin.lt_def, Fin.lt_def]; omega
  have gt_iff : ∀ x : Fin n, x ≠ k → x ≠ k1 → (k < x ↔ k1 < x) := by
    intro x hx hx1
    have h1 : x.val ≠ k.val := fun e => hx (Fin.ext e)
    have h2 : x.val ≠ k1.val := fun e => hx1 (Fin.ext e)
    rw [Fin.lt_def, Fin.lt_def]; omega
  apply dGcd_eq_of_dvd
  intro c
  rw [dvd_dGcd_iff, dvd_dGcd_iff]
  by_cases hr : r = k
  · subst hr
    rw [Equiv.swap_apply_left]
    constructor
    · rintro ⟨hcol, hrow⟩
      have hu : c ∣ u := by have := hrow k1 hkk1; rw [E6] at this; exact (dvd_neg).1 this
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · by_cases hik : i = r
        · rw [hik]; exact hu
        · have hik' : i < r := by
            have : i.val < k1.val := hi; have : i.val ≠ r.val := fun e => hik (Fin.ext e)
            exact Fin.lt_def.2 (by omega)
          have := hcol i hik'
          rw [E4 i hik'.ne hi.ne] at this
          have h2 : c ∣ u * W i r := dvd_mul_of_dvd_left hu _
          have := dvd_add this h2; simpa using this
      · have hjk : r < j := lt_trans hkk1 hj
        have := hrow j hjk
        rw [E2 j hjk.ne' hj.ne'] at this
        have h2 : c ∣ u * W r j := dvd_mul_of_dvd_left hu _
        have := dvd_add this h2; simpa using this
    · rintro ⟨hcol, hrow⟩
      have hu : c ∣ u := hcol r hkk1
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · rw [E4 i hi.ne (lt_trans hi hkk1).ne]
        exact dvd_sub (hcol i (lt_trans hi hkk1)) (dvd_mul_of_dvd_left hu _)
      · by_cases hj1 : j = k1
        · rw [hj1, E6]; exact (dvd_neg).2 hu
        · have hj1' : k1 < j := by
            have : r.val < j.val := hj; have : j.val ≠ k1.val := fun e => hj1 (Fin.ext e)
            exact Fin.lt_def.2 (by omega)
          rw [E2 j hj.ne' hj1]
          exact dvd_sub (hrow j hj1') (dvd_mul_of_dvd_left hu _)
  by_cases hr1 : r = k1
  · subst hr1
    rw [Equiv.swap_apply_right]
    constructor
    · rintro ⟨hcol, hrow⟩
      have hu : c ∣ u := by have := hcol k hkk1; rw [E6] at this; exact (dvd_neg).1 this
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · rw [← E3 i hi.ne (lt_trans hi hkk1).ne]; exact hcol i (lt_trans hi hkk1)
      · by_cases hj1 : j = r
        · rw [hj1]; exact hu
        · have hj1' : r < j := by
            have : k.val < j.val := hj; have : j.val ≠ r.val := fun e => hj1 (Fin.ext e)
            exact Fin.lt_def.2 (by omega)
          rw [← E1 j hj.ne' hj1]; exact hrow j hj1'
    · rintro ⟨hcol, hrow⟩
      have hu : c ∣ u := hrow r hkk1
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · by_cases hik : i = k
        · rw [hik, E6]; exact (dvd_neg).2 hu
        · have hik' : i < k := by
            have : i.val < r.val := hi; have : i.val ≠ k.val := fun e => hik (Fin.ext e)
            exact Fin.lt_def.2 (by omega)
          rw [E3 i hik hi.ne]; exact hcol i hik'
      · rw [E1 j (lt_trans hkk1 hj).ne' hj.ne']; exact hrow j (lt_trans hkk1 hj)
  · rw [Equiv.swap_apply_of_ne_of_ne hr hr1]
    by_cases hrk : r < k
    · -- `k`, `k1` both follow `r`: only the row changes
      have hrk1 : r < k1 := lt_trans hrk hkk1
      constructor
      · rintro ⟨hcol, hrow⟩
        refine ⟨fun i hi => ?_, fun j hj => ?_⟩
        · have hik : i ≠ k := (lt_trans hi hrk).ne
          have hik1 : i ≠ k1 := (lt_trans hi hrk1).ne
          rw [← E5 i r hik hik1 hr hr1]; exact hcol i hi
        · by_cases hjk : j = k
          · have := hrow k1 hrk1
            rw [E3 r hr hr1] at this; rw [hjk]; exact this
          by_cases hjk1 : j = k1
          · have h1 := hrow k hrk
            have h2 := hrow k1 hrk1
            rw [E4 r hr hr1] at h1; rw [E3 r hr hr1] at h2
            rw [hjk1]
            have := dvd_add h1 (dvd_mul_of_dvd_right h2 u); simpa using this
          · rw [← E5 r j hr hr1 hjk hjk1]; exact hrow j hj
      · rintro ⟨hcol, hrow⟩
        refine ⟨fun i hi => ?_, fun j hj => ?_⟩
        · have hik : i ≠ k := (lt_trans hi hrk).ne
          have hik1 : i ≠ k1 := (lt_trans hi hrk1).ne
          rw [E5 i r hik hik1 hr hr1]; exact hcol i hi
        · by_cases hjk : j = k
          · rw [hjk, E4 r hr hr1]
            exact dvd_sub (hrow k1 hrk1) (dvd_mul_of_dvd_right (hrow k hrk) u)
          by_cases hjk1 : j = k1
          · rw [hjk1, E3 r hr hr1]; exact hrow k hrk
          · rw [E5 r j hr hr1 hjk hjk1]; exact hrow j hj
    · -- `k`, `k1` both precede `r`: only the column changes
      have hkr : k < r := by
        have : r.val ≠ k.val := fun e => hr (Fin.ext e)
        exact Fin.lt_def.2 (by have := Fin.le_def.1 (not_lt.1 hrk); omega)
      have hk1r : k1 < r := (gt_iff r hr hr1).1 hkr
      constructor
      · rintro ⟨hcol, hrow⟩
        refine ⟨fun i hi => ?_, fun j hj => ?_⟩
        · by_cases hik : i = k
          · have := hcol k1 hk1r
            rw [E1 r hr hr1] at this; rw [hik]; exact this
          by_cases hik1 : i = k1
          · have h1 := hcol k hkr
            have h2 := hcol k1 hk1r
            rw [E2 r hr hr1] at h1; rw [E1 r hr hr1] at h2
            rw [hik1]
            have := dvd_add h1 (dvd_mul_of_dvd_right h2 u); simpa using this
          · rw [← E5 i r hik hik1 hr hr1]; exact hcol i hi
        · have hjk : j ≠ k := (lt_trans hkr hj).ne'
          have hjk1 : j ≠ k1 := (lt_trans hk1r hj).ne'
          rw [← E5 r j hr hr1 hjk hjk1]; exact hrow j hj
      · rintro ⟨hcol, hrow⟩
        refine ⟨fun i hi => ?_, fun j hj => ?_⟩
        · by_cases hik : i = k
          · rw [hik, E2 r hr hr1]
            exact dvd_sub (hcol k1 hk1r) (dvd_mul_of_dvd_right (hcol k hkr) u)
          by_cases hik1 : i = k1
          · rw [hik1, E1 r hr hr1]; exact hcol k hkr
          · rw [E5 i r hik hik1 hr hr1]; exact hcol i hi
        · have hjk : j ≠ k := (lt_trans hkr hj).ne'
          have hjk1 : j ≠ k1 := (lt_trans hk1r hj).ne'
          rw [E5 r j hr hr1 hjk hjk1]; exact hrow j hj

lemma dMulti_sigmaM {W : Mat n} (hW : IsUnitri W) {k k1 : Fin n} (hk : k1.val = k.val + 1) :
    dMulti (sigmaM W k k1) = dMulti W := by
  unfold dMulti
  rw [show (dGcd (sigmaM W k k1)) = (dGcd W) ∘ (Equiv.swap k k1) from
    funext fun r => dGcd_sigmaM hW hk r, ← Multiset.map_map, Multiset.map_univ_val_equiv]

lemma dMulti_rhoM (W : Mat n) (i : Fin n) : dMulti (rhoM W i) = dMulti W := by
  unfold dMulti; simp only [dGcd_rhoM]

/-- **[FN, Prop 19.17]** If two unipotent upper triangular matrices lie in the same
`B_n^±`-orbit, then `𝐝(U) = 𝐝(U')`. -/
theorem fn_prop_19_17 {p q : Mat n × Equiv.Perm (Fin n)} (h : LOQOrbit p q) :
    dMulti p.1 = dMulti q.1 := by
  induction h with
  | rel a b hab =>
    cases hab with
    | sigma W o k k1 hW hk => exact (dMulti_sigmaM hW hk).symm
    | rho W o i hW => exact (dMulti_rhoM W i).symm
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

@[deprecated fn_prop_19_17 (since := "2026-12-08")] alias fn_prop_19_19 := fn_prop_19_17

/-- In particular the multiset of gcd's of the unipotent companion is an invariant of proper
mutations and wiggles ([FN, Obs 19.15, Prop 19.17] with [FN, Thm 19.1]). -/
theorem dMulti_pmClass {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    {q : Mat n × Equiv.Perm (Fin n)} (h : PMClass (B, o) q) :
    dMulti (companionAt B o) = dMulti (companionAt q.1 q.2) :=
  fn_prop_19_17 (fn_thm_19_1 hB h)

end QuiverMutation.COQ
