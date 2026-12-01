import QuiverMutation.Tang.GMat

/-!
# Mutating a set of pairwise non-adjacent vertices (sign-coherence counterexample, S1)

`docs/sign-coherence/ESC-COUNTEREXAMPLE-PROOF.md`, Step 1. If the vertices `ks` are pairwise non-adjacent, mutating
at all of them negates the entries incident to `ks` and adds up the corrections from the original entries
(`mutateSeq_indep`). The "profile" lemmas evaluate the four corrections of a block `(σ, ε) ∈ Fin 2 × Fin 2` with
the three identities `corr(−p, −q) = −corr(p, q)`, `corr(p, q) + corr(p, −q) = p|q|`, `corr(p, q) + corr(−p, q) = |p|q`.
-/

namespace SignCoherence

open QuiverMutation Tang

/-! ### The correction identities -/

theorem corr_add_corr_neg_left (p q : ℤ) : corr p q + corr (-p) q = |p| * q := by
  rw [corr_eq', corr_eq', neg_neg, ← pos_add_pos_neg p]; ring

/-- The sign `(−1)^s`. -/
def sg (s : Fin 2) : ℤ := if s = 0 then 1 else -1

@[simp] theorem sg_zero : sg 0 = 1 := rfl
@[simp] theorem sg_one : sg 1 = -1 := rfl

theorem sg_sq (s : Fin 2) : sg s * sg s = 1 := by
  fin_cases s <;> simp

theorem abs_sg (s : Fin 2) : |sg s| = 1 := by
  fin_cases s <;> simp

/-- Both rows and columns depend on `ε` through the sign `ε`: the corrections cancel. -/
theorem prof_ee {r c : Fin 2 → Fin 2 → ℤ} (a a' : Fin 2 → ℤ) (hr : ∀ s e, r s e = sg e * a s)
    (hc : ∀ s e, c s e = sg e * a' s) : ∑ s, ∑ e, corr (r s e) (c s e) = 0 := by
  simp only [hr, hc, Fin.sum_univ_two, sg_zero, sg_one, one_mul, neg_one_mul, corr_neg_neg]
  ring

/-- Both depend on `σ` only, through the sign `σ`: the corrections cancel. -/
theorem prof_ss {r c : Fin 2 → Fin 2 → ℤ} (b b' : ℤ) (hr : ∀ s e, r s e = sg s * b)
    (hc : ∀ s e, c s e = sg s * b') : ∑ s, ∑ e, corr (r s e) (c s e) = 0 := by
  simp only [hr, hc, Fin.sum_univ_two, sg_zero, sg_one, one_mul, neg_one_mul, corr_neg_neg]
  ring

/-- Row of `ε`-type, column of `σ`-type. -/
theorem prof_es {r c : Fin 2 → Fin 2 → ℤ} (a : Fin 2 → ℤ) (b' : ℤ) (hr : ∀ s e, r s e = sg e * a s)
    (hc : ∀ s e, c s e = sg s * b') : ∑ s, ∑ e, corr (r s e) (c s e) = b' * (|a 0| - |a 1|) := by
  simp only [hr, hc, Fin.sum_univ_two, sg_zero, sg_one, one_mul, neg_one_mul]
  rw [corr_add_corr_neg_left, corr_add_corr_neg_left]
  ring

/-- Row of `σ`-type, column of `ε`-type. -/
theorem prof_se {r c : Fin 2 → Fin 2 → ℤ} (b : ℤ) (a' : Fin 2 → ℤ) (hr : ∀ s e, r s e = sg s * b)
    (hc : ∀ s e, c s e = sg e * a' s) : ∑ s, ∑ e, corr (r s e) (c s e) = b * (|a' 0| - |a' 1|) := by
  simp only [hr, hc, Fin.sum_univ_two, sg_zero, sg_one, one_mul, neg_one_mul]
  rw [corr_add_corr_neg, corr_add_corr_neg]
  ring

/-! ### Mutating pairwise non-adjacent vertices -/

variable {n : ℕ}

theorem mutate_eq_corr (k : Fin n) (B : Mat n) (i j : Fin n) :
    mutate k B i j = if i = k ∨ j = k then -B i j else B i j + corr (B i k) (B k j) :=
  gmutate_apply k B i j

/-- **Mutating pairwise non-adjacent vertices**: the incident entries are negated, the others receive the sum of
the corrections computed from the original entries. -/
theorem mutateSeq_indep : ∀ (ks : List (Fin n)) (B : Mat n), ks.Nodup → (∀ a ∈ ks, ∀ b ∈ ks, B a b = 0) →
    ∀ x y, mutateSeq ks B x y =
      if x ∈ ks ∨ y ∈ ks then -B x y else B x y + (ks.map fun k => corr (B x k) (B k y)).sum
  | [], B, _, _, x, y => by simp [mutateSeq]
  | k :: ks, B, hnd, hz, x, y => by
    have hkks : k ∉ ks := (List.nodup_cons.1 hnd).1
    have hnd' : ks.Nodup := (List.nodup_cons.1 hnd).2
    have hz0 : ∀ a ∈ k :: ks, ∀ b ∈ k :: ks, B a b = 0 := hz
    have hz' : ∀ a ∈ ks, ∀ b ∈ ks, mutate k B a b = 0 := by
      intro a ha b hb
      have hak : a ≠ k := fun h => hkks (h ▸ ha)
      have hbk : b ≠ k := fun h => hkks (h ▸ hb)
      rw [mutate_eq_corr, if_neg (by tauto), hz0 a (by simp [ha]) b (by simp [hb]),
        hz0 a (by simp [ha]) k (by simp), corr_zero_left, add_zero]
    have hstep : mutateSeq (k :: ks) B = mutateSeq ks (mutate k B) := rfl
    rw [hstep, mutateSeq_indep ks (mutate k B) hnd' hz' x y]
    by_cases hxy : x ∈ ks ∨ y ∈ ks
    · rw [if_pos hxy, if_pos (by simp; tauto)]
      congr 1
      rw [mutate_eq_corr]
      by_cases hk : x = k ∨ y = k
      · rw [if_pos hk]
        have : B x y = 0 := by
          rcases hk with rfl | rfl
          · rcases hxy with h | h
            · exact absurd h hkks
            · exact hz0 _ (by simp) y (by simp [h])
          · rcases hxy with h | h
            · exact hz0 x (by simp [h]) _ (by simp)
            · exact absurd h hkks
        rw [this, neg_zero]
      · rw [if_neg hk]
        rcases hxy with h | h
        · rw [hz0 x (by simp [h]) k (by simp), corr_zero_left, add_zero]
        · rw [hz0 k (by simp) y (by simp [h]), corr_zero_right, add_zero]
    · push_neg at hxy
      rw [if_neg (by tauto)]
      by_cases hxk : x = k
      · subst hxk
        rw [if_pos (by simp), mutate_apply_k_left]
        have : (ks.map fun k' => corr (mutate x B x k') (mutate x B k' y)).sum = 0 := by
          refine List.sum_eq_zero fun c hc => ?_
          obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hc
          rw [mutate_apply_k_left, hz0 x (by simp) k' (by simp [hk']), neg_zero, corr_zero_left]
        rw [this, add_zero]
      by_cases hyk : y = k
      · subst hyk
        rw [if_pos (by simp), mutate_apply_k_right]
        have : (ks.map fun k' => corr (mutate y B x k') (mutate y B k' y)).sum = 0 := by
          refine List.sum_eq_zero fun c hc => ?_
          obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hc
          rw [mutate_apply_k_right, hz0 k' (by simp [hk']) y (by simp), neg_zero, corr_zero_right]
        rw [this, add_zero]
      rw [if_neg (by simp [hxk, hyk, hxy.1, hxy.2]), mutate_eq_corr, if_neg (by tauto), List.map_cons,
        List.sum_cons]
      have : (ks.map fun k' => corr (mutate k B x k') (mutate k B k' y)) =
          ks.map fun k' => corr (B x k') (B k' y) := by
        refine List.map_congr_left fun k' hk' => ?_
        have hk'k : k' ≠ k := fun h => hkks (h ▸ hk')
        rw [mutate_eq_corr, if_neg (by tauto), mutate_eq_corr k B k' y, if_neg (by tauto),
          hz0 k (by simp) k' (by simp [hk']), corr_zero_right, add_zero,
          hz0 k' (by simp [hk']) k (by simp), corr_zero_left, add_zero]
      rw [this]
      ring

end SignCoherence
