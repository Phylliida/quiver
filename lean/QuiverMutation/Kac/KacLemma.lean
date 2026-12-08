import QuiverMutation.Gabriel.KacRoots

/-!
# Kac's lemma on the fundamental set (KAC-PROOF.md §5.1)

For a symmetric generalized Cartan matrix `S` and `β ∈ K` (the fundamental set):
* `kac_lemma`: if `0 ≤ γ ≤ β` and `γ` is not a rational multiple of `β`, then `(γ, β − γ) < 0`.
  Proof: with `t_i = γ_i/β_i`, `c_ij = S_ij β_i β_j`, `r_i = Σ_j c_ij = β_i (Sβ)_i ≤ 0`,
  `(γ, β−γ) = Σ_i r_i t_i(1−t_i) + ½ Σ_{i,j} c_ij (t_i − t_j)²` (`sos_identity`), and the support of `β` is
  connected.
* `kac_lemma_prim`: if moreover `β` is primitive and `0 ≠ γ ≠ β`, then `(γ, β − γ) ≤ −1`.
* `exists_primitive`: every `α ∈ K` is `m • β` with `m ≥ 1` and `β ∈ K` primitive.
-/

namespace QuiverMutation.KacThm

open Matrix Kac Gabriel

variable {n : ℕ}

/-- The sum-of-squares identity behind Kac's lemma. -/
lemma sos_identity (c : Fin n → Fin n → ℚ) (hc : ∀ i j, c i j = c j i) (t : Fin n → ℚ) :
    ∑ i, ∑ j, c i j * t i * (1 - t j) =
      ∑ i, (∑ j, c i j) * (t i * (1 - t i)) + (∑ i, ∑ j, c i j * (t i - t j) ^ 2) / 2 := by
  have h1 : ∑ i, ∑ j, c i j * t j ^ 2 = ∑ i, ∑ j, c i j * t i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hc]
  have e2 : ∑ i, ∑ j, c i j * (t i - t j) ^ 2 =
      2 * ∑ i, ∑ j, c i j * t i ^ 2 - 2 * ∑ i, ∑ j, c i j * t i * t j := by
    have : ∀ i j, c i j * (t i - t j) ^ 2 = c i j * t i ^ 2 + c i j * t j ^ 2 - 2 * (c i j * t i * t j) := by
      intro i j; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
    ring
  have e1 : ∑ i, (∑ j, c i j) * (t i * (1 - t i)) =
      ∑ i, ∑ j, c i j * t i - ∑ i, ∑ j, c i j * t i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have e0 : ∑ i, ∑ j, c i j * t i * (1 - t j) = ∑ i, ∑ j, c i j * t i - ∑ i, ∑ j, c i j * t i * t j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e0, e1, e2]
  ring

variable {S : Mat n} (hS : IsCartanLike S) (hneg : ∀ i j, i ≠ j → S i j ≤ 0)

include hS hneg in
/-- **Kac's lemma**: for `β ∈ K` and `0 ≤ γ ≤ β` not a rational multiple of `β`, `(γ, β − γ) < 0`. -/
theorem kac_lemma {β γ : Vec n} (hβ : IsFund S β) (h0 : ∀ i, 0 ≤ γ i) (h1 : ∀ i, γ i ≤ β i)
    (hnot : ¬ ∃ t : ℚ, ∀ i, (γ i : ℚ) = t * β i) : bil S γ (β - γ) < 0 := by
  set t : Fin n → ℚ := fun i => (γ i : ℚ) / β i
  set c : Fin n → Fin n → ℚ := fun i j => (S i j : ℚ) * β i * β j
  have hγt : ∀ i, (γ i : ℚ) = t i * β i := by
    intro i
    by_cases hb : β i = 0
    · have : γ i = 0 := le_antisymm (hb ▸ h1 i) (h0 i)
      simp [t, hb, this]
    · simp only [t]; field_simp
  have ht0 : ∀ i, 0 ≤ t i := fun i => div_nonneg (by exact_mod_cast h0 i) (by exact_mod_cast hβ.1 i)
  have ht1 : ∀ i, t i ≤ 1 := by
    intro i
    by_cases hb : β i = 0
    · simp [t, hb]
    · have hbpos : (0 : ℚ) < β i := by
        have := hβ.1 i; exact_mod_cast lt_of_le_of_ne this (Ne.symm hb)
      simp only [t]; rw [div_le_one hbpos]; exact_mod_cast h1 i
  have hbil : (bil S γ (β - γ) : ℚ) = ∑ i, ∑ j, c i j * t i * (1 - t j) := by
    simp only [bil, dotProduct, mulVec, Pi.sub_apply]
    push_cast
    rw [Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hγt i, show ((β j : ℚ) - γ j) = (1 - t j) * β j by rw [hγt j]; ring]
    simp only [c]; ring
  have hc : ∀ i j, c i j = c j i := fun i j => by simp only [c]; rw [hS.symm]; ring
  have hr : ∀ i, ∑ j, c i j ≤ 0 := by
    intro i
    have : ∑ j, c i j = (β i : ℚ) * (S *ᵥ β) i := by
      simp only [c, mulVec, dotProduct]; push_cast
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hβ.1 i) (by exact_mod_cast hβ.2.2.2 i)
  have hcij : ∀ i j, c i j * (t i - t j) ^ 2 ≤ 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      simp only [c]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (by exact_mod_cast hneg i j hij) (by exact_mod_cast hβ.1 i)) (by exact_mod_cast hβ.1 j)
  have hA : ∑ i, (∑ j, c i j) * (t i * (1 - t i)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (hr i)
      (mul_nonneg (ht0 i) (by linarith [ht1 i]))
  have hB : ∑ i, ∑ j, c i j * (t i - t j) ^ 2 ≤ 0 :=
    Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => hcij i j
  rw [← Int.cast_lt (R := ℚ), hbil, sos_identity c hc t]
  by_contra hge
  push Not at hge
  have hBz : ∑ i, ∑ j, c i j * (t i - t j) ^ 2 = 0 := by linarith
  have hterm : ∀ i j, c i j * (t i - t j) ^ 2 = 0 := by
    intro i j
    have h2 := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => Finset.sum_nonpos
      fun j _ => hcij i j)).1 hBz i (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hcij i j)).1 h2 j (Finset.mem_univ _)
  -- `t` is constant on the support
  obtain ⟨i0, hi0⟩ : ∃ i, β i ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hβ.2.1 (funext hcon)
  have hconst : ∀ j, β j ≠ 0 → t j = t i0 := by
    intro j hj
    have hrel := hβ.2.2.1 i0 j hi0 hj
    induction hrel with
    | refl => rfl
    | tail _ hab ih =>
      rename_i a b _
      obtain ⟨ha, hb, hSab⟩ := hab
      rw [← ih ha]
      have := hterm a b
      have hc0 : c a b ≠ 0 := by
        simp only [c]
        exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hSab) (by exact_mod_cast ha))
          (by exact_mod_cast hb)
      have := (mul_eq_zero.1 this).resolve_left hc0
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      linarith
  apply hnot
  refine ⟨t i0, fun i => ?_⟩
  by_cases hb : β i = 0
  · have : γ i = 0 := le_antisymm (hb ▸ h1 i) (h0 i)
    simp [hb, this]
  · rw [hγt i, hconst i hb]

/-- `β` is primitive: no integer `d > 1` divides all entries. -/
def Primitive (β : Vec n) : Prop := ∀ d : ℕ, 1 < d → ¬ ∀ i, (d : ℤ) ∣ β i

include hS hneg in
/-- **Kac's lemma, primitive form**: `(γ, β − γ) ≤ −1` for `β ∈ K` primitive and `0 ≠ γ ≠ β`,
`0 ≤ γ ≤ β`. -/
theorem kac_lemma_prim {β γ : Vec n} (hβ : IsFund S β) (hp : Primitive β) (h0 : ∀ i, 0 ≤ γ i)
    (h1 : ∀ i, γ i ≤ β i) (hγ0 : γ ≠ 0) (hγβ : γ ≠ β) : bil S γ (β - γ) ≤ -1 := by
  have := kac_lemma hS hneg hβ h0 h1 (by
    rintro ⟨t, ht⟩
    obtain ⟨i0, hi0⟩ : ∃ i, β i ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hβ.2.1 (funext hcon)
    have hb0 : (0 : ℚ) < β i0 := by exact_mod_cast lt_of_le_of_ne (hβ.1 i0) (Ne.symm hi0)
    by_cases hden : t.den = 1
    · -- `t` is an integer in `[0, 1]`
      have htint : t = (t.num : ℚ) := by
        rw [← Rat.num_div_den t, hden]; simp
      have h0' : (0 : ℚ) ≤ t * β i0 := by rw [← ht i0]; exact_mod_cast h0 i0
      have h1' : t * β i0 ≤ β i0 := by rw [← ht i0]; exact_mod_cast h1 i0
      have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_left h0' hb0
      have ht1 : t ≤ 1 := by nlinarith
      rw [htint] at ht0 ht1
      have hn0 : 0 ≤ t.num := by exact_mod_cast ht0
      have hn1 : t.num ≤ 1 := by exact_mod_cast ht1
      rcases (show t.num = 0 ∨ t.num = 1 by omega) with hn | hn
      · apply hγ0; funext i; have := ht i; rw [htint, hn] at this; simpa using this
      · apply hγβ; funext i; have := ht i; rw [htint, hn] at this; simpa using this
    · apply hp t.den (by have := t.den_pos; omega)
      intro i
      have hi := ht i
      have : (γ i : ℚ) * t.den = t.num * β i := by
        rw [hi, mul_right_comm, Rat.mul_den_eq_num]
      have hz : γ i * (t.den : ℤ) = t.num * β i := by exact_mod_cast this
      have hdvd : (t.den : ℤ) ∣ t.num * β i := ⟨γ i, by rw [← hz]; ring⟩
      exact Int.dvd_of_dvd_mul_right_of_gcd_one hdvd (by
        rw [Int.gcd_comm]; exact_mod_cast t.reduced))
  omega

/-- `(β, β) ≤ 0` on `K`. -/
lemma bil_self_nonpos_of_fund {β : Vec n} (hβ : IsFund S β) : bil S β β ≤ 0 := by
  rw [bil_eq_sum_mul]
  exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hβ.1 i) (hβ.2.2.2 i)

/-- Every element of `K` is a positive multiple of a primitive element of `K`. -/
theorem exists_primitive {α : Vec n} (hα : IsFund S α) :
    ∃ (m : ℕ) (β : Vec n), 0 < m ∧ IsFund S β ∧ Primitive β ∧ α = (m : ℤ) • β := by
  classical
  set g : ℕ := Finset.univ.gcd (fun i => (α i).toNat)
  have hαn : ∀ i, (α i : ℤ) = ((α i).toNat : ℤ) := fun i => (Int.toNat_of_nonneg (hα.1 i)).symm
  have hgd : ∀ i, (g : ℤ) ∣ α i := by
    intro i; rw [hαn i]; exact_mod_cast Finset.gcd_dvd (Finset.mem_univ i)
  obtain ⟨i0, hi0⟩ : ∃ i, α i ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hα.2.1 (funext hcon)
  have hg0 : g ≠ 0 := by
    intro h
    have := (Finset.gcd_eq_zero_iff.1 h) i0 (Finset.mem_univ _)
    apply hi0; rw [hαn i0, this]; rfl
  choose β hβ using hgd
  have hα' : α = (g : ℤ) • β := funext fun i => by rw [hβ i]; rfl
  have hgpos : (0 : ℤ) < g := by exact_mod_cast Nat.pos_of_ne_zero hg0
  refine ⟨g, β, Nat.pos_of_ne_zero hg0, ⟨fun i => ?_, fun h => ?_, ?_, fun i => ?_⟩, ?_, hα'⟩
  · have := hα.1 i; rw [hβ i] at this; exact nonneg_of_mul_nonneg_right this hgpos
  · apply hα.2.1; rw [hα', h, smul_zero]
  · have hsupp : ∀ a, α a ≠ 0 ↔ β a ≠ 0 := fun a => by
      rw [hβ a]; simp [hg0]
    intro i j hi hj
    have := hα.2.2.1 i j ((hsupp i).2 hi) ((hsupp j).2 hj)
    refine Relation.ReflTransGen.mono (fun a b hab => ?_) this
    exact ⟨(hsupp a).1 hab.1, (hsupp b).1 hab.2.1, hab.2.2⟩
  · have := hα.2.2.2 i
    rw [hα', mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
    exact nonpos_of_mul_nonpos_right this hgpos
  · intro d hd hall
    -- `d * g` divides every entry of `α`, so `d * g ∣ g`
    have hdg : ∀ i, (d * g : ℕ) ∣ (α i).toNat := by
      intro i
      obtain ⟨e, he⟩ := hall i
      have : (α i).toNat = d * g * e.toNat := by
        have hb : β i = d * e := he
        have hβnn : 0 ≤ e := by
          have h1 : 0 ≤ β i := by have := hα.1 i; rw [hβ i] at this; exact nonneg_of_mul_nonneg_right this hgpos
          rw [hb] at h1
          exact nonneg_of_mul_nonneg_right h1 (by exact_mod_cast (by omega : 0 < d))
        have : α i = (d * g * e.toNat : ℕ) := by
          rw [hβ i, hb]; push_cast; rw [Int.toNat_of_nonneg hβnn]; ring
        omega
      exact ⟨e.toNat, this⟩
    have : d * g ∣ g := Finset.dvd_gcd fun i _ => hdg i
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) this
    nlinarith [Nat.pos_of_ne_zero hg0]

end QuiverMutation.KacThm
