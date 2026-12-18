import QuiverMutation.Paper.Descent.Defs

/-!
# Paper §5.2: Lemma 5.5 (the crossing table)

`crossU_ne`, `crossCand_*`: the shape of a crossing; `int_table`: the integer arithmetic;
`lemma_5_5`: the paper statement for a crossing that does not fail.
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.DyadicDescent (bitLen bitLen_mono bitLen_lt_of_two_mul_le bitLen_bounds bitLen_pos)

variable {n : ℕ}

/-! ### The shape of a crossing -/

section Shape

variable (U : Mat n) (w : Vec n) (st : DState n) {p q : Fin n}

lemma crossU_ne_crossV (hpq : p ≠ q) : crossU w st p q ≠ crossV w st p q := by
  unfold crossU crossV; split_ifs <;> [exact hpq.symm; exact hpq]

lemma crossUV_cases : (crossU w st p q = p ∧ crossV w st p q = q) ∨ (crossU w st p q = q ∧ crossV w st p q = p) := by
  unfold crossU crossV; split_ifs <;> simp

lemma ht_crossU_le : st.ht w (crossU w st p q) ≤ st.ht w (crossV w st p q) := by
  unfold crossU crossV; split_ifs with h <;> omega

lemma con_comm (a b : Fin n) : st.con U a b = st.con U b a := pair_comm U _ _

lemma con_crossUV : st.con U (crossU w st p q) (crossV w st p q) = st.con U p q := by
  rcases crossUV_cases w st (p := p) (q := q) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  exact con_comm U st q p

lemma ht_update (st : DState n) (f : Fin n → Vec n) (ℓ : Fin n) :
    ({ slot := st.slot, v := f } : DState n).ht w ℓ = w ⬝ᵥ f ℓ := rfl

end Shape

section Heights

variable {U : Mat n} {w : Vec n} {st : DState n} {u v : Fin n}

/-- New vectors of a division. -/
lemma crossVecs_div (huv : u ≠ v) (hd : IsDiv (st.ht w u) (st.ht w v) (st.con U u v)) :
    crossVecs U w st u v = Function.update (Function.update st.v u
      (((st.ht w u) / (st.ht w v - st.ht w u) + 1) • st.v u -
        (st.ht w u / (st.ht w v - st.ht w u)) • st.v v)) v
      ((st.ht w u / (st.ht w v - st.ht w u) + 1) • st.v v -
        (st.ht w u / (st.ht w v - st.ht w u) + 2) • st.v u) := by
  simp only [crossVecs, if_pos hd]

lemma crossVecs_refl (hd : ¬ IsDiv (st.ht w u) (st.ht w v) (st.con U u v)) :
    crossVecs U w st u v = Function.update st.v v
      (eta (st.ht w u) (st.ht w v) (st.con U u v) • (st.v v - st.con U u v • st.v u)) := by
  simp only [crossVecs, if_neg hd]

lemma dot_comb (x y : Vec n) (α β : ℤ) : w ⬝ᵥ (α • x - β • y) = α * (w ⬝ᵥ x) - β * (w ⬝ᵥ y) := by
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- Heights after the vector update of a crossing: `(a', b')` and the other labels unchanged. -/
lemma crossVecs_heights (huv : u ≠ v) :
    let a := st.ht w u
    let b := st.ht w v
    let c := st.con U u v
    let f := crossVecs U w st u v
    (IsDiv a b c → w ⬝ᵥ f u = (a / (b - a) + 1) * a - a / (b - a) * b ∧
        w ⬝ᵥ f v = (a / (b - a) + 1) * b - (a / (b - a) + 2) * a) ∧
    (¬ IsDiv a b c → w ⬝ᵥ f u = a ∧ w ⬝ᵥ f v = eta a b c * (b - c * a)) ∧
    (∀ ℓ, ℓ ≠ u → ℓ ≠ v → f ℓ = st.v ℓ) := by
  intro a b c f
  refine ⟨fun hd => ?_, fun hd => ?_, fun ℓ h1 h2 => ?_⟩
  · simp only [f, crossVecs_div huv hd, Function.update_self, Function.update_of_ne huv, dot_comb]
    exact ⟨rfl, rfl⟩
  · simp only [f, crossVecs_refl hd, Function.update_self, Function.update_of_ne huv]
    refine ⟨rfl, ?_⟩
    rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul]; rfl
  · by_cases hd : IsDiv a b c
    · simp only [f, crossVecs_div huv hd, Function.update_of_ne h1, Function.update_of_ne h2]
    · simp only [f, crossVecs_refl hd, Function.update_of_ne h2]

end Heights

/-! ### The integer table -/

section Int

variable {a b c a' b' : ℤ}

/-- The integer content of Lemma 5.5, for a crossing that passes (5.1) with `c > 0` and positive new
heights. -/
theorem int_table (ha : 0 < a) (hc : 0 < c) (hg : gapOK a b c) :
    (IsDiv a b c → a' = (a / (b - a) + 1) * a - a / (b - a) * b →
      b' = (a / (b - a) + 1) * b - (a / (b - a) + 2) * a → 0 < b' →
      a' = a % (b - a) ∧ a' < a ∧ b' ≤ b - a ∧ 2 * (b - a) < b ∧ bitLen b' < bitLen b) ∧
    (¬ IsDiv a b c → eta a b c = -1 → b' = eta a b c * (b - c * a) → 0 < b' →
      3 ≤ c ∧ b' = c * a - b ∧ 2 * b' < a ∧ 2 * a < b ∧ bitLen b' < bitLen b) ∧
    (¬ IsDiv a b c → eta a b c = 1 → b' = eta a b c * (b - c * a) →
      b' = b - c * a ∧ b' < b ∧ (¬ bitLen b' < bitLen b → bitLen a < bitLen b)) := by
  obtain ⟨hab, hgap⟩ := hg
  refine ⟨fun hd ha' hb' hb'0 => ?_, fun hd he hb' hb'0 => ?_, fun hd he hb' => ?_⟩
  · obtain ⟨rfl, h2a⟩ := hd
    have h := Int.ediv_add_emod a (b - a)
    have hm0 : 0 ≤ a % (b - a) := Int.emod_nonneg _ (by omega)
    have hm1 : a % (b - a) < b - a := Int.emod_lt_of_pos _ (by omega)
    have ha'm : a' = a % (b - a) := by rw [ha']; nlinarith
    have hb'm : b' = (b - a) - a % (b - a) := by rw [hb']; nlinarith
    refine ⟨ha'm, by omega, by omega, by omega, bitLen_lt_of_two_mul_le hb'0 (by omega)⟩
  · have hη : ¬ c * a < b := by
      intro h; simp [eta, h] at he
    rw [he] at hb'
    have hb'e : b' = c * a - b := by rw [hb']; ring
    have hc3 : 3 ≤ c := by
      by_contra h3
      have : c = 1 ∨ c = 2 := by omega
      rcases this with rfl | rfl
      · omega
      · have : ¬ b < 2 * a := fun h => hd ⟨rfl, h⟩
        omega
    have h2a : 2 * a < b := by
      by_contra h2
      push_neg at h2
      nlinarith [mul_le_mul_of_nonneg_left hc3 (show 0 ≤ a * b by nlinarith)]
    have hyb : b' * b < a * a := by rw [hb'e]; nlinarith
    have hya : 2 * b' < a := by nlinarith
    exact ⟨hc3, hb'e, hya, h2a, bitLen_lt_of_two_mul_le hb'0 (by omega)⟩
  · have hη : c * a < b := by
      by_contra h; simp [eta, h] at he
    rw [he, one_mul] at hb'
    have hca : 0 < c * a := mul_pos hc ha
    refine ⟨hb', by omega, fun hno => ?_⟩
    have hpos : 0 < b' := by omega
    have hbb : bitLen b' = bitLen b := by
      have := bitLen_mono (le_of_lt hpos) (show b' ≤ b by omega); omega
    obtain ⟨hb1, -⟩ := bitLen_bounds hpos
    obtain ⟨-, hb2⟩ := bitLen_bounds (show 0 < b by omega)
    have hbpos := bitLen_pos (show 0 < b by omega)
    rw [hbb] at hb1
    have hsplit : (2 : ℤ) ^ bitLen b = 2 * 2 ^ (bitLen b - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hca' : c * a < 2 ^ (bitLen b - 1) := by rw [hb'] at hb1; linarith
    have ha' : a < 2 ^ (bitLen b - 1) := by nlinarith
    have := (bitLen_lt_of_two_mul_le ha (show 2 * a ≤ 2 ^ bitLen b by
      rw [hsplit]; linarith))
    -- `bitLen a ≤ bitLen b - 1`
    have hle : bitLen a ≤ bitLen b - 1 := by
      unfold bitLen at ha' ⊢
      apply Nat.size_le.2
      have h' : ((a.natAbs : ℤ)) < ((2 ^ (Nat.size b.natAbs - 1) : ℕ) : ℤ) := by
        push_cast; rw [abs_of_pos ha]; exact ha'
      exact_mod_cast h'
    omega

end Int

/-! ### Lemma 5.5 -/

/-- Unfolding a crossing that does not fail. -/
lemma crossing_some {U : Mat n} {w : Vec n} {st st' : DState n} {p q : Fin n}
    (h : crossing U w st p q = some st') :
    gapOK (st.ht w (crossU w st p q)) (st.ht w (crossV w st p q))
        (st.con U (crossU w st p q) (crossV w st p q)) ∧
      st' = crossCand U w st p q ∧ 0 < st'.ht w (crossU w st p q) ∧ 0 < st'.ht w (crossV w st p q) := by
  unfold crossing at h
  split_ifs at h with h1 h2
  · cases h; exact ⟨h1, rfl, h2.1, h2.2⟩

/-- **Lemma 5.5** (`lem:table`, crossing table). Consider a crossing of the neighbours `p, q` (contact
`c > 0`) that does not fail, with `u, v, a, b, c` as in Definition 5.1 and new heights `a'` of `u`, `b'` of
`v`. (a) In a division, `a' = a mod (b-a) < a` and `b' ≤ b-a < b/2`, so the bit length of `b` decreases.
(b) In a reflection with `η = -1`, `c ≥ 3`, `a' = a` and `b' = ca - b < a/2 < b/4`, so the bit length of `b`
decreases. (c) In a reflection with `η = +1`, `a' = a` and `b' = b - ca < b`; if no bit length decreases,
then `bl(a) < bl(b)`. In particular heights never increase, and a crossing that decreases no bit length is a
reflection with `η = +1` that changes only the vector of the label with the strictly larger bit length. -/
theorem lemma_5_5 {U : Mat n} {w : Vec n} {st st' : DState n} {p q : Fin n} (hpq : p ≠ q)
    (hc : 0 < st.con U p q) (h : crossing U w st p q = some st') :
    let u := crossU w st p q
    let v := crossV w st p q
    let a := st.ht w u
    let b := st.ht w v
    let c := st.con U u v
    let a' := st'.ht w u
    let b' := st'.ht w v
    (IsDiv a b c → a' = a % (b - a) ∧ a' < a ∧ b' ≤ b - a ∧ 2 * (b - a) < b ∧ bitLen b' < bitLen b) ∧
    (¬ IsDiv a b c → eta a b c = -1 →
      3 ≤ c ∧ a' = a ∧ b' = c * a - b ∧ 2 * b' < a ∧ 2 * a < b ∧ bitLen b' < bitLen b) ∧
    (¬ IsDiv a b c → eta a b c = 1 →
      a' = a ∧ b' = b - c * a ∧ b' < b ∧ (¬ BitLoss w st st' → bitLen a < bitLen b)) ∧
    (∀ ℓ, st'.ht w ℓ ≤ st.ht w ℓ) ∧
    (¬ BitLoss w st st' → ¬ IsDiv a b c ∧ eta a b c = 1 ∧
      st'.v = Function.update st.v v (st.v v - c • st.v u) ∧ bitLen a < bitLen b) := by
  intro u v a b c a' b'
  obtain ⟨hg, rfl, hpa, hpb⟩ := crossing_some h
  have huv : u ≠ v := crossU_ne_crossV w st hpq
  have hc' : 0 < c := by simp only [c, u, v, con_crossUV]; exact hc
  obtain ⟨hD, hR, hO⟩ := crossVecs_heights (U := U) (w := w) (st := st) huv
  have hcv : (crossCand U w st p q).v = crossVecs U w st u v := rfl
  have ha'e : a' = w ⬝ᵥ crossVecs U w st u v u := rfl
  have hb'e : b' = w ⬝ᵥ crossVecs U w st u v v := rfl
  have ha0 : 0 < a := by
    by_cases hd : IsDiv a b c
    · have h1 : b < 2 * a := hd.2
      have h2 : a < b := hg.1
      omega
    · have e : a' = a := by rw [ha'e]; exact (hR hd).1
      rw [← e]; exact hpa
  obtain ⟨T1, T2, T3⟩ := int_table (a' := a') (b' := b') ha0 hc' hg
  have hab : a < b := hg.1
  -- heights never increase
  have hmono : ∀ ℓ, (crossCand U w st p q).ht w ℓ ≤ st.ht w ℓ := by
    intro ℓ
    by_cases hlu : ℓ = u
    · subst hlu
      by_cases hd : IsDiv a b c
      · have := (T1 hd (by rw [ha'e]; exact (hD hd).1) (by rw [hb'e]; exact (hD hd).2) hpb).2.1
        exact le_of_lt this
      · show a' ≤ a; rw [ha'e, (hR hd).1]
    · by_cases hlv : ℓ = v
      · subst hlv
        show b' ≤ b
        by_cases hd : IsDiv a b c
        · have := (T1 hd (by rw [ha'e]; exact (hD hd).1) (by rw [hb'e]; exact (hD hd).2) hpb)
          omega
        · by_cases he : eta a b c = 1
          · exact le_of_lt (T3 hd he (by rw [hb'e]; exact (hR hd).2)).2.1
          · have he' : eta a b c = -1 := by unfold eta; split_ifs <;> simp_all [eta]
            have := T2 hd he' (by rw [hb'e]; exact (hR hd).2) hpb
            omega
      · show w ⬝ᵥ crossVecs U w st u v ℓ ≤ _; rw [hO ℓ hlu hlv]; rfl
  refine ⟨fun hd => ?_, fun hd he => ?_, fun hd he => ?_, hmono, fun hno => ?_⟩
  · exact T1 hd (by rw [ha'e]; exact (hD hd).1) (by rw [hb'e]; exact (hD hd).2) hpb
  · have := T2 hd he (by rw [hb'e]; exact (hR hd).2) hpb
    exact ⟨this.1, by rw [ha'e]; exact (hR hd).1, this.2⟩
  · have := T3 hd he (by rw [hb'e]; exact (hR hd).2)
    refine ⟨by rw [ha'e]; exact (hR hd).1, this.1, this.2.1, fun hno => this.2.2 fun hl => hno ⟨v, hl⟩⟩
  · have hnd : ¬ IsDiv a b c := fun hd =>
      hno ⟨v, (T1 hd (by rw [ha'e]; exact (hD hd).1) (by rw [hb'e]; exact (hD hd).2) hpb).2.2.2.2⟩
    have he : eta a b c = 1 := by
      by_contra he
      have he' : eta a b c = -1 := by unfold eta at he ⊢; split_ifs at he ⊢ <;> simp_all
      exact hno ⟨v, (T2 hnd he' (by rw [hb'e]; exact (hR hnd).2) hpb).2.2.2.2⟩
    refine ⟨hnd, he, ?_, (T3 hnd he (by rw [hb'e]; exact (hR hnd).2)).2.2 fun hl => hno ⟨v, hl⟩⟩
    rw [hcv, crossVecs_refl hnd, he, one_smul]

end QuiverMutation.Paper
