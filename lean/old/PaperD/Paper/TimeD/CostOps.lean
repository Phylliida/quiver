import QuiverMutation.Paper.TimeD.Cross

/-!
# Costs of the pieces of a crossing

Bounds for the costs of `combT`, `rowUpdC`, `colUpdC`, `vecUpdC`, `gapC`, `updC` in terms of bit lengths of the
operands, for any multiplication bill `mb` that is monotone (`MonoBill mb`).
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.LinAlg (bits addC subC)

variable {n : ℕ}

/-- A multiplication bill is monotone in both bit lengths. -/
def MonoBill (mb : ℕ → ℕ → ℕ) : Prop := ∀ a a' b b', a ≤ a' → b ≤ b' → mb a b ≤ mb a' b'

lemma monoBill_mulBill : MonoBill mulBill := fun _ _ _ _ ha hb => Nat.mul_le_mul ha hb

/-! ### Bit lengths -/

lemma bits_mul_le (a b : ℤ) : bits (a * b) ≤ bits a + bits b := by
  unfold bits; rw [Int.natAbs_mul]; exact LinAlg.size_mul_le _ _

lemma natAbs_lt_two_pow_bits (a : ℤ) : a.natAbs < 2 ^ bits a := Nat.lt_size_self _

lemma bits_le_of_natAbs_lt {a : ℤ} {k : ℕ} (h : a.natAbs < 2 ^ k) : bits a ≤ k := Nat.size_le.2 h

lemma bits_sub_le' (a b : ℤ) {m : ℕ} (ha : bits a ≤ m) (hb : bits b ≤ m) : bits (a - b) ≤ m + 1 := by
  apply bits_le_of_natAbs_lt
  have h1 := natAbs_lt_two_pow_bits a
  have h2 := natAbs_lt_two_pow_bits b
  have h3 : 2 ^ bits a ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) ha
  have h4 : 2 ^ bits b ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hb
  have h5 := Int.natAbs_sub_le a b
  rw [pow_succ]; omega

lemma bits_add_le' (a b : ℤ) {m : ℕ} (ha : bits a ≤ m) (hb : bits b ≤ m) : bits (a + b) ≤ m + 1 := by
  apply bits_le_of_natAbs_lt
  have h1 := natAbs_lt_two_pow_bits a
  have h2 := natAbs_lt_two_pow_bits b
  have h3 : 2 ^ bits a ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) ha
  have h4 : 2 ^ bits b ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hb
  have h5 := Int.natAbs_add_le a b
  rw [pow_succ]; omega

lemma bits_le_of_abs {a : ℤ} {H : ℕ} (h : |a| ≤ (H : ℤ)) : bits a ≤ Nat.size H := LinAlg.bits_le_size h

lemma bits_mono {a b : ℤ} (h : |a| ≤ |b|) : bits a ≤ bits b := by
  unfold bits; apply Nat.size_le_size
  have : (a.natAbs : ℤ) ≤ b.natAbs := by rw [Int.natCast_natAbs, Int.natCast_natAbs]; exact h
  exact_mod_cast this

@[simp] lemma bits_zero : bits 0 = 0 := rfl

lemma bits_ofNat_le (k : ℕ) : bits (k : ℤ) = Nat.size k := by simp [bits]

/-! ### Elementary costs -/

@[simp] lemma cost_mulT (mb : ℕ → ℕ → ℕ) (a b : ℤ) : (mulT mb a b).cost = mb (bits a + 1) (bits b + 1) := rfl
@[simp] lemma cost_divT (mb : ℕ → ℕ → ℕ) (a b : ℤ) : (divT mb a b).cost = mb (bits a + 1) (bits b + 1) := rfl
@[simp] lemma cost_ltT (a b : ℤ) : (ltT a b).cost = bits a + bits b + 1 := rfl
@[simp] lemma cost_eqT (a b : ℤ) : (eqT a b).cost = bits a + bits b + 1 := rfl
@[simp] lemma cost_famC (f : Fin n → Fin n → Costed ℤ) : (famC f).cost = ∑ i, ∑ j, (f i j).cost := rfl
@[simp] lemma cost_vecT (f : Fin n → Costed ℤ) : (vecT f).cost = ∑ i, (f i).cost := rfl

lemma cost_combT_le {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {α β x y : ℤ} {A X : ℕ} (hα : bits α ≤ A)
    (hβ : bits β ≤ A) (hx : bits x ≤ X) (hy : bits y ≤ X) :
    (combT mb α β x y).cost ≤ 2 * mb (A + 1) (X + 1) + 2 * (A + X) + 1 := by
  simp only [combT, Costed.cost_bind, cost_mulT, val_mulT, LinAlg.cost_subC]
  have h1 := hmb _ _ _ _ (Nat.add_le_add_right hα 1) (Nat.add_le_add_right hx 1)
  have h2 := hmb _ _ _ _ (Nat.add_le_add_right hβ 1) (Nat.add_le_add_right hy 1)
  have h3 := bits_mul_le α x
  have h4 := bits_mul_le β y
  omega

/-! ### Updates touching two labels -/

/-- The update changes only the labels `u` and `v`, with coefficients of at most `A` bits. -/
def UpdOK (upd : Upd n) (u v : Fin n) (A : ℕ) : Prop :=
  ∀ i α β p q, upd i = some (α, β, p, q) → (i = u ∨ i = v) ∧ bits α ≤ A ∧ bits β ≤ A

lemma sum_two_le {f : Fin n → ℕ} {u v : Fin n} {c : ℕ} (hf : ∀ i, i ≠ u → i ≠ v → f i = 0)
    (hc : ∀ i, f i ≤ c) : ∑ i, f i ≤ 2 * c := by
  classical
  have hsub : ∑ i ∈ ({u, v} : Finset (Fin n)), f i = ∑ i, f i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hf i hi.1 hi.2
  rw [← hsub]
  calc ∑ i ∈ ({u, v} : Finset (Fin n)), f i ≤ ∑ _i ∈ ({u, v} : Finset (Fin n)), c :=
        Finset.sum_le_sum fun i _ => hc i
    _ = ({u, v} : Finset (Fin n)).card * c := by simp
    _ ≤ 2 * c := Nat.mul_le_mul_right _ (Finset.card_le_two)

lemma cost_rowUpdC_le {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {upd : Upd n} {u v : Fin n} {A X : ℕ}
    (hu : UpdOK upd u v A) {M : Fin n → Fin n → ℤ} (hM : ∀ i j, bits (M i j) ≤ X) :
    (rowUpdC mb upd M).cost ≤ 2 * (n * (2 * mb (A + 1) (X + 1) + 2 * (A + X) + 1)) := by
  simp only [rowUpdC, cost_famC]
  apply sum_two_le (u := u) (v := v)
  · intro i hiu hiv
    rcases h : upd i with _ | ⟨α, β, p, q⟩
    · simp [h]
    · exact absurd ((hu i α β p q h).1) (by tauto)
  · intro i
    rcases h : upd i with _ | ⟨α, β, p, q⟩
    · simp [h]
    · obtain ⟨-, hα, hβ⟩ := hu i α β p q h
      simp only [h]
      calc ∑ j, (combT mb α β (M p j) (M q j)).cost ≤ ∑ _j : Fin n, (2 * mb (A + 1) (X + 1) + 2 * (A + X) + 1) :=
            Finset.sum_le_sum fun j _ => cost_combT_le hmb hα hβ (hM p j) (hM q j)
        _ = n * (2 * mb (A + 1) (X + 1) + 2 * (A + X) + 1) := by simp

lemma cost_colUpdC_le {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {upd : Upd n} {u v : Fin n} {A X : ℕ}
    (hu : UpdOK upd u v A) {M : Fin n → Fin n → ℤ} (hM : ∀ i j, bits (M i j) ≤ X) :
    (colUpdC mb upd M).cost ≤ 2 * (n * (2 * mb (A + 1) (X + 1) + 2 * (A + X) + 1)) := by
  simp only [colUpdC, cost_famC]
  rw [Finset.sum_comm]
  apply sum_two_le (u := u) (v := v)
  · intro j hju hjv
    rcases h : upd j with _ | ⟨α, β, p, q⟩
    · simp [h]
    · exact absurd ((hu j α β p q h).1) (by tauto)
  · intro j
    rcases h : upd j with _ | ⟨α, β, p, q⟩
    · simp [h]
    · obtain ⟨-, hα, hβ⟩ := hu j α β p q h
      simp only [h]
      calc ∑ i, (combT mb α β (M i p) (M i q)).cost ≤ ∑ _i : Fin n, (2 * mb (A + 1) (X + 1) + 2 * (A + X) + 1) :=
            Finset.sum_le_sum fun i _ => cost_combT_le hmb hα hβ (hM i p) (hM i q)
        _ = n * (2 * mb (A + 1) (X + 1) + 2 * (A + X) + 1) := by simp

lemma cost_vecUpdC_le {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {upd : Upd n} {u v : Fin n} {A X : ℕ}
    (hu : UpdOK upd u v A) {x : Fin n → ℤ} (hx : ∀ i, bits (x i) ≤ X) :
    (vecUpdC mb upd x).cost ≤ 2 * (2 * mb (A + 1) (X + 1) + 2 * (A + X) + 1) := by
  simp only [vecUpdC, cost_vecT]
  apply sum_two_le (u := u) (v := v)
  · intro i hiu hiv
    rcases h : upd i with _ | ⟨α, β, p, q⟩
    · simp [h]
    · exact absurd ((hu i α β p q h).1) (by tauto)
  · intro i
    rcases h : upd i with _ | ⟨α, β, p, q⟩
    · simp [h]
    · obtain ⟨-, hα, hβ⟩ := hu i α β p q h
      simp only [h]
      exact cost_combT_le hmb hα hβ (hx p) (hx q)

/-- Entries of a row update: at most `A + X + 1` bits. -/
lemma bits_rowUpd_le {upd : Upd n} {u v : Fin n} {A X : ℕ} (hu : UpdOK upd u v A)
    {M : Fin n → Fin n → ℤ} (hM : ∀ i j, bits (M i j) ≤ X) (i j : Fin n) : bits (rowUpd upd M i j) ≤ A + X + 1 := by
  simp only [rowUpd]
  rcases h : upd i with _ | ⟨α, β, p, q⟩
  · dsimp only; have := hM i j; omega
  · obtain ⟨-, hα, hβ⟩ := hu i α β p q h
    apply bits_sub_le'
    · exact (bits_mul_le _ _).trans (by have := hM p j; omega)
    · exact (bits_mul_le _ _).trans (by have := hM q j; omega)

lemma bits_colUpd_le {upd : Upd n} {u v : Fin n} {A X : ℕ} (hu : UpdOK upd u v A)
    {M : Fin n → Fin n → ℤ} (hM : ∀ i j, bits (M i j) ≤ X) (i j : Fin n) : bits (colUpd upd M i j) ≤ A + X + 1 := by
  simp only [colUpd]
  rcases h : upd j with _ | ⟨α, β, p, q⟩
  · dsimp only; have := hM i j; omega
  · obtain ⟨-, hα, hβ⟩ := hu j α β p q h
    apply bits_sub_le'
    · exact (bits_mul_le _ _).trans (by have := hM i p; omega)
    · exact (bits_mul_le _ _).trans (by have := hM i q; omega)

lemma bits_vecUpd_le {upd : Upd n} {u v : Fin n} {A X : ℕ} (hu : UpdOK upd u v A)
    {x : Fin n → ℤ} (hx : ∀ i, bits (x i) ≤ X) (i : Fin n) : bits (vecUpd upd x i) ≤ A + X + 1 := by
  simp only [vecUpd]
  rcases h : upd i with _ | ⟨α, β, p, q⟩
  · dsimp only; have := hx i; omega
  · obtain ⟨-, hα, hβ⟩ := hu i α β p q h
    apply bits_sub_le'
    · exact (bits_mul_le _ _).trans (by have := hx p; omega)
    · exact (bits_mul_le _ _).trans (by have := hx q; omega)

/-! ### The test (5.1) and the choice of the update -/

/-- The cost of the test (5.1): four multiplications, an addition and two comparisons. -/
lemma cost_gapC_le {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {a b c : ℤ} {Z K : ℕ} (ha : bits a ≤ Z)
    (hb : bits b ≤ Z) (hc : bits c ≤ K) :
    (gapC mb a b c).cost ≤ 4 * mb (Z + 2) (K + Z + 3) + 12 * (K + Z + 3) := by
  simp only [gapC, Costed.cost_bind, cost_ltT, cost_mulT, val_mulT, LinAlg.cost_addC, LinAlg.val_addC,
    Costed.cost_pure]
  have h1 := hmb (bits a + 1) (Z + 2) (bits c + 1) (K + Z + 3) (by omega) (by omega)
  have hac := bits_mul_le a c
  have h2 := hmb (bits b + 1) (Z + 2) (bits (a * c) + 1) (K + Z + 3) (by omega) (by omega)
  have h3 := hmb (bits a + 1) (Z + 2) (bits a + 1) (K + Z + 3) (by omega) (by omega)
  have h4 := hmb (bits b + 1) (Z + 2) (bits b + 1) (K + Z + 3) (by omega) (by omega)
  have haa := bits_mul_le a a
  have hbb := bits_mul_le b b
  have hbac := bits_mul_le b (a * c)
  have hs := bits_add_le' (a * a) (b * b) (m := 2 * Z) (by omega) (by omega)
  omega

lemma bits_two : bits 2 = 2 := rfl
lemma bits_one : bits 1 = 1 := rfl

/-- The cost of choosing the update (division or reflection), when `0 < a < b`. -/
lemma cost_updC_le {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {a b c : ℤ} {Z K : ℕ} (ha0 : 0 < a) (hab : a < b)
    (ha : bits a ≤ Z) (hb : bits b ≤ Z) (hc : bits c ≤ K) (u v : Fin n) :
    (updC mb a b c u v).cost ≤ mb (Z + 2) (K + Z + 3) + 10 * (K + Z + 3) := by
  have hbits_d : bits (b - a) ≤ Z := (bits_mono (by rw [abs_of_pos (by omega), abs_of_pos (by omega)]; omega)).trans hb
  have hk0 : 0 ≤ a / (b - a) := Int.ediv_nonneg ha0.le (by omega)
  have hka : a / (b - a) ≤ a := Int.ediv_le_self _ ha0.le
  have hbits_k : bits (a / (b - a)) ≤ Z :=
    (bits_mono (by rw [abs_of_nonneg hk0, abs_of_pos ha0]; exact hka)).trans ha
  have haa := bits_add_le' a a (m := Z) ha ha
  have hac := bits_mul_le a c
  have h1 := hmb (bits a + 1) (Z + 2) (bits (b - a) + 1) (K + Z + 3) (by omega) (by omega)
  have h2 := hmb (bits a + 1) (Z + 2) (bits c + 1) (K + Z + 3) (by omega) (by omega)
  unfold updC
  simp only [Costed.cost_bind, cost_eqT, LinAlg.cost_addC, cost_ltT, Costed.val_bind, val_eqT, LinAlg.val_addC,
    val_ltT, bits_two]
  split_ifs
  · simp only [Costed.cost_bind, LinAlg.cost_subC, LinAlg.val_subC, cost_divT, val_divT, LinAlg.cost_addC,
      LinAlg.val_addC, Costed.cost_pure, bits_one, bits_two]
    omega
  · simp only [Costed.cost_bind, cost_mulT, val_mulT, cost_ltT, Costed.cost_pure]
    omega

/-- The coefficients of a crossing that passes the test (5.1) are at most `h̄ + 2` in absolute value. -/
lemma updOf_ok {a b c : ℤ} {H : ℕ} (hg : gapOK a b c) (ha : 0 < a) (hc : 0 < c) (hbH : b ≤ H) (u v : Fin n) :
    UpdOK (updOf a b c u v) u v (Nat.size (H + 2)) := by
  have hab := hg.1
  have hcb : c ≤ b := by
    obtain ⟨-, hgap⟩ := hg
    by_contra h
    push Not at h
    have h1 : (b + 1) * a * b ≤ c * a * b := by
      apply mul_le_mul_of_nonneg_right _ (by omega)
      exact mul_le_mul_of_nonneg_right (by omega) (by omega)
    nlinarith
  have hk0 : 0 ≤ a / (b - a) := Int.ediv_nonneg ha.le (by omega)
  have hka : a / (b - a) ≤ a := Int.ediv_le_self _ ha.le
  have hb : ∀ x : ℤ, 0 ≤ x → x ≤ H + 2 → bits x ≤ Nat.size (H + 2) := fun x h0 h1 =>
    bits_le_of_abs (by rw [abs_of_nonneg h0]; push_cast; exact h1)
  intro i α β p q h
  unfold updOf at h
  split_ifs at h with hd
  · unfold divUpd at h
    split_ifs at h with hiv hiu
    · cases h; exact ⟨Or.inr hiv, hb _ (by omega) (by omega), hb _ (by omega) (by omega)⟩
    · cases h; exact ⟨Or.inl hiu, hb _ (by omega) (by omega), hb _ (by omega) (by omega)⟩
  · unfold reflUpd at h
    split_ifs at h with hiv he
    · cases h; exact ⟨Or.inr hiv, hb _ (by omega) (by omega), hb _ (by omega) (by omega)⟩
    · cases h; exact ⟨Or.inr hiv, hb _ (by omega) (by omega), hb _ (by omega) (by omega)⟩

lemma size_add_two_le {H : ℕ} (hH : 1 ≤ H) : Nat.size (H + 2) ≤ Nat.size H + 1 := by
  rw [Nat.size_le]
  have := Nat.lt_size_self H
  rw [pow_succ]; omega

end QuiverMutation.Paper
