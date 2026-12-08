import QuiverMutation.TangNP.Rows

/-!
# The defect ping-pong (Tang §9, "The exact cover condition")

Tang (hexagon:2611.00163), §9: the normalized defects `ℓ_R/(2aM)`, indexed by the `K`-subsets `R` of the
controls, transform under a traversal at `S` by `ℓ'_R = ℓ_R + (a²(K-|R∩S|) - 2)ℓ_S`. "If a vector of
normalized defects starts in `[-K,K]` and its coordinate at `S` is nonzero, the move at `S` makes every
other coordinate have that coordinate's old sign and magnitude at least `a²-2-K > K` ... Thus any
reduced word after its first active letter remains outside the box." and "Canceling equal consecutive
normalized traversals preserves the endpoint and odd parity."

* `Lmap h K S`: the linear map of a traversal (with `a² = 4h²`), `Lmap_Lmap`: it is an involution.
* `LW`: the composite along a word; `reduce_word`: cancel adjacent equal letters (`Red`), keeping
  the composite and the parity of the length.
* **`pingpong`**: a reduced nonempty word whose first letter has a nonzero coordinate sends any vector
  of the box `[-K, K]` outside the box.
-/

namespace TangNP

variable {m : ℕ}

/-- Tang's traversal map on defect vectors (`a = 2h`). -/
def Lmap (h : ℤ) (K : ℕ) (S : Finset (Fin m)) (x : Finset (Fin m) → ℤ) : Finset (Fin m) → ℤ :=
  fun R => x R + (4 * h ^ 2 * ((K : ℤ) - (R ∩ S).card) - 2) * x S

lemma Lmap_self (h : ℤ) {K : ℕ} {S : Finset (Fin m)} (hS : S.card = K) (x : Finset (Fin m) → ℤ) :
    Lmap h K S x S = -x S := by
  simp only [Lmap, Finset.inter_self, hS, sub_self, mul_zero, zero_sub]; ring

lemma Lmap_Lmap (h : ℤ) {K : ℕ} {S : Finset (Fin m)} (hS : S.card = K) (x : Finset (Fin m) → ℤ) :
    Lmap h K S (Lmap h K S x) = x := by
  funext R
  have := Lmap_self h hS x
  simp only [Lmap] at this ⊢
  rw [this]; ring

/-- The composite along a word (letters applied left to right). -/
def LW (h : ℤ) (K : ℕ) (w : List (Finset (Fin m))) (x : Finset (Fin m) → ℤ) :
    Finset (Fin m) → ℤ := w.foldl (fun x S => Lmap h K S x) x

@[simp] lemma LW_nil (h : ℤ) (K : ℕ) (x : Finset (Fin m) → ℤ) : LW h K [] x = x := rfl

@[simp] lemma LW_cons (h : ℤ) (K : ℕ) (S : Finset (Fin m)) (w : List (Finset (Fin m)))
    (x : Finset (Fin m) → ℤ) : LW h K (S :: w) x = LW h K w (Lmap h K S x) := rfl

lemma LW_append (h : ℤ) (K : ℕ) (a b : List (Finset (Fin m))) (x : Finset (Fin m) → ℤ) :
    LW h K (a ++ b) x = LW h K b (LW h K a x) := by
  simp [LW, List.foldl_append]

/-- No two adjacent letters are equal. -/
def Red {α : Type*} : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => a ≠ b ∧ Red (b :: l)

lemma not_red {α : Type*} : ∀ w : List α, ¬ Red w → ∃ a S b, w = a ++ S :: S :: b
  | [], h => absurd trivial h
  | [_], h => absurd trivial h
  | a :: b :: l, h => by
    simp only [Red, not_and_or, not_not] at h
    rcases h with h | h
    · exact ⟨[], a, l, by rw [h]; rfl⟩
    · obtain ⟨a', S, b', he⟩ := not_red (b :: l) h
      exact ⟨a :: a', S, b', by rw [he]; rfl⟩

/-- **Cancel adjacent equal traversals** (Tang: "Canceling equal consecutive normalized traversals
preserves the endpoint and odd parity"). -/
theorem reduce_word (h : ℤ) (K : ℕ) :
    ∀ (n : ℕ) (w : List (Finset (Fin m))), w.length ≤ n → (∀ S ∈ w, S.card = K) →
      ∃ w', Red w' ∧ w'.length % 2 = w.length % 2 ∧ (∀ S ∈ w', S.card = K) ∧
        ∀ x, LW h K w' x = LW h K w x := by
  intro n
  induction n with
  | zero =>
    intro w hw _
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)]
    exact ⟨[], trivial, rfl, by simp, fun _ => rfl⟩
  | succ n ih =>
    intro w hw hK
    by_cases hr : Red w
    · exact ⟨w, hr, rfl, hK, fun _ => rfl⟩
    obtain ⟨a, S, b, rfl⟩ := not_red w hr
    have hS : S.card = K := hK S (by simp)
    obtain ⟨w', h1, h2, h3, h4⟩ := ih (a ++ b) (by simp at hw ⊢; omega)
      (fun T hT => hK T (by simp at hT ⊢; tauto))
    refine ⟨w', h1, ?_, h3, fun x => ?_⟩
    · rw [h2]; simp; omega
    · rw [h4, LW_append, LW_append]
      simp only [LW_cons, LW_nil]
      rw [Lmap_Lmap h hS]

lemma card_inter_le {K : ℕ} {R S : Finset (Fin m)} (hR : R.card = K) (hS : S.card = K) (hne : R ≠ S) :
    ((R ∩ S).card : ℤ) ≤ K - 1 := by
  have h1 : (R ∩ S).card ≤ K := hR ▸ Finset.card_le_card Finset.inter_subset_left
  have h2 : (R ∩ S).card ≠ K := by
    intro he
    have e1 : R ∩ S = R := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have e2 : R ∩ S = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (e1.symm.trans e2)
  have : (R ∩ S).card ≤ K - 1 := by omega
  have hK : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · subst h0; omega
    · exact h0
  push_cast [Nat.cast_sub hK] at this ⊢
  exact_mod_cast this

/-- The ping-pong invariant: all coordinates off the exceptional `S` have the common sign `ε`, and
magnitude larger than `K` and than the exceptional magnitude. -/
def PPInv (K : ℕ) (y : Finset (Fin m) → ℤ) (S : Finset (Fin m)) (ε : ℤ) : Prop :=
  ∀ R, R.card = K → R ≠ S → |y S| < ε * y R ∧ (K : ℤ) < ε * y R

lemma pp_step {h : ℤ} {K : ℕ} (hc : (2 : ℤ) ≤ 4 * h ^ 2 - 2) {y : Finset (Fin m) → ℤ}
    {S S' : Finset (Fin m)} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hS' : S'.card = K)
    (hS : S.card = K) (hne : S' ≠ S) (hI : PPInv K y S ε) : PPInv K (Lmap h K S' y) S' ε := by
  obtain ⟨hX1, hX2⟩ := hI S' hS' hne
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have habs : |y S'| = ε * y S' := by
    rcases hε with rfl | rfl
    · simp only [one_mul] at hX2 ⊢; exact abs_of_pos (by linarith)
    · simp only [neg_one_mul] at hX2 ⊢; exact abs_of_neg (by linarith)
  intro R hR hRS'
  rw [Lmap_self h hS', abs_neg, habs]
  have hc' : 4 * h ^ 2 - 2 ≤ 4 * h ^ 2 * ((K : ℤ) - (R ∩ S').card) - 2 := by
    have := card_inter_le hR hS' hRS'
    nlinarith [sq_nonneg h]
  set c := 4 * h ^ 2 * ((K : ℤ) - (R ∩ S').card) - 2
  have hexp : ε * Lmap h K S' y R = ε * y R + c * (ε * y S') := by simp only [Lmap, c]; ring
  rw [hexp]
  have hX : 0 < ε * y S' := by linarith
  by_cases hRS : R = S
  · subst hRS
    have hyS : -|y R| ≤ ε * y R := by
      rcases hε with rfl | rfl
      · simp only [one_mul]; exact neg_abs_le _
      · simp only [neg_one_mul]; linarith [neg_abs_le (-y R), abs_neg (y R)]
    constructor <;> nlinarith
  · obtain ⟨h1, h2⟩ := hI R hR hRS
    constructor <;> nlinarith [abs_nonneg (y S)]

lemma pp_run {h : ℤ} {K : ℕ} (hc : (2 : ℤ) ≤ 4 * h ^ 2 - 2) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∀ (w : List (Finset (Fin m))) (S : Finset (Fin m)) (y : Finset (Fin m) → ℤ), S.card = K →
      (∀ T ∈ w, T.card = K) → Red (S :: w) → PPInv K y S ε →
      ∃ S', S'.card = K ∧ PPInv K (LW h K w y) S' ε
  | [], S, y, hS, _, _, hI => ⟨S, hS, hI⟩
  | S' :: w, S, y, hS, hw, hr, hI => by
    obtain ⟨hne, hr'⟩ := hr
    have hS' : S'.card = K := hw S' (by simp)
    exact pp_run hc hε w S' _ hS' (fun T hT => hw T (by simp [hT])) hr'
      (pp_step hc hε hS' hS (Ne.symm hne) hI)

/-- Another `K`-subset. -/
lemma exists_other {K : ℕ} (hK : 1 ≤ K) (hKm : K < m) {S : Finset (Fin m)} (hS : S.card = K) :
    ∃ R : Finset (Fin m), R.card = K ∧ R ≠ S := by
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
  have : ∃ j, j ∉ S := by
    by_contra hc
    push Not at hc
    have := Finset.eq_univ_of_forall hc
    rw [this, Finset.card_univ, Fintype.card_fin] at hS
    omega
  obtain ⟨j, hj⟩ := this
  refine ⟨insert j (S.erase i), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (fun h => hj (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hi]
    omega
  · intro he
    have : j ∈ S := he ▸ Finset.mem_insert_self j _
    exact hj this

/-- **The ping-pong** (Tang §9). -/
theorem pingpong {h : ℤ} {K : ℕ} (hK : 1 ≤ K) (hKm : K < m) (hc : (2 : ℤ) * K + 2 ≤ 4 * h ^ 2 - 2)
    {x : Finset (Fin m) → ℤ} (hbox : ∀ R : Finset (Fin m), R.card = K → |x R| ≤ K)
    (S₁ : Finset (Fin m)) (w : List (Finset (Fin m))) (hS₁ : S₁.card = K)
    (hw : ∀ T ∈ w, T.card = K) (hr : Red (S₁ :: w)) (hx : x S₁ ≠ 0) :
    ∃ R : Finset (Fin m), R.card = K ∧ (K : ℤ) < |LW h K (S₁ :: w) x R| := by
  have hc2 : (2 : ℤ) ≤ 4 * h ^ 2 - 2 := by linarith
  set ε : ℤ := if 0 < x S₁ then 1 else -1 with hεdef
  have hε : ε = 1 ∨ ε = -1 := by rw [hεdef]; split_ifs <;> simp
  have hεx : ε * x S₁ = |x S₁| := by
    rw [hεdef]; split_ifs with hp
    · rw [one_mul, abs_of_pos hp]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 hp) hx), neg_one_mul]
  have hpos : 1 ≤ |x S₁| := Int.one_le_abs hx
  -- the first move
  have hI : PPInv K (Lmap h K S₁ x) S₁ ε := by
    intro R hR hne
    rw [Lmap_self h hS₁, abs_neg]
    have hc' : 4 * h ^ 2 - 2 ≤ 4 * h ^ 2 * ((K : ℤ) - (R ∩ S₁).card) - 2 := by
      have := card_inter_le hR hS₁ hne
      nlinarith [sq_nonneg h]
    set c := 4 * h ^ 2 * ((K : ℤ) - (R ∩ S₁).card) - 2
    have hexp : ε * Lmap h K S₁ x R = ε * x R + c * (ε * x S₁) := by simp only [Lmap, c]; ring
    rw [hexp, hεx]
    have hxR : -(K : ℤ) ≤ ε * x R := by
      have := hbox R hR
      rcases hε with h1 | h1 <;> rw [h1] <;> simp <;> [linarith [neg_abs_le (x R)];
        linarith [le_abs_self (x R)]]
    have hxS := hbox S₁ hS₁
    constructor <;> nlinarith
  obtain ⟨S', hS', hI'⟩ := pp_run hc2 hε w S₁ _ hS₁ hw hr hI
  obtain ⟨R, hR, hne⟩ := exists_other hK hKm hS'
  refine ⟨R, hR, ?_⟩
  obtain ⟨_, h2⟩ := hI' R hR hne
  rw [LW_cons]
  calc (K : ℤ) < ε * LW h K w (Lmap h K S₁ x) R := h2
    _ ≤ |LW h K w (Lmap h K S₁ x) R| := by
      rcases hε with h1 | h1 <;> rw [h1] <;> simp [le_abs_self, neg_le_abs]

end TangNP
