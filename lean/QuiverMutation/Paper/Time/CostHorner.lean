import QuiverMutation.Paper.Time.FBound

/-!
# Cost bounds for the Sturm counts and the bisection (step 3), for every monotone bill

* `hvalC_cost`: Horner's rule for an `ℓ`-term polynomial with `S`-bit coefficients at a grid numerator of
  `sN` bits costs at most `hvalBill mb ℓ S sN P`;
* `VatC_cost`, `bisectC_cost`.
-/

namespace QuiverMutation.Paper

open Matrix Polynomial LPoly Costed

/-! ### Bit sizes -/

lemma size_mono' {a b : ℕ} (h : a ≤ b) : Nat.size a ≤ Nat.size b := Nat.size_le_size h

lemma maxBits_cons (a : ℤ) (l : List ℤ) : maxBits (a :: l) = max (Nat.size a.natAbs) (maxBits l) := rfl

lemma size_le_maxBits {l : List ℤ} {x : ℤ} (hx : x ∈ l) : Nat.size x.natAbs ≤ maxBits l := by
  induction l with
  | nil => exact absurd hx (List.not_mem_nil)
  | cons a l ih =>
    rw [maxBits_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

lemma maxBits_le {l : List ℤ} {X : ℕ} (h : ∀ x ∈ l, Nat.size x.natAbs ≤ X) : maxBits l ≤ X := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [maxBits_cons]
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma natAbs_lt_pow_maxBits {l : List ℤ} {x : ℤ} (hx : x ∈ l) : x.natAbs < 2 ^ maxBits l :=
  lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (size_le_maxBits hx))

/-! ### Horner -/

/-- `|hval N P l| ≤ len·2^S·|N|^len`. -/
lemma hval_natAbs_le {N : ℤ} {P S : ℕ} (hN : 2 ^ P ≤ N.natAbs) :
    ∀ l : List ℤ, (∀ c ∈ l, c.natAbs < 2 ^ S) →
      (hval N P l).natAbs ≤ l.length * 2 ^ S * N.natAbs ^ l.length
  | [], _ => by simp [hval]
  | c :: l, h => by
    have ih := hval_natAbs_le hN l fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hc := (h c List.mem_cons_self).le
    simp only [hval, List.length_cons]
    have hN1 : 1 ≤ N.natAbs := le_trans (Nat.one_le_two_pow) hN
    calc (c * 2 ^ (P * l.length) + N * hval N P l).natAbs
        ≤ c.natAbs * 2 ^ (P * l.length) + N.natAbs * (hval N P l).natAbs := by
          refine (Int.natAbs_add_le _ _).trans ?_
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]; simp
      _ ≤ 2 ^ S * N.natAbs ^ l.length + N.natAbs * (l.length * 2 ^ S * N.natAbs ^ l.length) := by
          have h2 : 2 ^ (P * l.length) ≤ N.natAbs ^ l.length := by rw [pow_mul]; exact Nat.pow_le_pow_left hN _
          exact Nat.add_le_add (Nat.mul_le_mul hc h2) (Nat.mul_le_mul_left _ ih)
      _ ≤ (l.length + 1) * 2 ^ S * N.natAbs ^ (l.length + 1) := by
          rw [pow_succ]
          have : 2 ^ S * N.natAbs ^ l.length ≤ 2 ^ S * (N.natAbs ^ l.length * N.natAbs) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hN1)
          nlinarith

/-- The size of the Horner intermediates. -/
lemma size_hval_le {N : ℤ} {P S : ℕ} (hN : 2 ^ P ≤ N.natAbs) (l : List ℤ) (h : ∀ c ∈ l, c.natAbs < 2 ^ S) :
    Nat.size (hval N P l).natAbs ≤ Nat.size l.length + S + l.length * Nat.size N.natAbs := by
  rw [Nat.size_le]
  refine lt_of_le_of_lt (hval_natAbs_le hN l h) ?_
  rw [pow_add, pow_add]
  have h1 : l.length < 2 ^ Nat.size l.length := Nat.lt_size_self _
  have h2 : N.natAbs ^ l.length ≤ 2 ^ (l.length * Nat.size N.natAbs) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_size_self _).le _
  calc l.length * 2 ^ S * N.natAbs ^ l.length ≤ l.length * 2 ^ S * 2 ^ (l.length * Nat.size N.natAbs) := by
        gcongr
    _ < 2 ^ Nat.size l.length * 2 ^ S * 2 ^ (l.length * Nat.size N.natAbs) := by
        apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
        exact Nat.mul_lt_mul_of_pos_right h1 (by positivity)

/-- One step of Horner's rule: operands of at most `S`, `sN` and `size ℓ + S + ℓ·sN` bits. -/
def hvalStep (mb : ℕ → ℕ → ℕ) (ℓ S sN P : ℕ) : ℕ :=
  mb (sN + 1) (Nat.size ℓ + S + ℓ * sN + 1) + 2 * (S + P * ℓ + sN + (Nat.size ℓ + S + ℓ * sN) + 2)

/-- The bill of Horner's rule for `ℓ` terms. -/
def hvalBill (mb : ℕ → ℕ → ℕ) (ℓ S sN P : ℕ) : ℕ := ℓ * hvalStep mb ℓ S sN P

lemma hvalC_cost_aux {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {N : ℤ} {P S sN ℓ : ℕ} (hN : 2 ^ P ≤ N.natAbs)
    (hsN : Nat.size N.natAbs ≤ sN) : ∀ l : List ℤ, l.length ≤ ℓ → (∀ c ∈ l, Nat.size c.natAbs ≤ S) →
      (hvalC mb N P l).cost ≤ l.length * hvalStep mb ℓ S sN P
  | [], _, _ => Nat.zero_le _
  | c :: l, hl, h => by
    have hl' : l.length + 1 ≤ ℓ := by simpa using hl
    have ih := hvalC_cost_aux (ℓ := ℓ) hmb hN hsN l (by omega) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have e : (hvalC mb N P (c :: l)).cost = (hvalC mb N P l).cost +
        (mb (Nat.size N.natAbs + 1) (Nat.size (hval N P l).natAbs + 1) +
          2 * (Nat.size c.natAbs + P * l.length + Nat.size N.natAbs + Nat.size (hval N P l).natAbs + 2)) := by
      simp only [hvalC, cost_bind, cost_tick, cost_pure, hvalC_val, add_zero]
    rw [e, List.length_cons]
    have hS : ∀ x ∈ l, x.natAbs < 2 ^ S := fun x hx =>
      lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (h x (List.mem_cons_of_mem _ hx)))
    have hsz := size_hval_le hN l hS
    have hsl : Nat.size l.length ≤ Nat.size ℓ := size_mono' (by omega)
    have hB : Nat.size (hval N P l).natAbs ≤ Nat.size ℓ + S + ℓ * sN := by
      have : l.length * Nat.size N.natAbs ≤ ℓ * sN := Nat.mul_le_mul (by omega) hsN
      omega
    have hc := h c List.mem_cons_self
    have hm := hmb _ _ _ _ (Nat.succ_le_succ hsN) (Nat.succ_le_succ hB)
    have hP : P * l.length ≤ P * ℓ := Nat.mul_le_mul_left _ (by omega)
    have step : mb (Nat.size N.natAbs + 1) (Nat.size (hval N P l).natAbs + 1) +
        2 * (Nat.size c.natAbs + P * l.length + Nat.size N.natAbs + Nat.size (hval N P l).natAbs + 2) ≤
        hvalStep mb ℓ S sN P := by
      unfold hvalStep
      refine Nat.add_le_add hm ?_
      omega
    rw [add_mul, one_mul]
    exact Nat.add_le_add ih step

/-- **Cost of Horner's rule.** -/
theorem hvalC_cost {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {N : ℤ} {P S sN ℓ : ℕ} (hN : 2 ^ P ≤ N.natAbs)
    (hsN : Nat.size N.natAbs ≤ sN) (l : List ℤ) (hl : l.length ≤ ℓ) (h : ∀ c ∈ l, Nat.size c.natAbs ≤ S) :
    (hvalC mb N P l).cost ≤ hvalBill mb ℓ S sN P :=
  (hvalC_cost_aux hmb hN hsN l hl h).trans (Nat.mul_le_mul_right _ hl)

/-! ### Sign variations and bisection -/

lemma gridN_natAbs (P b : ℕ) : (gridN P b).natAbs = 2 ^ P + 2 * b + 1 := by
  rw [gridN, show ((2 : ℤ) ^ P + 2 * (b : ℤ) + 1) = ((2 ^ P + 2 * b + 1 : ℕ) : ℤ) by push_cast; ring,
    Int.natAbs_natCast]

lemma two_pow_le_gridN (P b : ℕ) : 2 ^ P ≤ (gridN P b).natAbs := by rw [gridN_natAbs]; omega

lemma size_gridN_le (P b : ℕ) : Nat.size (gridN P b).natAbs ≤ P + Nat.size b + 2 := by
  rw [gridN_natAbs, Nat.size_le]
  have h1 : b < 2 ^ Nat.size b := Nat.lt_size_self b
  have h2 : 2 ^ P ≤ 2 ^ (P + Nat.size b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ Nat.size b ≤ 2 ^ (P + Nat.size b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (P + Nat.size b + 2) = 4 * 2 ^ (P + Nat.size b) := by rw [pow_add]; ring
  omega

/-- The bill of one Sturm count: `k` polynomials of at most `ℓ` terms and `S`-bit coefficients at a grid point
`x(b)` with `size b ≤ sb`. -/
def vatBill (mb : ℕ → ℕ → ℕ) (k ℓ S P sb : ℕ) : ℕ :=
  P + sb + 3 + k * hvalBill mb ℓ S (P + sb + 2) P + k + 1

/-- **Cost of one Sturm count.** -/
theorem VatC_cost {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {ss : List (List ℤ)} {P b k ℓ S sb : ℕ}
    (hk : ss.length ≤ k) (hl : ∀ s ∈ ss, s.length ≤ ℓ) (hS : ∀ s ∈ ss, ∀ c ∈ s, Nat.size c.natAbs ≤ S)
    (hb : Nat.size b ≤ sb) : (VatC mb ss P b).cost ≤ vatBill mb k ℓ S P sb := by
  simp only [VatC, cost_bind, cost_tick, cost_pure, mapCo_cost]
  have hsN : Nat.size (gridN P b).natAbs ≤ P + sb + 2 := (size_gridN_le P b).trans (by omega)
  have hsum : (ss.map fun s => (hvalC mb (gridN P b) P s).cost).sum ≤ ss.length * hvalBill mb ℓ S (P + sb + 2) P := by
    have := List.sum_le_card_nsmul (ss.map fun s => (hvalC mb (gridN P b) P s).cost) (hvalBill mb ℓ S (P + sb + 2) P)
      (by
        intro x hx
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
        exact hvalC_cost hmb (two_pow_le_gridN P b) hsN s (hl s hs) (hS s hs))
    simpa using this
  have : ss.length * hvalBill mb ℓ S (P + sb + 2) P ≤ k * hvalBill mb ℓ S (P + sb + 2) P :=
    Nat.mul_le_mul_right _ hk
  unfold vatBill; omega

/-- **Cost of the bisection**: at most `f` steps, each a Sturm count at a point `≤ bTop`. -/
theorem bisectC_cost {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {ss : List (List ℤ)} {P k ℓ S bT : ℕ}
    (hk : ss.length ≤ k) (hl : ∀ s ∈ ss, s.length ≤ ℓ) (hS : ∀ s ∈ ss, ∀ c ∈ s, Nat.size c.natAbs ≤ S) :
    ∀ (f lo hi vhi : ℕ), lo ≤ hi → hi ≤ bT → (bisectC mb ss P f lo hi vhi).cost ≤
      f * (2 * Nat.size bT + 2 + vatBill mb k ℓ S P (Nat.size bT))
  | 0, _, _, _, _, _ => Nat.zero_le _
  | f + 1, lo, hi, vhi, hlh, hhi => by
    have hsh : Nat.size hi ≤ Nat.size bT := size_mono' hhi
    have hsl : Nat.size lo ≤ Nat.size bT := size_mono' (hlh.trans hhi)
    simp only [bisectC, cost_bind, cost_tick]
    split_ifs with h1
    · simp only [cost_pure]; rw [Nat.succ_mul]; omega
    · simp only [cost_bind]
      have hv := VatC_cost hmb hk hl hS (P := P) (b := (lo + hi) / 2) (sb := Nat.size bT) (size_mono' (by omega))
      split_ifs with h2
      · have ih := bisectC_cost (P := P) (bT := bT) hmb hk hl hS f ((lo + hi) / 2) hi vhi (by omega) hhi
        rw [Nat.succ_mul]; omega
      · have ih := bisectC_cost (P := P) (bT := bT) hmb hk hl hS f lo ((lo + hi) / 2) ((VatC mb ss P ((lo + hi) / 2)).val)
          (by omega) (by omega)
        rw [Nat.succ_mul]; omega

end QuiverMutation.Paper
