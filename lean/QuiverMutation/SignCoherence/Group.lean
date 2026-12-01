import QuiverMutation.SignCoherence.Checkpoint

/-!
# The group `G = ⟨R₁, R₂⟩` (sign-coherence counterexample, S3)

`docs/sign-coherence/ESC-COUNTEREXAMPLE-PROOF.md`, Step 3 (g). `prodR l` is the product of the letters of `l`.

* `prodR_F`, `prodR_F'`: `G` preserves `F = [[2,4],[4,2]]` (as `xᵀFx`) and `adj F` (as `x F' xᵀ`);
* `prodR_offdiag`: `G ≡` diagonal mod 4; `prodR_mod8`: `G mod 8 = {I, C, R₁, R₂}`, so `−I ∉ G`;
* **`GGt`**: `G ∩ Gᵀ = {I}`;
* `C = R₂R₁`, `D = R₁R₂`: `C^m ≠ I`, `D^m ≠ I` for `m ≥ 1` (entry growth);
* **`length_of_prodR_eq_Dpow`**: a word whose product is `Dᴺ` has at least `2N` letters (free reduction to an
  alternating word).
-/

namespace SignCoherence

open QuiverMutation Matrix

/-- The product of the letters. -/
def prodR (l : List (Fin 2)) : Matrix (Fin 2) (Fin 2) ℤ := (l.map Rm).prod

@[simp] theorem prodR_nil : prodR [] = 1 := rfl

@[simp] theorem prodR_cons (a : Fin 2) (l : List (Fin 2)) : prodR (a :: l) = Rm a * prodR l := by
  simp [prodR]

theorem prodR_append (l₁ l₂ : List (Fin 2)) : prodR (l₁ ++ l₂) = prodR l₁ * prodR l₂ := by
  simp [prodR]

theorem Rm_mul_self' (i : Fin 2) : Rm i * Rm i = 1 := by
  fin_cases i <;> decide

theorem prodR_mul_reverse : ∀ l : List (Fin 2), prodR l * prodR l.reverse = 1
  | [] => by simp
  | a :: l => by
    rw [List.reverse_cons, prodR_append, prodR_cons, prodR_cons, prodR_nil, mul_one]
    calc Rm a * prodR l * (prodR l.reverse * Rm a) = Rm a * (prodR l * prodR l.reverse) * Rm a := by
          simp only [mul_assoc]
      _ = 1 := by rw [prodR_mul_reverse l, mul_one, Rm_mul_self']

theorem prodR_reverse_mul (l : List (Fin 2)) : prodR l.reverse * prodR l = 1 := by
  simpa using prodR_mul_reverse l.reverse

/-! ### Invariant forms -/

/-- `F = [[2,4],[4,2]]`. -/
def Fq : Matrix (Fin 2) (Fin 2) ℤ := !![2, 4; 4, 2]

/-- `adj F = [[2,−4],[−4,2]]`. -/
def Fq' : Matrix (Fin 2) (Fin 2) ℤ := !![2, -4; -4, 2]

theorem Rm_Fq (i : Fin 2) : (Rm i)ᵀ * Fq * Rm i = Fq := by
  fin_cases i <;> decide

theorem Rm_Fq' (i : Fin 2) : Rm i * Fq' * (Rm i)ᵀ = Fq' := by
  fin_cases i <;> decide

theorem prodR_Fq : ∀ l : List (Fin 2), (prodR l)ᵀ * Fq * prodR l = Fq
  | [] => by simp
  | a :: l => by
    rw [prodR_cons, transpose_mul]
    calc (prodR l)ᵀ * (Rm a)ᵀ * Fq * (Rm a * prodR l) = (prodR l)ᵀ * ((Rm a)ᵀ * Fq * Rm a) * prodR l := by
          simp only [mul_assoc]
      _ = Fq := by rw [Rm_Fq, prodR_Fq l]

theorem prodR_Fq' : ∀ l : List (Fin 2), prodR l * Fq' * (prodR l)ᵀ = Fq'
  | [] => by simp
  | a :: l => by
    rw [prodR_cons, transpose_mul]
    calc Rm a * prodR l * Fq' * ((prodR l)ᵀ * (Rm a)ᵀ) = Rm a * (prodR l * Fq' * (prodR l)ᵀ) * (Rm a)ᵀ := by
          simp only [mul_assoc]
      _ = Fq' := by rw [prodR_Fq' l, Rm_Fq']

/-! ### Congruences -/

theorem prodR_offdiag : ∀ l : List (Fin 2), 4 ∣ prodR l 0 1 ∧ 4 ∣ prodR l 1 0
  | [] => by simp
  | a :: l => by
    obtain ⟨h1, h2⟩ := prodR_offdiag l
    rw [prodR_cons]
    fin_cases a <;> simp [Rm, Matrix.mul_apply, Fin.sum_univ_two] <;> omega

/-- Reduction mod 8. -/
def red8 (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ := fun i j => M i j % 8

/-- `G mod 8`. -/
def InS8 (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  red8 M = !![1, 0; 0, 1] ∨ red8 M = !![7, 4; 4, 7] ∨ red8 M = !![7, 0; 4, 1] ∨ red8 M = !![1, 4; 0, 7]

theorem red8_mul (A M : Matrix (Fin 2) (Fin 2) ℤ) : red8 (A * M) = red8 (A * red8 M) := by
  ext i j
  simp only [red8, Matrix.mul_apply, Fin.sum_univ_two]
  have h : ∀ x y z w : ℤ, (x * y + z * w) % 8 = (x * (y % 8) + z * (w % 8)) % 8 := by
    intro x y z w
    exact ((((Int.mod_modEq y 8).symm.mul_left x).add ((Int.mod_modEq w 8).symm.mul_left z)))
  exact h _ _ _ _

theorem prodR_mod8 : ∀ l : List (Fin 2), InS8 (prodR l)
  | [] => by left; decide
  | a :: l => by
    have ih := prodR_mod8 l
    rw [prodR_cons]
    unfold InS8 at ih ⊢
    rw [red8_mul]
    rcases ih with h | h | h | h <;> rw [h] <;> fin_cases a <;> decide

/-! ### `G ∩ Gᵀ = {I}` -/

/-- **`G ∩ Gᵀ = {I}`.** -/
theorem GGt (a b : List (Fin 2)) (h : prodR a = (prodR b)ᵀ) : prodR a = 1 := by
  set x := prodR a with hx
  have hF := prodR_Fq a
  have hF' := prodR_Fq' b
  have hb : prodR b = xᵀ := by rw [h, transpose_transpose]
  rw [hb, transpose_transpose] at hF'
  rw [← hx] at hF
  have hod := prodR_offdiag a
  rw [← hx] at hod
  have h8 := prodR_mod8 a
  rw [← hx] at h8
  -- entries
  have e := fun i j => congrFun (congrFun hF i) j
  have e' := fun i j => congrFun (congrFun hF' i) j
  simp only [Fq, Fq', Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons] at e e'
  have e00 := e 0 0; have e01 := e 0 1; have e11 := e 1 1
  have f00 := e' 0 0; have f01 := e' 0 1; have f11 := e' 1 1
  simp at e00 e01 e11 f00 f01 f11
  obtain ⟨hq, hr⟩ := hod
  -- `xᵀ x = I`
  have s0 : x 0 0 ^ 2 + x 1 0 ^ 2 = 1 := by nlinarith
  have s1 : x 0 1 ^ 2 + x 1 1 ^ 2 = 1 := by nlinarith
  have hr0 : x 1 0 = 0 := by
    have : x 1 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 0 0)]
    have h1 : -1 ≤ x 1 0 := by nlinarith
    have h2 : x 1 0 ≤ 1 := by nlinarith
    omega
  have hq0 : x 0 1 = 0 := by
    have : x 0 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 1 1)]
    have h1 : -1 ≤ x 0 1 := by nlinarith
    have h2 : x 0 1 ≤ 1 := by nlinarith
    omega
  rw [hr0, hq0] at e01
  have hpt : x 0 0 * x 1 1 = 1 := by nlinarith
  have hp : x 0 0 = 1 ∨ x 0 0 = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hpt with h | h <;> simp [h]
  have ht : x 1 1 = x 0 0 := by
    rcases hp with h | h <;> rw [h] at hpt <;> linarith
  rcases hp with hp | hp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hp, ht, hr0, hq0]
  · exfalso
    unfold InS8 red8 at h8
    have hx' : x = !![-1, 0; 0, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hp, ht, hr0, hq0]
    rw [hx'] at h8
    revert h8; decide

/-! ### Powers of `C` and `D` -/

/-- `C = R₂R₁`. -/
def Cm : Matrix (Fin 2) (Fin 2) ℤ := Rm 1 * Rm 0

/-- `D = R₁R₂ = C⁻¹`. -/
def Dm : Matrix (Fin 2) (Fin 2) ℤ := Rm 0 * Rm 1

theorem Cm_Dm : Cm * Dm = 1 := by decide

theorem Dm_Cm : Dm * Cm = 1 := by decide

theorem Cpow_Dpow (m : ℕ) : Cm ^ m * Dm ^ m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc Cm, Cm_Dm, one_mul, ih]

theorem Dpow_Cpow (m : ℕ) : Dm ^ m * Cm ^ m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc Dm, Dm_Cm, one_mul, ih]

theorem Cpow_shape : ∀ m : ℕ, ∃ a b d : ℤ, Cm ^ (m + 1) = !![a, b; -b, d] ∧ a = d + 4 * b ∧ 0 < b ∧ b < a
  | 0 => ⟨15, 4, -1, by decide, by norm_num, by norm_num, by norm_num⟩
  | m + 1 => by
    obtain ⟨a, b, d, h, h1, h2, h3⟩ := Cpow_shape m
    refine ⟨15 * a - 4 * b, 4 * a - b, -4 * b - d, ?_, by linarith, by linarith, by linarith⟩
    rw [pow_succ, h]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Cm, Rm, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

theorem Dpow_shape : ∀ m : ℕ, ∃ a b d : ℤ, Dm ^ (m + 1) = !![d, -b; b, a] ∧ a = d + 4 * b ∧ 0 < b ∧ b < a
  | 0 => ⟨15, 4, -1, by decide, by norm_num, by norm_num, by norm_num⟩
  | m + 1 => by
    obtain ⟨a, b, d, h, h1, h2, h3⟩ := Dpow_shape m
    refine ⟨15 * a - 4 * b, 4 * a - b, -d - 4 * b, ?_, by linarith, by linarith, by linarith⟩
    rw [pow_succ, h]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Dm, Rm, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

theorem Cpow_ne_one {m : ℕ} (hm : m ≠ 0) : Cm ^ m ≠ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  obtain ⟨a, b, d, h, -, hb, -⟩ := Cpow_shape m
  intro h1
  rw [h1] at h
  have := congrFun (congrFun h 0) 1
  simp at this
  omega

theorem Dpow_ne_one {m : ℕ} (hm : m ≠ 0) : Dm ^ m ≠ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  obtain ⟨a, b, d, h, -, hb, -⟩ := Dpow_shape m
  intro h1
  rw [h1] at h
  have := congrFun (congrFun h 1) 0
  simp at this
  omega

theorem Dpow_inj {k N : ℕ} (h : Dm ^ k = Dm ^ N) : k = N := by
  rcases lt_trichotomy k N with hlt | rfl | hlt
  · exfalso
    have e : Dm ^ N = Dm ^ k * Dm ^ (N - k) := by rw [← pow_add]; congr 1; omega
    have h3 : Dm ^ k = Dm ^ k * Dm ^ (N - k) := h.trans e
    have : Dm ^ (N - k) = 1 := by
      have h2 := congrArg (Cm ^ k * ·) h3
      simp only at h2
      rw [← mul_assoc, Cpow_Dpow, one_mul] at h2
      exact h2.symm
    exact Dpow_ne_one (by omega) this
  · rfl
  · exfalso
    have e : Dm ^ k = Dm ^ N * Dm ^ (k - N) := by rw [← pow_add]; congr 1; omega
    have h3 : Dm ^ N = Dm ^ N * Dm ^ (k - N) := h.symm.trans e
    have : Dm ^ (k - N) = 1 := by
      have h2 := congrArg (Cm ^ N * ·) h3
      simp only at h2
      rw [← mul_assoc, Cpow_Dpow, one_mul] at h2
      exact h2.symm
    exact Dpow_ne_one (by omega) this

/-! ### Free reduction -/

/-- Push a letter onto a reversed reduced word. -/
def push2 (w : List (Fin 2)) (a : Fin 2) : List (Fin 2) :=
  match w with
  | b :: w' => if a = b then w' else a :: b :: w'
  | [] => [a]

/-- Free reduction (`R_i R_i = 1`). -/
def red2 (l : List (Fin 2)) : List (Fin 2) := (l.foldl push2 []).reverse

theorem prodR_push2 (w : List (Fin 2)) (a : Fin 2) : prodR (push2 w a).reverse = prodR w.reverse * Rm a := by
  cases w with
  | nil => simp [push2]
  | cons b w' =>
    by_cases h : a = b
    · subst h
      simp only [push2, if_true, List.reverse_cons, prodR_append, prodR_cons, prodR_nil, mul_one]
      rw [mul_assoc, Rm_mul_self', mul_one]
    · simp [push2, h, prodR_append, mul_assoc]

theorem prodR_foldl (l acc : List (Fin 2)) : prodR (l.foldl push2 acc).reverse = prodR acc.reverse * prodR l := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih, prodR_push2, prodR_cons, mul_assoc]

theorem prodR_red2 (l : List (Fin 2)) : prodR (red2 l) = prodR l := by
  rw [red2, prodR_foldl]; simp

theorem length_foldl (l acc : List (Fin 2)) : (l.foldl push2 acc).length ≤ acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons]
    have h1 := ih (push2 acc a)
    have h2 : (push2 acc a).length ≤ acc.length + 1 := by
      cases acc with
      | nil => simp [push2]
      | cons b w' => simp only [push2]; split_ifs <;> simp <;> omega
    simp only [List.length_cons]; omega

theorem length_red2 (l : List (Fin 2)) : (red2 l).length ≤ l.length := by
  have := length_foldl l []
  simpa [red2] using this

theorem chain_foldl (l acc : List (Fin 2)) (h : acc.IsChain (· ≠ ·)) : (l.foldl push2 acc).IsChain (· ≠ ·) := by
  induction l generalizing acc with
  | nil => simpa using h
  | cons a l ih =>
    rw [List.foldl_cons]
    apply ih
    cases acc with
    | nil => exact List.isChain_singleton _
    | cons b w' =>
      simp only [push2]
      split_ifs with hab
      · exact h.tail
      · exact List.isChain_cons.2 ⟨by simpa using hab, h⟩

theorem chain_red2 (l : List (Fin 2)) : (red2 l).IsChain (· ≠ ·) := by
  rw [red2, List.isChain_reverse]
  have := chain_foldl l [] List.isChain_nil
  refine List.IsChain.imp (fun a b h => Ne.symm h) this

/-! ### Alternating words -/

theorem det_prodR : ∀ l : List (Fin 2), (prodR l).det = (-1) ^ l.length
  | [] => by simp
  | a :: l => by
    rw [prodR_cons, det_mul, det_prodR l, List.length_cons, pow_succ]
    fin_cases a <;> simp [Rm, Matrix.det_fin_two]

/-- The alternating word starting at `a`. -/
def altW : Fin 2 → ℕ → List (Fin 2)
  | _, 0 => []
  | a, n + 1 => a :: altW (a + 1) n

theorem eq_altW : ∀ (l : List (Fin 2)) (a : Fin 2), (a :: l).IsChain (· ≠ ·) → a :: l = altW a (l.length + 1)
  | [], a, _ => rfl
  | b :: l, a, h => by
    have hab : a ≠ b := (List.isChain_cons.1 h).1 b (by simp)
    have hb : b = a + 1 := by fin_cases a <;> fin_cases b <;> simp_all
    have ih := eq_altW l b (List.isChain_cons.1 h).2
    show a :: b :: l = altW a ((b :: l).length + 1)
    rw [altW, ← hb, List.length_cons, ← ih]

theorem prodR_altW (a : Fin 2) : ∀ k : ℕ, prodR (altW a (2 * k)) = (Rm a * Rm (a + 1)) ^ k
  | 0 => by simp [altW]
  | k + 1 => by
    have h : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [h, altW, altW, prodR_cons, prodR_cons, show a + 1 + 1 = a by fin_cases a <;> rfl, prodR_altW a k,
      pow_succ']
    simp only [mul_assoc]

/-- **A word whose product is `Dᴺ` has at least `2N` letters.** -/
theorem length_of_prodR_eq_Dpow (l : List (Fin 2)) (N : ℕ) (h : prodR l = Dm ^ N) : 2 * N ≤ l.length := by
  have hl := length_red2 l
  have hc := chain_red2 l
  rw [← prodR_red2] at h
  set l' := red2 l
  rcases hl' : l' with _ | ⟨a, r⟩
  · rw [hl', prodR_nil] at h
    have : N = 0 := by
      by_contra hN; exact Dpow_ne_one hN h.symm
    omega
  · rw [hl'] at hc h hl
    have hdet := congrArg det h
    rw [det_prodR, det_pow] at hdet
    have hD : Dm.det = 1 := by decide
    rw [hD, one_pow] at hdet
    have heven : Even (r.length + 1) := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      rw [List.length_cons, hodd.neg_one_pow] at hdet
      norm_num at hdet
    obtain ⟨k, hk⟩ := heven
    have halt := eq_altW r a hc
    rw [halt, show r.length + 1 = 2 * k by omega, prodR_altW] at h
    simp only [List.length_cons] at hl
    fin_cases a
    · -- `D^k = D^N`
      have : k = N := Dpow_inj (by simpa [Dm] using h)
      omega
    · -- `C^k = D^N`
      have h' : Cm ^ k = Dm ^ N := by simpa [Cm] using h
      have : Cm ^ (k + N) = 1 := by
        rw [pow_add, h', Dpow_Cpow]
      by_cases hkN : k + N = 0
      · omega
      · exact absurd this (Cpow_ne_one hkN)

end SignCoherence
