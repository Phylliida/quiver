import QuiverMutation.FZCount.TypeA

/-!
# FZCOUNT, type `D_n`

For the library orientation `dynD n` (path `0 → ⋯ → n-2`, arrow `n-3 → n-1`), `n ≥ 4`:

* the Coxeter transformation on the root shapes `[a,b]`, `S2 k = [k,n-3] + e_{n-1}`,
  `S3 a b = [a,b-1] + 2[b,n-3] + e_{n-2} + e_{n-1}` (in `ε`-coordinates: `ε_a - ε_{b+1}`, `ε_k + ε_{n-1}`,
  `ε_a + ε_b`; `Φ` is the negacycle `ε_0 → ⋯ → ε_{n-2} → -ε_0`, `ε_{n-1} → -ε_{n-1}`);
* `rr_dynD`: every `τ`-segment has length `n`;
* `NQ_Qdel_dynD_chain`, `Qdel_dynD_leaf`: `D_n ∖ i = A_i ⊔ D_{n-1-i}` (`i ≤ n-3`), `D_n ∖ leaf = A_{n-1}`;
* **`NQ_dynD`**: `N(D_n) = (3n-2) C_{n-1}` (`= (3n-2)/n · C(2n-2, n-1)`), for `n ≥ 2`;
* `card_realized_dynD`: `n²` realized `d`-vectors.
-/

namespace QuiverMutation.FZCount

open Matrix QuiverMutation.FiniteType FPSTData

variable {n : ℕ}

lemma companion_dynD (a b : Fin n) :
    companion (dynD n) a b = if a = b then 1 else if adjD n a b then -1 else 0 := by
  simp only [companion, dynD, adjD, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> omega

lemma sum_adj_up (w : Vec n) (a : Fin n) :
    (∑ b : Fin n, if adjD n a b then w b else 0) =
      (if h : (a : ℕ) + 3 ≤ n then w ⟨a + 1, by omega⟩ else 0) +
        (if h : (a : ℕ) + 3 = n then w ⟨n - 1, by omega⟩ else 0) := by
  have e : ∀ b : Fin n, (if adjD n a b then w b else 0) =
      (if (a : ℕ) + 1 = b ∧ (a : ℕ) + 3 ≤ n then w b else 0) +
        (if (a : ℕ) + 3 = n ∧ (b : ℕ) + 1 = n then w b else 0) := by
    intro b; simp only [adjD]; have := b.isLt; split_ifs <;> first | ring1 | (exfalso; omega)
  rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_add_distrib]
  congr 1
  · by_cases h : (a : ℕ) + 3 ≤ n
    · rw [dif_pos h, Finset.sum_eq_single ⟨a + 1, by omega⟩]
      · simp [h]
      · intro b _ hb; rw [if_neg]; intro hc; exact hb (Fin.ext hc.1.symm)
      · simp
    · rw [dif_neg h]; exact Finset.sum_eq_zero fun b _ => by rw [if_neg]; tauto
  · by_cases h : (a : ℕ) + 3 = n
    · rw [dif_pos h, Finset.sum_eq_single ⟨n - 1, by omega⟩]
      · simp [h, show n - 1 + 1 = n by omega]
      · intro b _ hb; rw [if_neg]; intro hc; exact hb (Fin.ext (by simp; omega))
      · simp
    · rw [dif_neg h]; exact Finset.sum_eq_zero fun b _ => by rw [if_neg]; tauto

lemma sum_adj_down (v : Vec n) (b : Fin n) :
    (∑ a : Fin n, if adjD n a b then v a else 0) =
      (if h : 1 ≤ (b : ℕ) ∧ (b : ℕ) + 2 ≤ n then v ⟨b - 1, by omega⟩ else 0) +
        (if h : (b : ℕ) + 1 = n ∧ 3 ≤ n then v ⟨n - 3, by omega⟩ else 0) := by
  have e : ∀ a : Fin n, (if adjD n a b then v a else 0) =
      (if (a : ℕ) + 1 = b ∧ (b : ℕ) + 2 ≤ n then v a else 0) +
        (if (a : ℕ) + 3 = n ∧ (b : ℕ) + 1 = n then v a else 0) := by
    intro a; simp only [adjD]; have := a.isLt; split_ifs <;> first | ring1 | (exfalso; omega)
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib]
  congr 1
  · by_cases h : 1 ≤ (b : ℕ) ∧ (b : ℕ) + 2 ≤ n
    · rw [dif_pos h, Finset.sum_eq_single ⟨b - 1, by omega⟩]
      · simp only [show (b : ℕ) - 1 + 1 = b by omega, h.2, and_self, if_true]
      · intro a _ ha; rw [if_neg]; intro hc; exact ha (Fin.ext (by simp; omega))
      · simp
    · rw [dif_neg h]; exact Finset.sum_eq_zero fun a _ => by rw [if_neg]; omega
  · by_cases h : (b : ℕ) + 1 = n ∧ 3 ≤ n
    · rw [dif_pos h, Finset.sum_eq_single ⟨n - 3, by omega⟩]
      · simp only [show n - 3 + 3 = n by omega, h.1, and_self, if_true]
      · intro a _ ha; rw [if_neg]; intro hc; exact ha (Fin.ext (by simp; omega))
      · simp
    · rw [dif_neg h]; exact Finset.sum_eq_zero fun a _ => by rw [if_neg]; omega

lemma U_mulVec_dynD (w : Vec n) (a : Fin n) :
    (companion (dynD n) *ᵥ w) a = w a - ∑ b : Fin n, if adjD n a b then w b else 0 := by
  have e : ∀ b, companion (dynD n) a b * w b = (if a = b then w b else 0) - (if adjD n a b then w b else 0) := by
    intro b; rw [companion_dynD]
    by_cases h1 : a = b
    · subst h1; have : ¬ adjD n a a := by simp only [adjD]; omega
      simp [this]
    · by_cases h2 : adjD n a b <;> simp [h1, h2]
  simp only [mulVec, dotProduct]
  rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp

lemma UT_mulVec_dynD (v : Vec n) (b : Fin n) :
    ((companion (dynD n))ᵀ *ᵥ v) b = v b - ∑ a : Fin n, if adjD n a b then v a else 0 := by
  have e : ∀ a, (companion (dynD n))ᵀ b a * v a = (if b = a then v a else 0) - (if adjD n a b then v a else 0) := by
    intro a; rw [transpose_apply, companion_dynD]
    by_cases h1 : a = b
    · subst h1; have : ¬ adjD n a a := by simp only [adjD]; omega
      simp [this]
    · have h1' : b ≠ a := Ne.symm h1
      by_cases h2 : adjD n a b <;> simp [h1, h1', h2]
  simp only [mulVec, dotProduct]
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp

/-- The interval `[a, b]` as a function on `ℕ`. -/
def ivN (a b : ℕ) (j : ℕ) : ℤ := if a ≤ j ∧ j ≤ b then 1 else 0

/-- `S2 k = [k, n-3] + e_{n-1}` (`ε_k + ε_{n-1}`). -/
def S2N (n k : ℕ) (j : ℕ) : ℤ := if (k ≤ j ∧ j + 3 ≤ n) ∨ j + 1 = n then 1 else 0

/-- `S3 a b = [a, b-1] + 2[b, n-3] + e_{n-2} + e_{n-1}` (`ε_a + ε_b`). -/
def S3N (n a b : ℕ) (j : ℕ) : ℤ :=
  if j + 3 ≤ n then (if a ≤ j ∧ j < b then 1 else if b ≤ j then 2 else 0) else if j + 2 ≤ n then 1
  else if j + 1 = n then 1 else 0

/-- Vectors from functions on `ℕ`. -/
def ofN (n : ℕ) (f : ℕ → ℤ) : Vec n := fun j => f j

lemma S3N_small {n j : ℕ} (h : j + 3 ≤ n) (a b : ℕ) :
    S3N n a b j = if a ≤ j ∧ j < b then 1 else if b ≤ j then 2 else 0 := by
  unfold S3N; rw [if_pos h]

lemma S3N_two {n j : ℕ} (h : j + 2 = n) (a b : ℕ) : S3N n a b j = 1 := by
  unfold S3N; rw [if_neg (by omega), if_pos (by omega)]

lemma S3N_one {n j : ℕ} (h : j + 1 = n) (a b : ℕ) : S3N n a b j = 1 := by
  unfold S3N; rw [if_neg (by omega), if_neg (by omega), if_pos h]

section Phi

variable (hn : 4 ≤ n)
include hn

/-- `Φ v = w` for `dynD`, checked on `ℕ`. -/
lemma coxeter_dynD_nat (fv fw : ℕ → ℤ)
    (h : ∀ a, a < n → fw a - (if a + 3 ≤ n then fw (a + 1) else 0) - (if a + 3 = n then fw (n - 1) else 0) =
      -(fv a - (if 1 ≤ a ∧ a + 2 ≤ n then fv (a - 1) else 0) - (if a + 1 = n then fv (n - 3) else 0))) :
    coxeter (dynD n) *ᵥ ofN n fv = ofN n fw := by
  apply coxeter_eq_of (dynD_isSkew n) (dynD_upper n)
  funext a
  rw [U_mulVec_dynD, Pi.neg_apply, UT_mulVec_dynD, sum_adj_up, sum_adj_down]
  have := h a a.isLt
  simp only [ofN]
  have e1 : (if h : (a : ℕ) + 3 ≤ n then fw (((⟨a + 1, by omega⟩ : Fin n)) : ℕ) else 0) =
      if (a : ℕ) + 3 ≤ n then fw (a + 1) else 0 := by split_ifs <;> rfl
  have e2 : (if h : (a : ℕ) + 3 = n then fw (((⟨n - 1, by omega⟩ : Fin n)) : ℕ) else 0) =
      if (a : ℕ) + 3 = n then fw (n - 1) else 0 := by split_ifs <;> rfl
  have e3 : (if h : 1 ≤ (a : ℕ) ∧ (a : ℕ) + 2 ≤ n then fv (((⟨a - 1, by omega⟩ : Fin n)) : ℕ) else 0) =
      if 1 ≤ (a : ℕ) ∧ (a : ℕ) + 2 ≤ n then fv (a - 1) else 0 := by split_ifs <;> rfl
  have e4 : (if h : (a : ℕ) + 1 = n ∧ 3 ≤ n then fv (((⟨n - 3, by omega⟩ : Fin n)) : ℕ) else 0) =
      if (a : ℕ) + 1 = n then fv (n - 3) else 0 := by
    by_cases h1 : (a : ℕ) + 1 = n
    · rw [dif_pos ⟨h1, by omega⟩, if_pos h1]
    · rw [dif_neg (by tauto), if_neg h1]
  rw [e1, e2, e3, e4]; linarith

/-- Case analysis on the position of `a` relative to the fork. -/
lemma fork_cases (a : ℕ) (ha : a < n) : a + 3 < n ∨ a + 3 = n ∨ a + 2 = n ∨ a + 1 = n := by omega

set_option maxHeartbeats 2000000 in
lemma T1 (a b : ℕ) (hab : a ≤ b) (hb : b + 4 ≤ n) :
    coxeter (dynD n) *ᵥ ofN n (ivN a b) = ofN n (ivN (a + 1) (b + 1)) := by
  apply coxeter_dynD_nat hn
  intro j hj
  rcases fork_cases hn j hj with h | h | h | h <;>
  · unfold ivN
    split_ifs <;> omega

set_option maxHeartbeats 2000000 in
lemma T2 (a : ℕ) (ha : a + 3 ≤ n) : coxeter (dynD n) *ᵥ ofN n (ivN a (n - 3)) = ofN n (S3N n 0 (a + 1)) := by
  apply coxeter_dynD_nat hn
  intro j hj
  rcases fork_cases hn j hj with h | h | h | h <;>
  · unfold ivN S3N
    split_ifs <;> omega

set_option maxHeartbeats 2000000 in
lemma T3 (a b : ℕ) (hab : a < b) (hb : b + 3 ≤ n) :
    coxeter (dynD n) *ᵥ ofN n (S3N n a b) = ofN n (S3N n (a + 1) (b + 1)) := by
  apply coxeter_dynD_nat hn
  intro j hj
  rcases fork_cases hn j hj with h | h | h | h
  · have h1 : j + 3 ≤ n := by omega
    have h2 : j + 1 + 3 ≤ n := by omega
    have h3 : j - 1 + 3 ≤ n := by omega
    rw [if_pos h1, if_neg (show ¬ (j + 3 = n) by omega), if_neg (show ¬ (j + 1 = n) by omega)]
    simp only [S3N_small h1, S3N_small h2, S3N_small h3]
    split_ifs <;> omega
  · have h1 : j + 3 ≤ n := by omega
    have h2 : j + 1 + 2 = n := by omega
    have h3 : n - 1 + 1 = n := by omega
    have h4 : j - 1 + 3 ≤ n := by omega
    rw [if_pos h1, if_pos h, if_pos (show 1 ≤ j ∧ j + 2 ≤ n by omega), if_neg (show ¬ (j + 1 = n) by omega)]
    simp only [S3N_small h1, S3N_two h2, S3N_one h3, S3N_small h4]
    split_ifs <;> omega
  · have h4 : j - 1 + 3 ≤ n := by omega
    rw [if_neg (show ¬ (j + 3 ≤ n) by omega), if_neg (show ¬ (j + 3 = n) by omega),
      if_pos (show 1 ≤ j ∧ j + 2 ≤ n by omega), if_neg (show ¬ (j + 1 = n) by omega)]
    simp only [S3N_two h, S3N_small h4]
    split_ifs <;> omega
  · have h4 : n - 3 + 3 ≤ n := by omega
    rw [if_neg (show ¬ (j + 3 ≤ n) by omega), if_neg (show ¬ (j + 3 = n) by omega),
      if_neg (show ¬ (1 ≤ j ∧ j + 2 ≤ n) by omega), if_pos h]
    simp only [S3N_one h, S3N_small h4]
    split_ifs <;> omega

set_option maxHeartbeats 2000000 in
lemma T4 (a : ℕ) (ha : a + 3 ≤ n) : coxeter (dynD n) *ᵥ ofN n (ivN a (n - 2)) = ofN n (S2N n (a + 1)) := by
  apply coxeter_dynD_nat hn
  intro j hj
  rcases fork_cases hn j hj with h | h | h | h <;>
  · unfold ivN S2N
    split_ifs <;> omega

set_option maxHeartbeats 2000000 in
lemma T5 (a : ℕ) (ha : a + 3 ≤ n) : coxeter (dynD n) *ᵥ ofN n (S2N n a) = ofN n (ivN (a + 1) (n - 2)) := by
  apply coxeter_dynD_nat hn
  intro j hj
  rcases fork_cases hn j hj with h | h | h | h <;>
  · unfold ivN S2N
    split_ifs <;> omega

end Phi

section Classes

variable (hn : 4 ≤ n)
include hn

lemma ofN_neg (f : ℕ → ℤ) : -ofN n f = ofN n (fun j => -f j) := rfl

/-- `[P_j]` from `Uᵀ x = e_j`. -/
lemma projClass_dynD_of (j : Fin n) (fx : ℕ → ℤ)
    (h : ∀ b, b < n → fx b - (if 1 ≤ b ∧ b + 2 ≤ n then fx (b - 1) else 0) -
      (if b + 1 = n then fx (n - 3) else 0) = if b = (j : ℕ) then 1 else 0) :
    projClass (dynD n) j = ofN n fx := by
  apply companion_transpose_mulVec_injective (dynD n)
  rw [companion_transpose_mulVec_projClass]
  funext b
  rw [UT_mulVec_dynD, sum_adj_down]
  have := h b b.isLt
  simp only [ofN, simple, Pi.single_apply, Fin.ext_iff] at this ⊢
  have e3 : (if h : 1 ≤ (b : ℕ) ∧ (b : ℕ) + 2 ≤ n then fx (((⟨b - 1, by omega⟩ : Fin n)) : ℕ) else 0) =
      if 1 ≤ (b : ℕ) ∧ (b : ℕ) + 2 ≤ n then fx (b - 1) else 0 := by split_ifs <;> rfl
  have e4 : (if h : (b : ℕ) + 1 = n ∧ 3 ≤ n then fx (((⟨n - 3, by omega⟩ : Fin n)) : ℕ) else 0) =
      if (b : ℕ) + 1 = n then fx (n - 3) else 0 := by
    by_cases h1 : (b : ℕ) + 1 = n
    · rw [dif_pos ⟨h1, by omega⟩, if_pos h1]
    · rw [dif_neg (by tauto), if_neg h1]
  rw [e3, e4]; linarith

/-- `[I_i]` from `U w = e_i`. -/
lemma injClass_dynD_of (i : Fin n) (fw : ℕ → ℤ)
    (h : ∀ a, a < n → fw a - (if a + 3 ≤ n then fw (a + 1) else 0) - (if a + 3 = n then fw (n - 1) else 0) =
      if a = (i : ℕ) then 1 else 0) :
    injClass (dynD n) i = ofN n fw := by
  have hU : companion (dynD n) *ᵥ ofN n fw = simple i := by
    funext a
    rw [U_mulVec_dynD, sum_adj_up]
    have := h a a.isLt
    simp only [ofN, simple, Pi.single_apply, Fin.ext_iff] at this ⊢
    have e1 : (if h : (a : ℕ) + 3 ≤ n then fw (((⟨a + 1, by omega⟩ : Fin n)) : ℕ) else 0) =
        if (a : ℕ) + 3 ≤ n then fw (a + 1) else 0 := by split_ifs <;> rfl
    have e2 : (if h : (a : ℕ) + 3 = n then fw (((⟨n - 1, by omega⟩ : Fin n)) : ℕ) else 0) =
        if (a : ℕ) + 3 = n then fw (n - 1) else 0 := by split_ifs <;> rfl
    rw [e1, e2]; linarith
  rw [← companion_mulVec_injClass (dynD n) i] at hU
  have := congrArg (companionInv (dynD n) *ᵥ ·) hU
  simp only [mulVec_mulVec, companionInv_mul, one_mulVec] at this
  exact this.symm

lemma projClass_dynD_chain (j : Fin n) (hj : (j : ℕ) + 3 ≤ n) :
    projClass (dynD n) j = ofN n (S3N n j (n - 2)) := by
  apply projClass_dynD_of hn
  intro b hb
  unfold S3N
  split_ifs <;> omega

lemma projClass_dynD_leaf (j : Fin n) (hj : n ≤ (j : ℕ) + 2) :
    projClass (dynD n) j = ofN n (ivN j j) := by
  apply projClass_dynD_of hn
  intro b hb
  unfold ivN
  have := j.isLt
  split_ifs <;> omega

lemma injClass_dynD_path (i : Fin n) (hi : (i : ℕ) + 2 ≤ n) : injClass (dynD n) i = ofN n (ivN 0 i) := by
  apply injClass_dynD_of hn
  intro a ha
  unfold ivN
  split_ifs <;> omega

lemma injClass_dynD_last (i : Fin n) (hi : (i : ℕ) + 1 = n) : injClass (dynD n) i = ofN n (S2N n 0) := by
  apply injClass_dynD_of hn
  intro a ha
  unfold S2N
  split_ifs <;> omega

end Classes

section Orbits

variable (hn : 4 ≤ n)
include hn

lemma coxeter_neg_ofN {f g : ℕ → ℤ} (h : coxeter (dynD n) *ᵥ ofN n f = ofN n g) :
    coxeter (dynD n) *ᵥ ofN n (fun j => -f j) = ofN n (fun j => -g j) := by
  rw [← ofN_neg hn, mulVec_neg, h]; rfl

/-- An orbit described by `O` with `O 1 = Φ [P_i]` and `Φ (O t) = O (t+1)`. -/
lemma orbit_of (i : Fin n) (O : ℕ → ℕ → ℤ) (K : ℕ)
    (h1 : coxeter (dynD n) *ᵥ projClass (dynD n) i = ofN n (O 1))
    (hs : ∀ t, 1 ≤ t → t < K → coxeter (dynD n) *ᵥ ofN n (O t) = ofN n (O (t + 1))) :
    ∀ t, 1 ≤ t → t ≤ K → (coxeter (dynD n) *ᵥ ·)^[t] (projClass (dynD n) i) = ofN n (O t) := by
  intro t ht1 htK
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · simpa using h1
    · rw [Function.iterate_succ_apply', ih htp (by omega), hs t htp (by omega)]

lemma posDef_dynD : FiniteType.PosDef (cartan (dynD n)) :=
  DynkinFamily.posDef_cartan (X := DynkinFamily.D) hn

lemma ofN_ne {f g : ℕ → ℤ} (c : ℕ) (hc : c < n) (h : f c ≠ g c) : ofN n f ≠ ofN n g := fun e => by
  have := congrFun e ⟨c, hc⟩; exact h this

/-- **Every `τ`-segment of `D_n` has length `n`.** -/
theorem rr_dynD (i : Fin n) : rr (dynD n) i = n := by
  have hi := i.isLt
  have hQ := dynD_isSkew n
  have hup := dynD_upper n
  have hpd := posDef_dynD hn
  rcases (show (i : ℕ) + 3 ≤ n ∨ (i : ℕ) + 2 = n ∨ (i : ℕ) + 1 = n by omega) with hc | hc | hc
  · -- chain vertex
    set O : ℕ → ℕ → ℤ := fun t => if t + i + 2 ≤ n then (fun j => -ivN (t - 1) (i + t - 1) j)
      else (fun j => -S3N n (t + i + 1 - n) (t - 1) j) with hO
    have horb := orbit_of hn i O (n - 1) (by
        rw [coxeter_mulVec_projClass hQ hup, injClass_dynD_path hn i (by omega), ofN_neg hn]
        simp only [hO, if_pos (show 1 + (i : ℕ) + 2 ≤ n by omega), Nat.sub_self, Nat.add_sub_cancel])
      (by
        intro t ht1 htK
        by_cases h1 : t + 1 + i + 2 ≤ n
        · simp only [hO, if_pos h1, if_pos (show t + i + 2 ≤ n by omega)]
          apply coxeter_neg_ofN hn
          rw [T1 hn _ _ (by omega) (by omega)]; congr 2 <;> omega
        · by_cases h2 : t + i + 2 = n
          · simp only [hO, if_neg h1, if_pos (show t + i + 2 ≤ n by omega)]
            apply coxeter_neg_ofN hn
            rw [show i + t - 1 = n - 3 by omega, T2 hn _ (by omega)]
            congr 2 <;> omega
          · simp only [hO, if_neg h1, if_neg (show ¬ (t + i + 2 ≤ n) by omega)]
            apply coxeter_neg_ofN hn
            rw [T3 hn _ _ (by omega) (by omega)]
            congr 2 <;> omega)
    suffices rr (dynD n) i = n - 1 + 1 by omega
    refine rr_eq_of_coxeter hQ hup hpd i (n - 1) (by omega) ?_ ?_ ?_
    · intro t ht1 htK r
      rw [horb t ht1 htK]
      simp only [hO, ofN]
      split_ifs <;> (try unfold ivN) <;> (try unfold S3N) <;> beta_reduce <;> split_ifs <;> omega
    · intro t ht1 htK j
      rw [horb t ht1 (by omega)]
      have hj := j.isLt
      by_cases hjc : (j : ℕ) + 3 ≤ n
      · rw [projClass_dynD_chain hn j hjc, ofN_neg hn]
        by_cases h1 : t + i + 2 ≤ n
        · apply ofN_ne hn (n - 1) (by omega)
          simp only [hO, if_pos h1]; unfold ivN S3N; split_ifs <;> omega
        · apply ofN_ne hn (t - 1) (by omega)
          simp only [hO, if_neg h1]; unfold S3N; split_ifs <;> omega
      · rw [projClass_dynD_leaf hn j (by omega), ofN_neg hn]
        by_cases h1 : t + i + 2 ≤ n
        · rcases (show (j : ℕ) + 2 = n ∨ (j : ℕ) + 1 = n by omega) with hj2 | hj2
          · apply ofN_ne hn (n - 2) (by omega)
            simp only [hO, if_pos h1]; unfold ivN; split_ifs <;> omega
          · apply ofN_ne hn (n - 1) (by omega)
            simp only [hO, if_pos h1]; unfold ivN; split_ifs <;> omega
        · apply ofN_ne hn (t - 1) (by omega)
          simp only [hO, if_neg h1]; unfold S3N ivN; split_ifs <;> omega
    · refine ⟨i, ?_⟩
      rw [horb (n - 1) (by omega) le_rfl, projClass_dynD_chain hn i hc, ofN_neg hn]
      simp only [hO, if_neg (show ¬ (n - 1 + (i : ℕ) + 2 ≤ n) by omega)]
      congr 2; funext j; congr 2 <;> omega
  · -- leaf `n-2`
    set O : ℕ → ℕ → ℤ := fun t => if t % 2 = 1 then (fun j => -ivN (t - 1) (n - 2) j)
      else (fun j => -S2N n (t - 1) j) with hO
    have horb := orbit_of hn i O (n - 1) (by
        rw [coxeter_mulVec_projClass hQ hup, injClass_dynD_path hn i (by omega), ofN_neg hn]
        simp only [hO, Nat.one_mod, if_true, Nat.sub_self, show (i : ℕ) = n - 2 by omega])
      (by
        intro t ht1 htK
        rcases Nat.mod_two_eq_zero_or_one t with hp | hp
        · simp only [hO, hp, show (t + 1) % 2 = 1 by omega, if_true, zero_ne_one, if_false]
          apply coxeter_neg_ofN hn
          rw [T5 hn _ (by omega)]; congr 2; omega
        · simp only [hO, hp, show (t + 1) % 2 = 0 by omega, if_true, zero_ne_one, if_false]
          apply coxeter_neg_ofN hn
          rw [T4 hn _ (by omega)]; congr 2; omega)
    suffices rr (dynD n) i = n - 1 + 1 by omega
    refine rr_eq_of_coxeter hQ hup hpd i (n - 1) (by omega) ?_ ?_ ?_
    · intro t ht1 htK r
      rw [horb t ht1 htK]
      simp only [hO, ofN]
      split_ifs <;> (try unfold ivN) <;> (try unfold S2N) <;> beta_reduce <;> split_ifs <;> omega
    · intro t ht1 htK j
      rw [horb t ht1 (by omega)]
      have hj := j.isLt
      by_cases hjc : (j : ℕ) + 3 ≤ n
      · rw [projClass_dynD_chain hn j hjc, ofN_neg hn]
        rcases Nat.mod_two_eq_zero_or_one t with hp | hp
        · apply ofN_ne hn (n - 2) (by omega)
          simp only [hO, hp, zero_ne_one, if_false]; unfold S2N S3N; split_ifs <;> omega
        · apply ofN_ne hn (n - 1) (by omega)
          simp only [hO, hp, if_true]; unfold ivN S3N; split_ifs <;> omega
      · rw [projClass_dynD_leaf hn j (by omega), ofN_neg hn]
        rcases Nat.mod_two_eq_zero_or_one t with hp | hp
        · rcases (show (j : ℕ) + 2 = n ∨ (j : ℕ) + 1 = n by omega) with hj2 | hj2
          · apply ofN_ne hn (n - 2) (by omega)
            simp only [hO, hp, zero_ne_one, if_false]; unfold S2N ivN; split_ifs <;> omega
          · apply ofN_ne hn (n - 3) (by omega)
            simp only [hO, hp, zero_ne_one, if_false]; unfold S2N ivN; split_ifs <;> omega
        · rcases (show (j : ℕ) + 2 = n ∨ (j : ℕ) + 1 = n by omega) with hj2 | hj2
          · apply ofN_ne hn (n - 3) (by omega)
            simp only [hO, hp, if_true]; unfold ivN; split_ifs <;> omega
          · apply ofN_ne hn (n - 1) (by omega)
            simp only [hO, hp, if_true]; unfold ivN; split_ifs <;> omega
    · rcases Nat.mod_two_eq_zero_or_one (n - 1) with hp | hp
      · refine ⟨⟨n - 1, by omega⟩, ?_⟩
        rw [horb (n - 1) (by omega) le_rfl, projClass_dynD_leaf hn _ (by simp; omega), ofN_neg hn]
        simp only [hO, hp, zero_ne_one, if_false]
        first | rfl | (congr 1; funext j; unfold S2N ivN; split_ifs <;> omega)
      · refine ⟨i, ?_⟩
        rw [horb (n - 1) (by omega) le_rfl, projClass_dynD_leaf hn i (by omega), ofN_neg hn]
        simp only [hO, hp, if_true]
        first | rfl | (congr 1; funext j; unfold ivN; split_ifs <;> omega)
  · -- leaf `n-1`
    set O : ℕ → ℕ → ℤ := fun t => if t % 2 = 1 then (fun j => -S2N n (t - 1) j)
      else (fun j => -ivN (t - 1) (n - 2) j) with hO
    have horb := orbit_of hn i O (n - 1) (by
        rw [coxeter_mulVec_projClass hQ hup, injClass_dynD_last hn i hc, ofN_neg hn]
        simp only [hO, Nat.one_mod, if_true, Nat.sub_self])
      (by
        intro t ht1 htK
        rcases Nat.mod_two_eq_zero_or_one t with hp | hp
        · simp only [hO, hp, show (t + 1) % 2 = 1 by omega, if_true, zero_ne_one, if_false]
          apply coxeter_neg_ofN hn
          rw [T4 hn _ (by omega)]; congr 2; omega
        · simp only [hO, hp, show (t + 1) % 2 = 0 by omega, if_true, zero_ne_one, if_false]
          apply coxeter_neg_ofN hn
          rw [T5 hn _ (by omega)]; congr 2; omega)
    suffices rr (dynD n) i = n - 1 + 1 by omega
    refine rr_eq_of_coxeter hQ hup hpd i (n - 1) (by omega) ?_ ?_ ?_
    · intro t ht1 htK r
      rw [horb t ht1 htK]
      simp only [hO, ofN]
      split_ifs <;> (try unfold ivN) <;> (try unfold S2N) <;> beta_reduce <;> split_ifs <;> omega
    · intro t ht1 htK j
      rw [horb t ht1 (by omega)]
      have hj := j.isLt
      by_cases hjc : (j : ℕ) + 3 ≤ n
      · rw [projClass_dynD_chain hn j hjc, ofN_neg hn]
        rcases Nat.mod_two_eq_zero_or_one t with hp | hp
        · apply ofN_ne hn (n - 1) (by omega)
          simp only [hO, hp, zero_ne_one, if_false]; unfold ivN S3N; split_ifs <;> omega
        · apply ofN_ne hn (n - 2) (by omega)
          simp only [hO, hp, if_true]; unfold S2N S3N; split_ifs <;> omega
      · rw [projClass_dynD_leaf hn j (by omega), ofN_neg hn]
        rcases Nat.mod_two_eq_zero_or_one t with hp | hp
        · rcases (show (j : ℕ) + 2 = n ∨ (j : ℕ) + 1 = n by omega) with hj2 | hj2
          · apply ofN_ne hn (n - 3) (by omega)
            simp only [hO, hp, zero_ne_one, if_false]; unfold ivN; split_ifs <;> omega
          · apply ofN_ne hn (n - 1) (by omega)
            simp only [hO, hp, zero_ne_one, if_false]; unfold ivN; split_ifs <;> omega
        · rcases (show (j : ℕ) + 2 = n ∨ (j : ℕ) + 1 = n by omega) with hj2 | hj2
          · apply ofN_ne hn (n - 2) (by omega)
            simp only [hO, hp, if_true]; unfold S2N ivN; split_ifs <;> omega
          · apply ofN_ne hn (n - 3) (by omega)
            simp only [hO, hp, if_true]; unfold S2N ivN; split_ifs <;> omega
    · rcases Nat.mod_two_eq_zero_or_one (n - 1) with hp | hp
      · refine ⟨⟨n - 2, by omega⟩, ?_⟩
        rw [horb (n - 1) (by omega) le_rfl, projClass_dynD_leaf hn _ (by simp; omega), ofN_neg hn]
        simp only [hO, hp, zero_ne_one, if_false]
        first | rfl | (congr 1; funext j; unfold ivN; split_ifs <;> omega)
      · refine ⟨i, ?_⟩
        rw [horb (n - 1) (by omega) le_rfl, projClass_dynD_leaf hn i (by omega), ofN_neg hn]
        simp only [hO, hp, if_true]
        first | rfl | (congr 1; funext j; unfold S2N ivN; split_ifs <;> omega)

end Orbits

/-! ### Deleting vertices -/

/-- `D_{m+1} ∖ leaf = A_m`. -/
theorem Qdel_dynD_leaf (m : ℕ) (i : Fin (m + 1)) (hi : m ≤ (i : ℕ) + 1) (hm : 3 ≤ m) :
    Qdel (dynD (m + 1)) i = dynA m := by
  ext a b
  have := a.isLt; have := b.isLt; have := i.isLt
  simp only [Qdel, submatrix_apply, dynD, adjD, dynA, val_succAbove]
  split_ifs <;> omega

/-- `D_{m+1} ∖ i = A_i ⊔ D_{m-i}` for a vertex `i` of the long arm. -/
theorem NQ_Qdel_dynD_chain (m : ℕ) (i : Fin (m + 1)) (hi : (i : ℕ) + 3 ≤ m + 1) :
    NQ (Qdel (dynD (m + 1)) i) = NQ (dynA i) * NQ (dynD (m - i)) := by
  have hi' := i.isLt
  set e : Fin i ⊕ Fin (m - i) ≃ Fin m := finSumFinEquiv.trans (finCongr (by omega)) with he
  have hl : ∀ x : Fin i, ((e (.inl x)) : ℕ) = x := fun x => by simp [he]
  have hr : ∀ y : Fin (m - i), ((e (.inr y)) : ℕ) = i + y := fun y => by simp [he]
  have h0 : ∀ x y, Qdel (dynD (m + 1)) i (e (.inl x)) (e (.inr y)) = 0 := by
    intro x y
    simp only [Qdel, submatrix_apply, dynD, adjD, val_succAbove, hl, hr]
    have := x.isLt; have := y.isLt
    split_ifs <;> omega
  rw [NQ_split e (Qdel_isSkew (dynD_isSkew _) i) (Qdel_upper (dynD_upper _) i) h0]
  congr 2
  · ext x y
    simp only [Qdel, submatrix_apply, Function.comp_apply, dynD, adjD, dynA, val_succAbove, hl]
    have := x.isLt; have := y.isLt
    split_ifs <;> omega
  · ext x y
    simp only [Qdel, submatrix_apply, Function.comp_apply, dynD, adjD, val_succAbove, hr]
    have := x.isLt; have := y.isLt
    split_ifs <;> omega

lemma NQ_dynD_two : NQ (dynD 2) = 4 := by
  set e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv with he
  have h0 : ∀ x y, dynD 2 (e (.inl x)) (e (.inr y)) = 0 := by
    intro x y; simp only [dynD, adjD]; split_ifs <;> omega
  rw [NQ_split e (dynD_isSkew 2) (dynD_upper 2) h0]
  have e1 : (dynD 2).submatrix (e ∘ .inl) (e ∘ .inl) = dynA 1 := by
    ext a b; simp only [submatrix_apply, Function.comp_apply, dynD, adjD, dynA]; split_ifs <;> omega
  have e2 : (dynD 2).submatrix (e ∘ .inr) (e ∘ .inr) = dynA 1 := by
    ext a b; simp only [submatrix_apply, Function.comp_apply, dynD, adjD, dynA]; split_ifs <;> omega
  rw [e1, e2, NQ_dynA, catalan_two]

lemma NQ_dynD_three : NQ (dynD 3) = 14 := by
  have habs : ∀ i j : Fin 3, |dynD 3 ((Equiv.swap 0 1) i) ((Equiv.swap 0 1) j)| = |dynA 3 i j| := by decide
  have hpdA : FiniteType.PosDef (cartan (dynA 3)) := posDef_dynA (by norm_num)
  have hpdD : FiniteType.PosDef (cartan (dynD 3)) := posDef_of_abs _ habs hpdA
  have hX : DynkinFamily.A.Valid 3 := by simp [DynkinFamily.Valid]
  have hmD : MutEquiv (dynD 3) (DynkinFamily.A.quiver 3) :=
    IsOrientationOf.mutEquiv_quiver hX ⟨dynD_isSkew 3, _, habs⟩
  have hmA : MutEquiv (dynA 3) (DynkinFamily.A.quiver 3) := ⟨[], 1, by simp [relabel]; rfl⟩
  rw [NQ_eq (m := 2) (dynD_isSkew 3) (dynD_upper 3) hpdD (dynA_isSkew 3) (dynA_upper 3) hpdA hX hmD hmA,
    NQ_dynA]
  have h3 : (3 + 2) * catalan 4 = 2 * (2 * 3 + 1) * catalan 3 := catalan_rec 3
  rw [catalan_three] at h3
  show catalan 4 = 14
  omega

/-- **`N(D_k) = (3k-2) C_{k-1}`** (`= (3k-2)/k · C(2k-2, k-1)`), for `k ≥ 2` (`D_2 = A_1 ⊔ A_1`,
`D_3 = A_3`). -/
theorem NQ_dynD (k : ℕ) (hk : 2 ≤ k) : NQ (dynD k) = (3 * k - 2) * catalan (k - 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | hk4
    · rw [NQ_dynD_two, catalan_one]
    · rw [NQ_dynD_three, catalan_two]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hrec := recursion (dynD_isSkew (m + 1)) (dynD_upper (m + 1)) (posDef_dynD hk4)
      simp only [rr_dynD hk4] at hrec
      rw [← Finset.mul_sum] at hrec
      have hN := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) hrec
      rw [hN]
      have hterm : ∀ i : Fin (m + 1), NQ (Qdel (dynD (m + 1)) i) =
          if (i : ℕ) + 3 ≤ m + 1 then catalan ((i : ℕ) + 1) * ((3 * (m - i) - 2) * catalan (m - i - 1))
          else catalan (m + 1) := by
        intro i
        split_ifs with hi
        · rw [NQ_Qdel_dynD_chain m i hi, NQ_dynA, ih (m - i) (by omega) (by omega)]
        · rw [Qdel_dynD_leaf m i (by omega) (by omega), NQ_dynA]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      rw [Fin.sum_univ_eq_sum_range (fun i => if i + 3 ≤ m + 1 then
        catalan (i + 1) * ((3 * (m - i) - 2) * catalan (m - i - 1)) else catalan (m + 1))]
      obtain ⟨p, rfl⟩ : ∃ p, m = p + 2 := ⟨m - 2, by omega⟩
      rw [Finset.sum_range_succ, Finset.sum_range_succ, if_neg (by omega), if_neg (by omega)]
      rw [Finset.sum_congr rfl fun i hi => if_pos (by rw [Finset.mem_range] at hi; omega)]
      have hD := typeD_identity (p + 3) (by omega)
      rw [Finset.sum_Ico_eq_sum_range] at hD
      have e : ∑ i ∈ Finset.range (p + 3 - 1 - 1), catalan (1 + i) * ((3 * (p + 3 - (1 + i)) - 2) *
          catalan (p + 3 - (1 + i) - 1)) =
          ∑ i ∈ Finset.range (p + 1), catalan (i + 1) * ((3 * (p + 2 - i) - 2) * catalan (p + 2 - i - 1)) := by
        rw [show p + 3 - 1 - 1 = p + 1 by omega]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [show 1 + i = i + 1 by omega, show p + 3 - (i + 1) = p + 2 - i by omega]
      rw [e] at hD
      rw [show p + 2 + 1 - 1 = p + 2 by omega]
      rw [show p + 3 - 1 = p + 2 by omega] at hD
      rw [show p + 2 + 1 = p + 3 from rfl]
      omega

/-- `|Realized (dynD n)| = n²`. -/
theorem card_realized_dynD (hn : 4 ≤ n) : (Realized (dynD n)).ncard = n * n := by
  rw [ncard_realized_eq_sum (dynD_isSkew n) (dynD_upper n) (posDef_dynD hn)]
  simp [rr_dynD hn]

end QuiverMutation.FZCount
