import QuiverMutation.PAIndepStair.PlayOrd

/-!
# The zero-led size norm: values and the fundamental-sequence bound

`docs/formalization-survey/mira2/STAIR-BLUEPRINT.md` §2; agent MIRA2S. Our analogue of A. Kapila
(hexagonmath.org 2611.00281v1), Lemma 6.5, for the norm `nz α = cost (sz α)`:

* `nz_ofNat` (`‖m‖ = m`), `sz_succ`/`nz_addNat` (`‖γ + K‖ = ‖γ‖ + K`), `nz_omega_mul` (`‖ω·k‖ = 3k`),
  `nz_omega_sq` (`‖ω²‖ = 5`);
* `nz_fund_le`: `‖λ[y]‖ ≤ (y+1)‖λ‖` (Kapila, Lemma 6.5(v));
* `F_two_le`: `F_2 y ≤ 2^(y+1) (y+1)`.
-/

namespace PAIndepStair

open PAIndep PAIndep.CNF PAIndep.E0

/-- Weighted cost `Σ (w + 1 + j)`. -/
def nu (j : ℕ) : Word → ℕ
  | [] => 0
  | w :: W => w + 1 + j + nu j W

@[simp] theorem nu_nil (j : ℕ) : nu j [] = 0 := rfl
@[simp] theorem nu_cons (j w : ℕ) (W : Word) : nu j (w :: W) = w + 1 + j + nu j W := rfl
@[simp] theorem nu_append (j : ℕ) (U V : Word) : nu j (U ++ V) = nu j U + nu j V := by
  induction U with
  | nil => simp
  | cons u us ih => simp [ih]; omega

theorem nu_lift (j : ℕ) (W : Word) : nu j (lift W) = nu (j + 1) W := by
  induction W with
  | nil => rfl
  | cons w ws ih => simp [ih]; omega

theorem nu_zero_eq_cost (W : Word) : nu 0 W = cost W := by
  induction W with
  | nil => rfl
  | cons w ws ih => simp [ih]

theorem nu_rp (j : ℕ) (B : Word) (m : ℕ) : nu j (rp B m) = m * nu j B := by
  induction m with
  | zero => simp
  | succ m ih => rw [rp_succ, nu_append, ih]; ring

/-- For a successor `g`, the zero-led word of `g` is that of its predecessor followed by `0`. -/
theorem sz_of_isSucc : ∀ (g : CNF), NF g → isSucc g = true → ∀ k, sz g = sz (CNF.fund g k) ++ [0]
  | zero, _, hs, _ => by simp [isSucc] at hs
  | term e n (term e' n' a'), h, hs, k => by
      rw [isSucc_term_of_ne (by simp)] at hs
      rw [show CNF.fund (term e n (term e' n' a')) k = term e n (CNF.fund (term e' n' a') k) from rfl,
        sz_term e n (term e' n' a'), sz_term e n (CNF.fund (term e' n' a') k),
        sz_of_isSucc _ h.tail hs k]
      simp
  | term zero 0 zero, _, _, _ => by simp [sz_term, CNF.fund]
  | term zero (m + 1) zero, _, _, _ => by
      simp only [CNF.fund, sz_term]
      rw [List.replicate_succ' (n := m + 1)]; simp
  | term (term f p b) n zero, _, hs, _ => by simp [isSucc] at hs

theorem nu_sz_fund_aux : ∀ (M : ℕ) (α : CNF), sizeOf α ≤ M → NF α → ∀ (j y : ℕ),
    nu j (sz (CNF.fund α y)) ≤ (y + 1) * nu j (sz α) := by
  intro M
  induction M with
  | zero =>
    intro α hM
    cases α with
    | zero => intro _ j y; simp [CNF.fund]
    | term e n a => simp at hM
  | succ M ih =>
    intro α hM hα j y
    match α, hα with
    | zero, _ => simp [CNF.fund]
    | term e n (term e' n' a'), hα =>
      simp only [CNF.term.sizeOf_spec] at hM
      rw [show CNF.fund (term e n (term e' n' a')) y = term e n (CNF.fund (term e' n' a') y) from rfl,
        sz_term_rp e n (term e' n' a'), sz_term_rp e n (CNF.fund (term e' n' a') y), nu_append, nu_append]
      have := ih (term e' n' a') (by simp only [CNF.term.sizeOf_spec] at hM ⊢; omega) hα.tail j y
      nlinarith
    | term zero 0 zero, _ => simp [CNF.fund]
    | term zero (m + 1) zero, _ =>
      simp only [CNF.fund, sz_term_rp, nu_append, nu_rp, sz_zero, lift_nil, nu_cons, nu_nil]
      have h1 : (m + 1) * (0 + 1 + j + 0) ≤ (m + 1 + 1) * (0 + 1 + j + 0) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (m + 1 + 1) * (0 + 1 + j + 0) ≤ (y + 1) * ((m + 1 + 1) * (0 + 1 + j + 0)) :=
        Nat.le_mul_of_pos_left _ (by omega)
      linarith
    | term (term f p b) n zero, hα =>
      simp only [CNF.term.sizeOf_spec] at hM
      have hgN : NF (term f p b) := hα.exp
      have hgs : sizeOf (term f p b) ≤ M := by simp only [CNF.term.sizeOf_spec] at hM ⊢; omega
      have hw : nu j (sz (wfun (term f p b) y)) ≤ (y + 1) * nu j (0 :: lift (sz (term f p b))) := by
        simp only [wfun]
        split_ifs with hs
        · rw [sz_term_rp (CNF.fund (term f p b) y) y zero, nu_append, nu_rp]
          simp only [sz_zero, nu_nil, add_zero, nu_cons, nu_lift]
          rw [sz_of_isSucc _ hgN hs y, nu_append]
          simp only [nu_cons, nu_nil]
          nlinarith
        · rw [sz_term_rp (CNF.fund (term f p b) y) 0 zero, nu_append, nu_rp]
          simp only [sz_zero, nu_nil, add_zero, nu_cons, nu_lift]
          have := ih _ hgs hgN (j + 1) y
          nlinarith
      cases n with
      | zero =>
        rw [fund_opow_zero]
        have h0 : sz (term (term f p b) 0 zero) = 0 :: lift (sz (term f p b)) := by simp [sz_term]
        rw [h0]; exact hw
      | succ m =>
        rw [fund_opow_succ, sz_term_rp (term f p b) m (wfun (term f p b) y),
          sz_term_rp (term f p b) (m + 1) zero, nu_append, nu_append, nu_rp, nu_rp, sz_zero, nu_nil,
          add_zero]
        generalize nu j (0 :: lift (sz (term f p b))) = A at hw ⊢
        generalize nu j (sz (wfun (term f p b) y)) = B at hw ⊢
        have h1 : (m + 1) * A ≤ (y + 1) * ((m + 1) * A) := Nat.le_mul_of_pos_left _ (by omega)
        have h2 : (y + 1) * ((m + 1 + 1) * A) = (y + 1) * ((m + 1) * A) + (y + 1) * A := by ring
        linarith

/-- **`‖λ[y]‖ ≤ (y+1)‖λ‖`** (Kapila, Lemma 6.5(v), for the zero-led size). -/
theorem nz_fund_le {α : CNF} (hα : NF α) (y : ℕ) : nz (fund α y) ≤ (y + 1) * nz α := by
  have := nu_sz_fund_aux _ α le_rfl hα 0 y
  simpa [nz, nu_zero_eq_cost] using this

/-! ### Values -/

theorem sz_ofNat : ∀ m, sz (CNF.ofNat m) = List.replicate m 0
  | 0 => rfl
  | m + 1 => by simp [CNF.ofNat, sz_term, rp]

theorem nz_ofNat (m : ℕ) : nz (CNF.ofNat m) = m := by
  simp [nz, sz_ofNat]

theorem sz_succ : ∀ {α : CNF}, NF α → sz (CNF.succ α) = sz α ++ [0]
  | zero, _ => rfl
  | term e n a, h => by
      by_cases he : e = zero
      · subst he
        have ha : a = zero := ExpLt.eq_zero_of_zero h.expLt
        subst ha
        simp only [CNF.succ, if_true, sz_term]
        rw [List.replicate_succ']; simp
      · simp only [CNF.succ, he, if_false, sz_term]
        rw [sz_succ h.tail]; simp

theorem nz_succ {α : CNF} (h : NF α) : nz (CNF.succ α) = nz α + 1 := by
  simp [nz, sz_succ h]

theorem nz_addNat (a : E0) : ∀ d, nz (addNat a d).1 = nz a.1 + d
  | 0 => rfl
  | d + 1 => by
      show nz (CNF.succ (addNat a d).1) = _
      rw [nz_succ (addNat a d).2, nz_addNat a d]; ring

/-- `ω·(k+1)`. -/
def omul1 (k : ℕ) : CNF := term (CNF.ofNat 1) k zero

theorem sz_omul1 (k : ℕ) : sz (omul1 k) = rp [0, 1] (k + 1) := by
  simp [omul1, sz_term_rp, CNF.ofNat, sz_term, rp, lift]

theorem nz_omul1 (k : ℕ) : nz (omul1 k) = 3 * (k + 1) := by
  rw [nz, sz_omul1, ← nu_zero_eq_cost, nu_rp]; simp; ring

/-- `ω²`. -/
def osq : CNF := term (CNF.ofNat 2) 0 zero

theorem sz_osq : sz osq = [0, 1, 1] := by simp [osq, sz_term_rp, CNF.ofNat, sz_term, rp, lift]

theorem nz_osq : nz osq = 5 := by simp [nz, sz_osq]

/-! ### `F_2` -/

theorem iter_two_mul_add_one (k y : ℕ) : (fun x => 2 * x + 1)^[k] y + 1 = 2 ^ k * (y + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    show 2 * ((fun x => 2 * x + 1)^[k] y) + 1 + 1 = _
    nlinarith [ih]

theorem F_two_le (y : ℕ) : F (succ (succ 0)) y + 1 = 2 ^ (y + 1) * (y + 1) := by
  rw [F_succ]
  have : F (succ 0) = fun x => 2 * x + 1 := funext F_one
  rw [this, iter_two_mul_add_one]

end PAIndepStair
