import QuiverMutation.LowerBound

/-!
# Lower bound for the adjacent-descent program: `U_k` needs `k/2 + 1` moves under any move rule

The move model is the adjacent-descent program of `docs/adjacent-descent/PROVER-PROMPT-STEPBOUND.md` §1
("States, moves and the first-found rule"):

* a **state** is an ordered family `(γ₁, …, γₙ)` of integer vectors (an ordered basis whose χ-Gram matrix
  `G_ab = χ(γ_a, γ_b) = γ_aᵀ U γ_b` is upper unitriangular);
* **precedence** `≺` is the transitive closure of "`a < b` and `G_ab ≠ 0`"; a pair `a < b` is *wiggle-adjacent* if no
  `r` has `a ≺ r ≺ b`;
* **moves** at a wiggle-adjacent pair with `α = G_ab > 0`: with `L = {r ∈ (a,b) : r ≺ b}`, `R` the rest of `(a,b)`,
  reorder as `[0..a) + L + [a, b] + R + (b..n)` and put the moved pair at positions `p = a + |L|`, `p + 1`;
  `σ`: `γ_b ← ±(γ_b − αγ_a)` placed before `γ_a`; `σ⁻¹`: `γ_a ← ±(γ_a − αγ_b)` placed after `γ_b`;
* a move is **admissible** iff `|ψ(γ_moved − αγ_pivot)| < ψ(γ_moved)`; the sign makes the new height positive;
* the start is `γ_i = ±e_i` with positive heights; the program halts when no admissible move exists and answers YES
  iff the final χ-Gram matrix is obtuse (off-diagonal entries `≤ 0`).

`AStep U ψ` is one admissible move (any pair, any of `σ`, `σ⁻¹`: **any move rule**).

For `U_k = [[1, −(k+2), k], [0, 1, −2], [0, 0, 1]]` (`k` even) and any functional with `ψ(e₀) > 0`, `ψ(δ) > 0`,
`(k + 2)ψ(δ) < 2ψ(e₁)` (`δ = e₁ + e₂`):
* `uk_lower_bound`: every run that reaches an obtuse state has made at least `k/2 + 1` moves;
* `uk_run_exact`: if moreover `(k + 4)ψ(δ) > 2ψ(e₁)`, every run is forced and halts after exactly `k/2 + 1` moves
  in an obtuse state (answer YES);
* `uk_beacon_exact`: the program's beacon `ψ = sλ₊ + s⁻¹λ₋` (normalized eigencovectors of the Coxeter matrix for
  `ρ^{±1}`, `ρ = 3 + 2√2`, sign rule) satisfies both conditions for `1 < s < √ρ`, in particular for the program's
  `s = 2^{1/8}` (`s² = 2^{1/(n+1)}`, `n = 3`): **`U_k` needs exactly `k/2 + 1` moves under any move rule**.
The DStep model of `LowerBound.lean` (unordered, any pair) is different (`QuiverMutation.lowerbound`).
-/

namespace QuiverMutation.LowB

open Matrix QuiverMutation

variable {n : ℕ}

/-! ### The move model -/

/-- `χ(x, y) = xᵀ U y`. -/
def chiZ (U : Mat n) (x y : Vec n) : ℤ := x ⬝ᵥ (U *ᵥ y)

/-- The χ-Gram matrix of an ordered family. -/
def gram (U : Mat n) (Γ : Fin n → Vec n) : Mat n := fun a b => chiZ U (Γ a) (Γ b)

/-- Precedence: the transitive closure of "`a < b` and `G_ab ≠ 0`". -/
def Prec (G : Mat n) : Fin n → Fin n → Prop := Relation.TransGen fun a b => a < b ∧ G a b ≠ 0

/-- `a < b` is wiggle-adjacent: no `r` with `a ≺ r ≺ b`. -/
def WAdj (G : Mat n) (a b : Fin n) : Prop := a < b ∧ ¬ ∃ r, Prec G a r ∧ Prec G r b

/-- The indices strictly between `a` and `b`, in increasing order. -/
def midList (a b : Fin n) : List (Fin n) := (List.finRange n).filter fun r => decide (a < r ∧ r < b)

open Classical in
/-- `L = {r ∈ (a, b) : r ≺ b}`. -/
noncomputable def Lpart (G : Mat n) (a b : Fin n) : List (Fin n) := (midList a b).filter fun r => decide (Prec G r b)

open Classical in
/-- `R = (a, b) \ L`. -/
noncomputable def Rpart (G : Mat n) (a b : Fin n) : List (Fin n) :=
  (midList a b).filter fun r => decide (¬ Prec G r b)

/-- The new order `[0..a) + L + [a, b] + R + (b..n)`. -/
noncomputable def reorder (G : Mat n) (a b : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun r => decide (r < a)) ++ Lpart G a b ++ [a, b] ++ Rpart G a b ++
    (List.finRange n).filter (fun r => decide (b < r))

/-- The program's sign normalization: `r` if `ψ(r) > 0`, else `−r`. -/
noncomputable def sgnPos (ψ : Fin n → ℝ) (r : Vec n) : Vec n := if 0 < ev ψ r then r else -r

/-- The reordered family with `x, y` at positions `p, p + 1`. -/
def place (Γ : Fin n → Vec n) (o : List (Fin n)) (p : ℕ) (x y : Vec n) : Fin n → Vec n := fun i =>
  if i.val = p then x else if i.val = p + 1 then y else Γ (o.getD i.val i)

/-- One admissible move of the adjacent-descent program (any wiggle-adjacent pair, `σ` or `σ⁻¹`). -/
inductive AStep (U : Mat n) (ψ : Fin n → ℝ) : (Fin n → Vec n) → (Fin n → Vec n) → Prop
  | sigma (Γ : Fin n → Vec n) (a b : Fin n) (hadj : WAdj (gram U Γ) a b) (hα : 0 < gram U Γ a b)
      (hadm : |ev ψ (Γ b - gram U Γ a b • Γ a)| < ev ψ (Γ b)) :
      AStep U ψ Γ (place Γ (reorder (gram U Γ) a b) (a.val + (Lpart (gram U Γ) a b).length)
        (sgnPos ψ (Γ b - gram U Γ a b • Γ a)) (Γ a))
  | sigmaInv (Γ : Fin n → Vec n) (a b : Fin n) (hadj : WAdj (gram U Γ) a b) (hα : 0 < gram U Γ a b)
      (hadm : |ev ψ (Γ a - gram U Γ a b • Γ b)| < ev ψ (Γ a)) :
      AStep U ψ Γ (place Γ (reorder (gram U Γ) a b) (a.val + (Lpart (gram U Γ) a b).length)
        (Γ b) (sgnPos ψ (Γ a - gram U Γ a b • Γ b)))

/-- The start state `γ_i = ±e_i` with positive heights. -/
noncomputable def startState (ψ : Fin n → ℝ) : Fin n → Vec n := fun i => sgnPos ψ (simple i)

/-- The final test of the program: the χ-Gram matrix is obtuse. -/
def IsObtuse (G : Mat n) : Prop := ∀ a b, a ≠ b → G a b ≤ 0

lemma not_aStep_of_obtuse {U : Mat n} {ψ : Fin n → ℝ} {Γ Γ' : Fin n → Vec n} (h : IsObtuse (gram U Γ)) :
    ¬ AStep U ψ Γ Γ' := by
  rintro (⟨a, b, hadj, hα, -⟩ | ⟨a, b, hadj, hα, -⟩) <;>
    exact absurd (h a b (ne_of_lt hadj.1)) (not_le.2 hα)

/-! ### The family `U_k` -/

/-- `U_k = [[1, −(k+2), k], [0, 1, −2], [0, 0, 1]]`. -/
def Uk (k : ℕ) : Mat 3 := !![1, -((k : ℤ) + 2), k; 0, 1, -2; 0, 0, 1]

lemma Uk_eq_companion (k : ℕ) : Uk k = companion (triK k) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Uk, companion, triK]

/-- The forced states `(e₀, x_t, x_{t+1})`. -/
def St (t : ℕ) : Fin 3 → Vec 3 := ![e0v, xv t, xv (t + 1)]

/-- The final state `(e₀, x_{t}, −x_{t+1})`. -/
def Fs (t : ℕ) : Fin 3 → Vec 3 := ![e0v, xv t, -xv (t + 1)]

lemma chiZ_e0_xv (k j : ℕ) : chiZ (Uk k) e0v (xv j) = 2 * j - k - 2 := by
  simp [chiZ, Uk, e0v, xv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

lemma chiZ_xv_xv (k t : ℕ) : chiZ (Uk k) (xv t) (xv (t + 1)) = 2 := by
  simp [chiZ, Uk, xv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

lemma chiZ_xv_e0 (k j : ℕ) : chiZ (Uk k) (xv j) e0v = 0 := by
  simp [chiZ, Uk, e0v, xv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma chiZ_xv_xv' (k t : ℕ) : chiZ (Uk k) (xv (t + 1)) (xv t) = 0 := by
  simp [chiZ, Uk, xv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

lemma chiZ_neg_right (U : Mat n) (x y : Vec n) : chiZ U x (-y) = -chiZ U x y := by
  simp [chiZ, Matrix.mulVec_neg]

lemma chiZ_neg_left (U : Mat n) (x y : Vec n) : chiZ U (-x) y = -chiZ U x y := by
  simp [chiZ]

lemma midList_one_two : midList (1 : Fin 3) 2 = [] := by decide

lemma reorder_one_two (G : Mat 3) : reorder G 1 2 = [0, 1, 2] := by
  simp only [reorder, Lpart, Rpart, midList_one_two, List.filter_nil, List.append_nil]
  decide

lemma Lpart_one_two (G : Mat 3) : Lpart G 1 2 = [] := by
  simp [Lpart, midList_one_two]

lemma place_012 (Γ : Fin 3 → Vec 3) (x y : Vec 3) : place Γ [0, 1, 2] 1 x y = ![Γ 0, x, y] := by
  funext i; fin_cases i <;> rfl

/-- The conditions on the functional (`δ = e₁ + e₂`). -/
structure PsiOKp (k : ℕ) (ψ : Fin 3 → ℝ) : Prop where
  e0 : 0 < ψ 0
  delta : 0 < ψ 1 + ψ 2
  ratio : ((k : ℝ) + 2) * (ψ 1 + ψ 2) < 2 * ψ 1

lemma PsiOKp.ev_xv_pos {k : ℕ} {ψ : Fin 3 → ℝ} (h : PsiOKp k ψ) {j : ℕ} (hj : 2 * j ≤ k + 2) :
    0 < ev ψ (xv j) := by
  rw [ev_xv]
  have : (2 * (j : ℝ)) * (ψ 1 + ψ 2) ≤ ((k : ℝ) + 2) * (ψ 1 + ψ 2) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h.delta.le
  nlinarith [h.ratio]

lemma xv_sub_two' (t : ℕ) : xv t - (2 : ℤ) • xv (t + 1) = -xv (t + 2) := xv_sub_two t

/-- **The forced move.** From `(e₀, x_t, x_{t+1})` with `2t ≤ k` the only admissible move is `σ⁻¹` at `(1, 2)`,
giving `(e₀, x_{t+1}, ±x_{t+2})`. -/
theorem aStep_St {k : ℕ} {ψ : Fin 3 → ℝ} (h : PsiOKp k ψ) {t : ℕ} (ht : 2 * t ≤ k) {Γ' : Fin 3 → Vec 3}
    (hs : AStep (Uk k) ψ (St t) Γ') : Γ' = ![e0v, xv (t + 1), sgnPos ψ (-xv (t + 2))] := by
  have g01 : gram (Uk k) (St t) 0 1 = 2 * t - k - 2 := chiZ_e0_xv k t
  have g02 : gram (Uk k) (St t) 0 2 = 2 * t - k := by
    show chiZ (Uk k) e0v (xv (t + 1)) = _; rw [chiZ_e0_xv]; push_cast; ring
  have g12 : gram (Uk k) (St t) 1 2 = 2 := chiZ_xv_xv k t
  have hkt : (2 * t : ℤ) ≤ k := by exact_mod_cast ht
  have hpos : ∀ j, 2 * j ≤ k + 2 → 0 < ev ψ (xv j) := fun j hj => h.ev_xv_pos hj
  rcases hs with ⟨a, b, hadj, hα, hadm⟩ | ⟨a, b, hadj, hα, hadm⟩
  · -- `σ`
    have hab := hadj.1
    fin_cases a <;> fin_cases b <;> simp at hab
    · simp only [Fin.zero_eta, Fin.mk_one] at hα; rw [g01] at hα; omega
    · simp only [Fin.zero_eta, Fin.reduceFinMk] at hα; rw [g02] at hα; omega
    · exfalso
      simp only [Fin.mk_one, Fin.reduceFinMk] at hadm
      rw [g12] at hadm
      have e : St t 2 - (2 : ℤ) • St t 1 = xv (t + 1) - (2 : ℤ) • xv t := rfl
      rw [e] at hadm
      have e2 : ev ψ (xv (t + 1) - (2 : ℤ) • xv t) = -(ψ 1 - ((t : ℝ) - 1) * (ψ 1 + ψ 2)) := by
        simp only [ev, xv, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        simp; ring
      have e3 : ev ψ (St t 2) = ψ 1 - ((t : ℝ) + 1) * (ψ 1 + ψ 2) := by
        show ev ψ (xv (t + 1)) = _; rw [ev_xv]; push_cast; ring
      rw [e2, e3, abs_neg] at hadm
      have := h.delta
      have h1 := hpos (t + 1) (by omega)
      rw [ev_xv] at h1
      rw [abs_of_nonneg (by push_cast at h1; nlinarith)] at hadm
      nlinarith
  · -- `σ⁻¹`
    have hab := hadj.1
    fin_cases a <;> fin_cases b <;> simp at hab
    · simp only [Fin.zero_eta, Fin.mk_one] at hα; rw [g01] at hα; omega
    · simp only [Fin.zero_eta, Fin.reduceFinMk] at hα; rw [g02] at hα; omega
    · simp only [Fin.mk_one, Fin.reduceFinMk]
      rw [reorder_one_two, Lpart_one_two, List.length_nil, g12]
      show place (St t) [0, 1, 2] 1 (xv (t + 1)) (sgnPos ψ (xv t - (2 : ℤ) • xv (t + 1))) = _
      rw [place_012, xv_sub_two']
      rfl

/-- The start state is `(e₀, x₀, x₁) = (e₀, e₁, −e₂)`. -/
lemma startState_eq {k : ℕ} {ψ : Fin 3 → ℝ} (h : PsiOKp k ψ) : startState ψ = St 0 := by
  have h1 : 0 < ψ 1 := by
    have := h.ev_xv_pos (j := 0) (by omega); rw [ev_xv] at this; simpa using this
  have h2 : ψ 2 < 0 := by
    have := h.ev_xv_pos (j := 1) (by omega); rw [ev_xv] at this; push_cast at this; linarith
  funext i
  fin_cases i
  · show sgnPos ψ (simple 0) = e0v
    rw [sgnPos, if_pos (by rw [ev_simple]; exact h.e0)]; decide
  · show sgnPos ψ (simple 1) = xv 0
    rw [sgnPos, if_pos (by rw [ev_simple]; exact h1)]; decide
  · show sgnPos ψ (simple 2) = xv 1
    rw [sgnPos, if_neg (by rw [ev_simple]; linarith)]; decide

lemma St_not_obtuse (k t : ℕ) : ¬ IsObtuse (gram (Uk k) (St t)) := by
  intro h
  have := h 1 2 (by decide)
  have e : gram (Uk k) (St t) 1 2 = 2 := chiZ_xv_xv k t
  omega

lemma Prec.lt {G : Mat n} {a b : Fin n} (h : Prec G a b) : a < b := by
  induction h with
  | single h => exact h.1
  | tail _ h ih => exact lt_trans ih h.1

lemma wAdj_one_two (G : Mat 3) : WAdj G 1 2 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨r, h1, h2⟩
  have := h1.lt
  have := h2.lt
  fin_cases r <;> simp_all

/-- The forced move exists: from `(e₀, x_t, x_{t+1})` with `2t ≤ k`, `σ⁻¹` at `(1, 2)` is admissible. -/
theorem aStep_St_exists {k : ℕ} {ψ : Fin 3 → ℝ} (h : PsiOKp k ψ) {t : ℕ} (ht : 2 * t ≤ k) :
    AStep (Uk k) ψ (St t) ![e0v, xv (t + 1), sgnPos ψ (-xv (t + 2))] := by
  have g12 : gram (Uk k) (St t) 1 2 = 2 := chiZ_xv_xv k t
  have hadm : |ev ψ (St t 1 - gram (Uk k) (St t) 1 2 • St t 2)| < ev ψ (St t 1) := by
    rw [g12]
    show |ev ψ (xv t - (2 : ℤ) • xv (t + 1))| < ev ψ (xv t)
    rw [xv_sub_two', ev_neg, abs_neg, ev_xv, ev_xv]
    have hd := h.delta
    have hr := h.ratio
    have hkt : (2 * (t : ℝ)) ≤ k := by exact_mod_cast ht
    rw [abs_lt]; push_cast
    constructor <;> nlinarith
  have := AStep.sigmaInv (St t) 1 2 (wAdj_one_two _) (by rw [g12]; norm_num) hadm
  rw [reorder_one_two, Lpart_one_two, List.length_nil, g12] at this
  have e : place (St t) [0, 1, 2] ((1 : Fin 3).val + 0) (St t 2) (sgnPos ψ (St t 1 - (2 : ℤ) • St t 2)) =
      ![e0v, xv (t + 1), sgnPos ψ (-xv (t + 2))] := by
    rw [show (1 : Fin 3).val + 0 = 1 from rfl, place_012]
    show ![e0v, xv (t + 1), sgnPos ψ (xv t - (2 : ℤ) • xv (t + 1))] = _
    rw [xv_sub_two']
  rw [e] at this
  exact this

/-- **Lower bound, any move rule.** Every run of the adjacent-descent program on `U_k` (`k` even) from the start
state that reaches an obtuse state has made at least `k/2 + 1` moves. -/
theorem uk_lower_bound {k : ℕ} (hk : Even k) {ψ : Fin 3 → ℝ} (h : PsiOKp k ψ)
    (chain : ℕ → (Fin 3 → Vec 3)) (h0 : chain 0 = startState ψ) {t : ℕ}
    (hsteps : ∀ i < t, AStep (Uk k) ψ (chain i) (chain (i + 1))) (hob : IsObtuse (gram (Uk k) (chain t))) :
    k / 2 + 1 ≤ t := by
  obtain ⟨m, rfl⟩ := hk
  by_contra hlt
  push Not at hlt
  have hS : ∀ i ≤ t, chain i = St i := by
    intro i hi
    induction i with
    | zero => rw [h0, startState_eq h]
    | succ i ih =>
      have hst := hsteps i (by omega)
      rw [ih (by omega)] at hst
      rw [aStep_St h (by omega) hst]
      have hp := h.ev_xv_pos (j := i + 2) (by omega)
      have e : sgnPos ψ (-xv (i + 2)) = xv (i + 2) := by
        rw [sgnPos, if_neg (by rw [ev_neg]; linarith), neg_neg]
      rw [e]; rfl
  exact St_not_obtuse _ t (hS t le_rfl ▸ hob)

/-- **Exact run length, any move rule.** If moreover `(k + 4)ψ(δ) > 2ψ(e₁)`, every run is forced: after `k/2`
moves it is at `(e₀, x_{k/2}, x_{k/2+1})`, after `k/2 + 1` moves at the obtuse state `(e₀, x_{k/2+1}, −x_{k/2+2})`,
where no move is admissible. So the program halts after exactly `k/2 + 1` moves and answers YES. -/
theorem uk_run_exact {k : ℕ} (hk : Even k) {ψ : Fin 3 → ℝ} (h : PsiOKp k ψ)
    (h4 : 2 * ψ 1 < ((k : ℝ) + 4) * (ψ 1 + ψ 2)) :
    (∀ (chain : ℕ → (Fin 3 → Vec 3)), chain 0 = startState ψ → ∀ t,
      (∀ i < t, AStep (Uk k) ψ (chain i) (chain (i + 1))) → t ≤ k / 2 + 1 ∧
        (t = k / 2 + 1 → chain t = Fs (k / 2 + 1))) ∧
    IsObtuse (gram (Uk k) (Fs (k / 2 + 1))) ∧ (∀ Γ', ¬ AStep (Uk k) ψ (Fs (k / 2 + 1)) Γ') ∧
    (∃ chain : ℕ → (Fin 3 → Vec 3), chain 0 = startState ψ ∧
      (∀ i < k / 2 + 1, AStep (Uk k) ψ (chain i) (chain (i + 1))) ∧ chain (k / 2 + 1) = Fs (k / 2 + 1)) := by
  obtain ⟨m, rfl⟩ := hk
  have hm : (m + m) / 2 = m := by omega
  rw [hm]
  have hneg : ev ψ (xv (m + 2)) < 0 := by
    rw [ev_xv]; push_cast at h4 ⊢; nlinarith
  have hFs : sgnPos ψ (-xv (m + 2)) = -xv (m + 2) := by
    rw [sgnPos, if_pos (by rw [ev_neg]; linarith)]
  have hSt : ∀ i, i + 1 ≤ m → sgnPos ψ (-xv (i + 1 + 1)) = xv (i + 1 + 1) := by
    intro i hi
    have hp := h.ev_xv_pos (j := i + 2) (by omega)
    rw [sgnPos, if_neg (by rw [ev_neg]; linarith), neg_neg]
  have hob : IsObtuse (gram (Uk (m + m)) (Fs (m + 1))) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab <;>
      simp only [gram, Fs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, chiZ_neg_left,
        chiZ_neg_right, chiZ_e0_xv, chiZ_xv_e0, chiZ_xv_xv, chiZ_xv_xv'] <;> push_cast <;> try omega
  -- the forced chain
  have hforced : ∀ (chain : ℕ → (Fin 3 → Vec 3)), chain 0 = startState ψ → ∀ t,
      (∀ i < t, AStep (Uk (m + m)) ψ (chain i) (chain (i + 1))) →
        ∀ i ≤ t, i ≤ m + 1 → chain i = if i ≤ m then St i else Fs (m + 1) := by
    intro chain h0 t hsteps i hit him
    induction i with
    | zero => rw [h0, startState_eq h]; rfl
    | succ i ih =>
      have hst := hsteps i (by omega)
      rw [ih (by omega) (by omega), if_pos (by omega)] at hst
      rw [aStep_St h (by omega) hst]
      by_cases hi : i + 1 ≤ m
      · rw [if_pos hi, hSt i (by omega)]; rfl
      · rw [if_neg hi, show i = m by omega, hFs]; rfl
  refine ⟨fun chain h0 t hsteps => ⟨?_, fun ht => ?_⟩, hob, fun Γ' => not_aStep_of_obtuse hob, ?_⟩
  · by_contra hlt
    push Not at hlt
    have := hforced chain h0 t hsteps (m + 1) (by omega) le_rfl
    rw [if_neg (by omega)] at this
    have hs := hsteps (m + 1) (by omega)
    rw [this] at hs
    exact not_aStep_of_obtuse hob hs
  · have := hforced chain h0 t hsteps (m + 1) (by omega) le_rfl
    rw [if_neg (by omega)] at this
    rw [ht]; exact this
  · refine ⟨fun i => if i ≤ m then St i else Fs (m + 1), by rw [startState_eq h]; simp, ?_, by simp⟩
    intro i hi
    simp only
    rw [if_pos (by omega)]
    have hst := aStep_St_exists h (t := i) (by omega)
    by_cases hi' : i + 1 ≤ m
    · rw [if_pos hi']
      rw [hSt i (by omega)] at hst
      exact hst
    · rw [if_neg hi']
      rw [show i = m by omega] at hst ⊢
      rw [hFs] at hst
      exact hst

end QuiverMutation.LowB
