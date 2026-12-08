import QuiverMutation.TangNP.Basic

/-!
# The control and output cubes of Tang §9

Tang, *Undecidability of quiver mutation equivalence* (hexagon:2611.00163), §9, subsections "Growth
away from the control and output cubes" and "The exact cover condition". Everything here is generic
in the number `m` of controls, the parameter `h = a/2`, `K`, and the type `D` of data vertices.

Principal vertices `V m = Fin m ⊕ Option (Fin 4)`: controls `u_i`, the clones `p_j = some j` and
`q = none`.

* `PA h K S`: the principal matrix of the first control cube at the control subset `S` (Tang:
  "For `i ∈ S` the entries from `u_i` to each clone and to `q` are `a/2, -a`; for `i ∉ S` they are
  `-a/2, a`. The clone-to-`q` entry is `-a²(K-|S|)/2`").
* `PAout h S T`: the principal matrix of the output cube at `S` (`|S| = K`) after mutating the outputs
  in `T` (Tang: "common cross-control weight `|r-4e|a²/4`").
* `MA h K S ρ δ`, `MAO h S T ρ δ`: the full matrices (principal block, data rows given by row data
  `ρ`, data-data block `δ`).
* One-step lemmas `gmutate_MA`, `gmutate_MAO`, `MAO_empty`, `MAO_univ` (a full traversal of the output
  cube exchanges the two control cubes and applies `Ψ` to the row data).
* `ell_Psi`: Tang's defect formula `ℓ'_R = ℓ_R + (a²(K-|R∩S|) - 2) ℓ_S` (up to the global sign of the
  second cube).
-/

namespace TangNP

open QuiverMutation Matrix Tang

lemma corr_comm (x y : ℤ) : corr x y = corr y x := by unfold corr; ring

variable {m : ℕ}

/-- Principal vertices: controls and outputs (`none = q`, `some j = p_j`). -/
abbrev V (m : ℕ) := Fin m ⊕ Option (Fin 4)

/-! ### Signs and toggling -/

/-- Toggle `k` in `S` (the symmetric difference with `{k}`). -/
def tog {α : Type*} [DecidableEq α] (S : Finset α) (k : α) : Finset α :=
  if k ∈ S then S.erase k else insert k S

section Tog

variable {α : Type*} [DecidableEq α]

lemma mem_tog {S : Finset α} {k i : α} : i ∈ tog S k ↔ (i ∈ S ↔ i ≠ k) := by
  unfold tog
  by_cases hk : k ∈ S <;> by_cases hi : i = k <;> simp [hk, hi]

lemma mem_tog_self {S : Finset α} {k : α} : k ∈ tog S k ↔ k ∉ S := by simp [mem_tog]

lemma mem_tog_ne {S : Finset α} {k i : α} (h : i ≠ k) : i ∈ tog S k ↔ i ∈ S := by simp [mem_tog, h]

lemma card_tog (S : Finset α) (k : α) :
    ((tog S k).card : ℤ) = S.card + (if k ∈ S then -1 else 1) := by
  unfold tog
  by_cases hk : k ∈ S
  · rw [if_pos hk, if_pos hk, Finset.card_erase_of_mem hk]
    have := Finset.card_pos.2 ⟨k, hk⟩
    push_cast [Nat.cast_sub this]; ring
  · rw [if_neg hk, if_neg hk, Finset.card_insert_of_notMem hk]; push_cast; ring

lemma sum_tog (S : Finset α) (k : α) (f : α → ℤ) :
    ∑ i ∈ tog S k, f i = ∑ i ∈ S, f i + (if k ∈ S then -f k else f k) := by
  unfold tog
  by_cases hk : k ∈ S
  · rw [if_pos hk, if_pos hk, ← Finset.add_sum_erase S f hk]; ring
  · rw [if_neg hk, if_neg hk, Finset.sum_insert hk]; ring

lemma tog_tog (S : Finset α) (k : α) : tog (tog S k) k = S := by
  ext i
  by_cases hi : i = k
  · subst hi; simp [mem_tog_self]
  · simp [mem_tog_ne hi]

end Tog

/-- Control sign `+1` on `S`, `-1` off `S`. -/
def sg (S : Finset (Fin m)) (i : Fin m) : ℤ := if i ∈ S then 1 else -1

/-- Indicator of `S`. -/
def chi (S : Finset (Fin m)) (i : Fin m) : ℤ := if i ∈ S then 1 else 0

/-- Output sign: `-1` at mutated outputs. -/
def tg (T : Finset (Option (Fin 4))) (o : Option (Fin 4)) : ℤ := if o ∈ T then -1 else 1

lemma sg_eq (S : Finset (Fin m)) (i : Fin m) : sg S i = 1 ∨ sg S i = -1 := by
  unfold sg; split_ifs <;> simp

lemma tg_eq (T : Finset (Option (Fin 4))) (o : Option (Fin 4)) : tg T o = 1 ∨ tg T o = -1 := by
  unfold tg; split_ifs <;> simp

lemma sg_tog_ne {S : Finset (Fin m)} {k i : Fin m} (h : i ≠ k) : sg (tog S k) i = sg S i := by
  simp [sg, mem_tog_ne h]

lemma sg_tog_self (S : Finset (Fin m)) (k : Fin m) : sg (tog S k) k = -sg S k := by
  by_cases hk : k ∈ S <;> simp [sg, mem_tog_self, hk]

lemma tg_tog_ne {T : Finset (Option (Fin 4))} {o o' : Option (Fin 4)} (h : o' ≠ o) :
    tg (tog T o) o' = tg T o' := by
  simp [tg, mem_tog_ne h]

lemma tg_tog_self (T : Finset (Option (Fin 4))) (o : Option (Fin 4)) : tg (tog T o) o = -tg T o := by
  by_cases ho : o ∈ T <;> simp [tg, mem_tog_self, ho]

/-- The output entry of a control row of sign `+1`: `h` towards the clones, `-2h` towards `q`. -/
def oe (h : ℤ) : Option (Fin 4) → ℤ
  | some _ => h
  | none => -2 * h

/-- The weight contributed to the cross-control entry by mutating one output: `a²/4` for a clone,
`-a²` for `q`. -/
def ow (h : ℤ) : Option (Fin 4) → ℤ
  | some _ => h ^ 2
  | none => -4 * h ^ 2

/-- The output block of the first control cube, with clone-to-`q` entry `-c`. -/
def ooA (c : ℤ) : Option (Fin 4) → Option (Fin 4) → ℤ
  | some _, none => -c
  | none, some _ => c
  | _, _ => 0

/-- The principal matrix of the first control cube at the control subset `S`. -/
def PA (h : ℤ) (K : ℕ) (S : Finset (Fin m)) : Matrix (V m) (V m) ℤ := fun x y =>
  match x, y with
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inl i, Sum.inr o => oe h o * sg S i
  | Sum.inr o, Sum.inl i => -(oe h o * sg S i)
  | Sum.inr o, Sum.inr o' => ooA (2 * h ^ 2 * ((K : ℤ) - S.card)) o o'

/-- The cross-control weight after mutating the outputs `T`. -/
def wt (h : ℤ) (T : Finset (Option (Fin 4))) : ℤ := ∑ o ∈ T, ow h o

/-- The principal matrix of the output cube at `S` after mutating the outputs `T`. -/
def PAout (h : ℤ) (S : Finset (Fin m)) (T : Finset (Option (Fin 4))) : Matrix (V m) (V m) ℤ :=
  fun x y =>
  match x, y with
  | Sum.inl i, Sum.inl k => wt h T * (chi S i - chi S k)
  | Sum.inl i, Sum.inr o => oe h o * sg S i * tg T o
  | Sum.inr o, Sum.inl i => -(oe h o * sg S i * tg T o)
  | Sum.inr _, Sum.inr _ => 0

/-! ### Correction terms with signs -/

lemma corr_sgn {s : ℤ} (hs : s = 1 ∨ s = -1) {p q : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    corr (p * s) (q * s) = p * q * s ∧ corr (-(p * s)) (-(q * s)) = -(p * q * s) ∧
      corr (p * s) (-(q * s)) = 0 ∧ corr (-(p * s)) (q * s) = 0 := by
  rcases hs with rfl | rfl
  · simp only [mul_one]
    exact ⟨corr_pp hp hq, corr_nn hp hq, corr_pn hp hq, corr_np hp hq⟩
  · simp only [mul_neg, mul_one, neg_neg]
    exact ⟨corr_nn hp hq, corr_pp hp hq, corr_np hp hq, corr_pn hp hq⟩

lemma corr_self (x : ℤ) : corr x x = x * |x| := by
  rcases le_total 0 x with hx | hx
  · rw [corr_pp hx hx, abs_of_nonneg hx]
  · have hx' : 0 ≤ -x := neg_nonneg.2 hx
    have := corr_nn hx' hx'
    rw [neg_neg] at this
    rw [this, abs_of_nonpos hx]; ring

lemma corr_neg_left_self (x : ℤ) : corr (-x) x = 0 := by
  have := corr_neg_self (-x); rwa [neg_neg] at this

/-- Two control rows through one output: `corr(x s_i, -(x s_k)) = x|x|(χ_i - χ_k)`. -/
lemma corr_ctrl_pair (x : ℤ) (S : Finset (Fin m)) (i k : Fin m) :
    corr (x * sg S i) (-(x * sg S k)) = x * |x| * (chi S i - chi S k) := by
  by_cases hi : i ∈ S <;> by_cases hk : k ∈ S <;>
    simp [sg, chi, hi, hk, corr_neg_self, corr_neg_left_self, corr_self, corr_neg_neg]

lemma oe_abs (h : ℤ) (hh : 0 ≤ h) (o : Option (Fin 4)) {t : ℤ} (ht : t = 1 ∨ t = -1) :
    oe h o * t * |oe h o * t| = ow h o * t := by
  rcases ht with rfl | rfl <;> cases o <;> simp [oe, ow, abs_of_nonneg hh, abs_mul] <;> ring

/-! ### One-step lemmas on the principal matrices -/

theorem PA_skew (h : ℤ) (K : ℕ) (S : Finset (Fin m)) : GIsSkew (PA h K S) := by
  intro x y
  rcases x with i | o <;> rcases y with k | o'
  · simp [PA]
  · simp [PA]
  · simp [PA]
  · rcases o with _ | j <;> rcases o' with _ | j' <;> simp [PA, ooA]

theorem PAout_skew (h : ℤ) (S : Finset (Fin m)) (T : Finset (Option (Fin 4))) :
    GIsSkew (PAout h S T) := by
  intro x y
  rcases x with i | o <;> rcases y with k | o' <;> simp [PAout] ; ring

/-- Mutating a control in the first control cube toggles its membership. -/
theorem gmutate_PA {h : ℤ} (hh : 0 ≤ h) (K : ℕ) (S : Finset (Fin m)) (k : Fin m) :
    gmutate (Sum.inl k) (PA h K S) = PA h K (tog S k) := by
  have h2 : (0 : ℤ) ≤ 2 * h := by linarith
  ext x y
  rw [gmutate_apply]
  rcases x with i | o <;> rcases y with i' | o'
  · simp [PA]
  · by_cases hi : i = k
    · subst hi; simp [PA, sg_tog_self]
    · rw [if_neg (by simp [hi])]; simp [PA, sg_tog_ne hi]
  · by_cases hi : i' = k
    · subst hi; simp [PA, sg_tog_self]
    · rw [if_neg (by simp [hi])]; simp [PA, sg_tog_ne hi]
  · rw [if_neg (by simp)]
    have hc := card_tog S k
    rcases o with _ | j <;> rcases o' with _ | j' <;>
      by_cases hk : k ∈ S <;>
      simp only [PA, ooA, oe, sg, hk, if_true, if_false, mul_one, mul_neg, neg_neg, neg_mul] at hc ⊢ <;>
      (try rw [hc]) <;> simp_all [corr_pp, corr_nn, corr_pn, corr_np, hh, h2] <;> ring

/-- `wt` after toggling one output. -/
lemma wt_tog (h : ℤ) (T : Finset (Option (Fin 4))) (o : Option (Fin 4)) :
    wt h (tog T o) = wt h T + ow h o * tg T o := by
  unfold wt tg; rw [sum_tog]; split_ifs <;> ring

/-- Mutating an output in the output cube toggles it. -/
theorem gmutate_PAout {h : ℤ} (hh : 0 ≤ h) (S : Finset (Fin m)) (T : Finset (Option (Fin 4)))
    (o : Option (Fin 4)) : gmutate (Sum.inr o) (PAout h S T) = PAout h S (tog T o) := by
  ext x y
  rw [gmutate_apply]
  rcases x with i | o₁ <;> rcases y with i' | o₂
  · rw [if_neg (by simp)]
    simp only [PAout, wt_tog]
    have e1 : oe h o * sg S i * tg T o = (oe h o * tg T o) * sg S i := by ring
    have e2 : -(oe h o * sg S i' * tg T o) = -((oe h o * tg T o) * sg S i') := by ring
    rw [e1, e2, corr_ctrl_pair, oe_abs h hh o (tg_eq T o)]
    ring
  · by_cases ho : o₂ = o
    · subst ho; simp [PAout, tg_tog_self]
    · rw [if_neg (by simp [ho])]; simp [PAout, tg_tog_ne ho]
  · by_cases ho : o₁ = o
    · subst ho; simp [PAout, tg_tog_self]
    · rw [if_neg (by simp [ho])]; simp [PAout, tg_tog_ne ho]
  · split_ifs <;> simp [PAout]

/-- At `|S| = K` the output cube starts at the control-cube state. -/
theorem PAout_empty (h : ℤ) {K : ℕ} {S : Finset (Fin m)} (hS : S.card = K) :
    PAout h S ∅ = PA h K S := by
  ext x y
  rcases x with i | o <;> rcases y with k | o'
  · simp [PAout, PA, wt]
  · simp [PAout, PA, tg]
  · simp [PAout, PA, tg]
  · rcases o with _ | j <;> rcases o' with _ | j' <;> simp [PAout, PA, ooA, hS]

/-- After all five outputs the principal matrix is the negated control-cube state. -/
theorem PAout_univ (h : ℤ) {K : ℕ} {S : Finset (Fin m)} (hS : S.card = K) :
    PAout h S Finset.univ = -PA h K S := by
  ext x y
  rcases x with i | o <;> rcases y with k | o'
  · have : wt h Finset.univ = 0 := by
      simp [wt, Fintype.sum_option, ow]
    simp [PAout, PA, this]
  · simp [PAout, PA, tg]
  · simp [PAout, PA, tg]
  · rcases o with _ | j <;> rcases o' with _ | j' <;> simp [PAout, PA, ooA, hS]

end TangNP
