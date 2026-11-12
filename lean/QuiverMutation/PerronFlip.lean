import QuiverMutation.Wiggle

/-!
# Perron vectors under flips (writeup `sec:select`: Lemmas `zflip` and `perronrule`)

For a linear order `o` let `X_O` (`compV`) be the companion indexed by vertices: `1` on the
diagonal, `-b_xy` if `x` comes before `y`, `0` otherwise. A *Perron vector* for `μ` is a vector in
the kernel of `X_O + μ X_Oᵀ` (`IsPerronVec`); for `μ = ρ^{±1}` these are the vectors `z^{O,±}` of
the writeup.

* **Lemma `zflip`** (`IsPerronVec.rotO`): moving the first vertex `x` (a source of `O`) to the end
  maps a Perron vector `z` to `z` with `z_x` replaced by `-μ z_x`. Exchanges of adjacent unjoined
  vertices do not change `X_O` (`compV_congr`).
* Along the moves of `Wiggle.lean`, `z ↦ ((-μ)^{g(x)} z_x)_x` for the potential `g`
  (`perronVec_of_pot`).
* **Lemma `perronrule`** (`perron_rule`, `perron_unique`): if `o, o'` have the same winding numbers,
  the kernel for `o'` is a line spanned by a positive vector, and `z` is a Perron vector of `o` with
  no zero entry, then `o'` is `o` with exactly the arrows between vertices of opposite signs of `z`
  reversed. In particular at most one class has a one-signed Perron vector.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- The companion indexed by vertices, `X_O`. -/
def compV (B : Mat n) (o : Equiv.Perm (Fin n)) (x y : Fin n) : ℤ :=
  if x = y then 1 else if opos o x < opos o y then -B x y else 0

/-- `z` lies in the kernel of `X_O + μ X_Oᵀ`. -/
def IsPerronVec (B : Mat n) (o : Equiv.Perm (Fin n)) (μ : ℝ) (z : Fin n → ℝ) : Prop :=
  ∀ x, ∑ y, ((compV B o x y : ℝ) + μ * compV B o y x) * z y = 0

lemma IsPerronVec.smul {B : Mat n} {o : Equiv.Perm (Fin n)} {μ : ℝ} {z : Fin n → ℝ}
    (h : IsPerronVec B o μ z) (c : ℝ) : IsPerronVec B o μ (c • z) := by
  intro x
  have := h x
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show (∑ y, ((compV B o x y : ℝ) + μ * compV B o y x) * (c * z y)) =
      c * ∑ y, ((compV B o x y : ℝ) + μ * compV B o y x) * z y by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring, this, mul_zero]

/-- Orders with the same orientation have the same `X_O`. -/
lemma compV_congr {B : Mat n} {o o' : Equiv.Perm (Fin n)} (h : SameOr B o o') :
    compV B o = compV B o' := by
  funext x y
  unfold compV
  by_cases hxy : x = y
  · simp [hxy]
  by_cases hb : B x y = 0
  · simp [hb]
  simp only [if_neg hxy, h x y hb]

/-- **Lemma `zflip`.** -/
theorem IsPerronVec.rotO {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B)
    {o : Equiv.Perm (Fin (m + 1))} {μ : ℝ} {z : Fin (m + 1) → ℝ} (hz : IsPerronVec B o μ z) :
    IsPerronVec B (QuiverMutation.rotO o) μ (Function.update z (o 0) (-μ * z (o 0))) := by
  set x := o 0 with hxdef
  have hx0 : opos o x = 0 := by simp [opos, x]
  have hpos : ∀ u, u ≠ x → 1 ≤ opos o u := fun u hu => by
    by_contra h; push Not at h; apply hu; apply opos_injective o; omega
  have hlt : ∀ u, opos o u ≤ m := fun u => by have := opos_lt o u; omega
  have hr : ∀ u, opos (QuiverMutation.rotO o) u = if u = x then m else opos o u - 1 := by
    intro u
    have e : (o.symm u = 0) ↔ u = x := by rw [Equiv.symm_apply_eq]
    rw [opos_rotO]; exact if_congr e rfl rfl
  have hrx : opos (QuiverMutation.rotO o) x = m := by rw [hr, if_pos rfl]
  have hru : ∀ u, u ≠ x → opos (QuiverMutation.rotO o) u = opos o u - 1 := fun u hu => by
    rw [hr, if_neg hu]
  have hXx : ∀ w, w ≠ x → compV B o x w = -B x w := fun w hw => by
    have := hpos w hw
    unfold compV; rw [if_neg (Ne.symm hw), if_pos (by omega)]
  have hXr : ∀ r, r ≠ x → compV B o r x = 0 := fun r hr' => by
    unfold compV; rw [if_neg hr', if_neg (by omega)]
  have hYx : ∀ w, w ≠ x → compV B (QuiverMutation.rotO o) x w = 0 := fun w hw => by
    have h1 := hru w hw; have h2 := hlt w
    unfold compV; rw [if_neg (Ne.symm hw), if_neg (by omega)]
  have hYr : ∀ r, r ≠ x → compV B (QuiverMutation.rotO o) r x = -B r x := fun r hr' => by
    have h1 := hru r hr'; have h2 := hlt r; have h3 := hpos r hr'
    unfold compV; rw [if_neg hr', if_pos (by omega)]
  have hYY : ∀ r w, r ≠ x → w ≠ x →
      compV B (QuiverMutation.rotO o) r w = compV B o r w := fun r w hr' hw => by
    unfold compV
    rw [hru r hr', hru w hw]
    have := hpos r hr'; have := hpos w hw
    by_cases hrw : r = w
    · simp [hrw]
    · rw [if_neg hrw, if_neg hrw]
      congr 1
      exact propext ⟨fun h => by omega, fun h => by omega⟩
  have hskew : ∀ a b, (B b a : ℝ) = -B a b := fun a b => by rw [hB a b]; push_cast; ring
  -- row `x` of the equation for `o`
  have hrowx : ∑ y ∈ Finset.univ \ {x}, (B x y : ℝ) * z y = (1 + μ) * z x := by
    have h := hz x
    rw [Finset.sum_eq_add_sum_diff_singleton_of_mem (Finset.mem_univ x)] at h
    rw [Finset.sum_congr rfl fun y hy => by
      have hyx : y ≠ x := by simpa using hy
      rw [hXx y hyx, hXr y hyx]] at h
    simp only [compV] at h
    have e : ∑ y ∈ Finset.univ \ {x}, ((-B x y : ℤ) + μ * ((0 : ℤ) : ℝ)) * z y =
        -∑ y ∈ Finset.univ \ {x}, (B x y : ℝ) * z y := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun y _ => ?_; push_cast; ring
    push_cast at h e ⊢
    linarith
  intro r
  rw [Finset.sum_eq_add_sum_diff_singleton_of_mem (Finset.mem_univ x)]
  have hupd : ∀ y ∈ Finset.univ \ {x}, Function.update z x (-μ * z x) y = z y := fun y hy =>
    Function.update_of_ne (by simpa using hy) _ _
  by_cases hrX : r = x
  · rw [hrX]
    rw [Finset.sum_congr rfl fun y hy => by
      have hyx : y ≠ x := by simpa using hy
      rw [hYx y hyx, hYr y hyx, hupd y hy]]
    simp only [compV, Function.update_self]
    have e : ∑ y ∈ Finset.univ \ {x}, (((0 : ℤ) : ℝ) + μ * ((-B y x : ℤ) : ℝ)) * z y =
        μ * ∑ y ∈ Finset.univ \ {x}, (B x y : ℝ) * z y := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
      push_cast; rw [hskew]; ring
    rw [e, hrowx]; push_cast; ring
  · -- row `r ≠ x`
    have h := hz r
    rw [Finset.sum_eq_add_sum_diff_singleton_of_mem (Finset.mem_univ x)] at h
    rw [Finset.sum_congr rfl fun y hy => by
      have hyx : y ≠ x := by simpa using hy
      rw [hYY r y hrX hyx, hYY y r hyx hrX, hupd y hy]]
    rw [hYr r hrX, hYx r hrX, Function.update_self]
    rw [hXr r hrX, hXx r hrX] at h
    push_cast at h ⊢
    rw [hskew r x] at *
    linarith

/-- Along the moves of `moves_of_pot`, Perron vectors transform by `z_x ↦ (-μ)^{g(x)} z_x`. -/
theorem perronVec_of_pot {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B) (μ : ℝ) :
    ∀ (N : ℕ) (o o' : Equiv.Perm (Fin (m + 1))) (g : Fin (m + 1) → ℕ), ∑ v, g v = N →
      (∀ v w, B v w ≠ 0 → eta B o' v w - eta B o v w = (g v : ℤ) - g w) →
      ∀ z, IsPerronVec B o μ z → IsPerronVec B o' μ (fun x => (-μ) ^ g x * z x) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro o o' g hN hg z hz
    by_cases hconst : ∀ v w, g v = g w
    · have hs : SameOr B o o' := sameOr_of_eta hB (fun v w hvw => by
        have := hg v w hvw; rw [hconst v w] at this; omega)
      have hz' : IsPerronVec B o' μ z := by
        intro x; rw [← compV_congr hs]; exact hz x
      have e : (fun x => (-μ) ^ g x * z x) = ((-μ) ^ g 0) • z := by
        funext x; simp [hconst x 0]
      rw [e]; exact hz'.smul _
    obtain ⟨x, o1, hx1, ho1, hs1, hg'⟩ := pot_step hB hg hconst
    have hsum := sum_pot_step g hx1
    rw [hN] at hsum
    have hN1 : 1 ≤ N := by
      rw [← hN]; exact le_trans hx1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ x))
    have hz1 : IsPerronVec B o1 μ z := by intro y; rw [← compV_congr hs1]; exact hz y
    have hz2 := hz1.rotO hB
    rw [ho1] at hz2
    have hrest := ih (N - 1) (by omega) (rotO o1) o' _ hsum hg' _ hz2
    have e : (fun y => (-μ) ^ g y * z y) = fun y =>
        (-μ) ^ (if y = x then g y - 1 else g y) * Function.update z x (-μ * z x) y := by
      funext y
      by_cases hy : y = x
      · subst hy
        obtain ⟨k, hk⟩ : ∃ k, g y = k + 1 := ⟨g y - 1, by omega⟩
        rw [if_pos rfl, Function.update_self, hk, Nat.add_sub_cancel, pow_succ]; ring
      · rw [if_neg hy, Function.update_of_ne hy]
    rw [e]; exact hrest

lemma eta_diff_le {B : Mat n} (o o' : Equiv.Perm (Fin n)) (v w : Fin n) :
    |eta B o' v w - eta B o v w| ≤ 1 := by
  rw [abs_le]; unfold eta; constructor <;> split_ifs <;> omega

lemma eta_eq_iff {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)} {v w : Fin n}
    (hvw : B v w ≠ 0) :
    eta B o v w = eta B o' v w ↔ (opos o v < opos o w ↔ opos o' v < opos o' w) := by
  have hne := ne_of_joined hB hvw
  have h1 : opos o v ≠ opos o w := fun e => hne (opos_injective o e)
  have h2 : opos o' v ≠ opos o' w := fun e => hne (opos_injective o' e)
  have e1 : opos o w < opos o v ↔ ¬ opos o v < opos o w := by omega
  have e2 : opos o' w < opos o' v ↔ ¬ opos o' v < opos o' w := by omega
  unfold eta
  simp only [e1, e2]
  rcases lt_or_gt_of_ne hvw with hb | hb
  · simp only [hb, true_and, not_lt_of_gt hb, false_and, if_false]
    by_cases ha : opos o v < opos o w <;> by_cases ha' : opos o' v < opos o' w <;> simp [ha, ha']
  · simp only [hb, true_and, not_lt_of_gt hb, false_and, if_false]
    by_cases ha : opos o v < opos o w <;> by_cases ha' : opos o' v < opos o' w <;> simp [ha, ha']

/-- Orders with the same winding numbers have a nonnegative integer potential. -/
lemma exists_nat_potential {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B)
    {o o' : Equiv.Perm (Fin (m + 1))}
    (h : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B w → wind B o w = wind B o' w) :
    ∃ g : Fin (m + 1) → ℕ, ∀ v w, B v w ≠ 0 → eta B o' v w - eta B o v w = (g v : ℤ) - g w := by
  obtain ⟨g, hg⟩ := exists_potential hB (f := fun v w => eta B o' v w - eta B o v w)
    (fun v w => by
      show eta B o' w v - eta B o w v = -(eta B o' v w - eta B o v w)
      rw [eta_anti hB o' v w, eta_anti hB o v w]; ring)
    (fun ℓ w hw => by
      have := h ℓ w hw
      rw [wind_eq_sum_eta, wind_eq_sum_eta] at this
      rw [Finset.sum_sub_distrib]; linarith)
  obtain ⟨v0, -, hv0⟩ := Finset.exists_min_image Finset.univ g ⟨0, Finset.mem_univ _⟩
  refine ⟨fun v => (g v - g v0).toNat, fun v w hvw => ?_⟩
  rw [Int.toNat_of_nonneg (by linarith [hv0 v (Finset.mem_univ _)]),
    Int.toNat_of_nonneg (by linarith [hv0 w (Finset.mem_univ _)]), hg v w hvw]
  ring

/-- **Lemma `perronrule`** (the Perron rule). Let `o, o'` have the same winding numbers, let the
Perron vectors of `o'` for `μ > 0` form a line spanned by a positive vector `z'`, and let `z` be a
Perron vector of `o` with no zero entry. Then a joined pair is oriented the same way by `o` and
`o'` if and only if `z` has the same sign at its two ends. -/
theorem perron_rule {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B) {o o' : Equiv.Perm (Fin (m + 1))}
    (hw : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B w → wind B o w = wind B o' w)
    {μ : ℝ} (hμ : 0 < μ) {z z' : Fin (m + 1) → ℝ} (hz : IsPerronVec B o μ z)
    (hz0 : ∀ x, z x ≠ 0) (hline : ∀ y, IsPerronVec B o' μ y → ∃ c : ℝ, y = c • z')
    (hpos' : ∀ x, 0 < z' x) {v w : Fin (m + 1)} (hvw : B v w ≠ 0) :
    (opos o v < opos o w ↔ opos o' v < opos o' w) ↔ 0 < z v * z w := by
  obtain ⟨g, hg⟩ := exists_nat_potential hB hw
  obtain ⟨c, hc⟩ := hline _ (perronVec_of_pot hB μ _ o o' g rfl hg z hz)
  have hcx : ∀ x, (-μ) ^ g x * z x = c * z' x := fun x => by
    have := congrFun hc x; simpa using this
  have hc0 : c ≠ 0 := by
    intro h0; have := hcx v; rw [h0, zero_mul] at this
    exact mul_ne_zero (pow_ne_zero _ (by linarith)) (hz0 v) this
  have hP : 0 < (-μ) ^ (g v + g w) * (z v * z w) := by
    have e : (-μ) ^ (g v + g w) * (z v * z w) = (c * z' v) * (c * z' w) := by
      rw [← hcx v, ← hcx w, pow_add]; ring
    rw [e]
    have := hpos' v; have := hpos' w
    have : 0 < c * c := mul_self_pos.2 hc0
    nlinarith [mul_pos (hpos' v) (hpos' w)]
  rw [← eta_eq_iff hB hvw]
  have hd := hg v w hvw
  have hb := eta_diff_le (B := B) o o' v w
  constructor
  · intro heq
    have hgg : g v = g w := by omega
    rw [hgg, ← two_mul, pow_mul, neg_sq] at hP
    exact pos_of_mul_pos_right hP (pow_pos (by positivity) _).le
  · intro hzz
    by_contra hne
    have hodd : Odd (g v + g w) := by
      rcases Nat.even_or_odd (g v + g w) with he | ho
      · exfalso; apply hne; obtain ⟨k, hk⟩ := he
        rw [abs_le] at hb; omega
      · exact ho
    rw [hodd.neg_pow] at hP
    have : 0 < μ ^ (g v + g w) * (z v * z w) := mul_pos (pow_pos hμ _) hzz
    linarith

/-- **Lemma `perronrule`** (uniqueness): at most one class has a positive Perron vector. -/
theorem perron_unique {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B) {o o' : Equiv.Perm (Fin (m + 1))}
    (hw : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B w → wind B o w = wind B o' w)
    {μ : ℝ} (hμ : 0 < μ) {z z' : Fin (m + 1) → ℝ} (hz : IsPerronVec B o μ z)
    (hpos : ∀ x, 0 < z x) (hline : ∀ y, IsPerronVec B o' μ y → ∃ c : ℝ, y = c • z')
    (hpos' : ∀ x, 0 < z' x) : SameOr B o o' := fun v w hvw =>
  (perron_rule hB hw hμ hz (fun x => (hpos x).ne') hline hpos' hvw).2 (mul_pos (hpos v) (hpos w))

end QuiverMutation
