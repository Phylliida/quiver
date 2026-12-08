import QuiverMutation.COQ.LambdaProper

/-!
# One proper mutation of a seed order class (for [Ne, Thm 1.1])

[Ne] S. Neville, *Mutation-acyclic quivers are totally proper*, arXiv:2409.17832.

For a seed of an acyclic quiver, Seven's quasi-Cartan companion `A` (`aT`) determines the cochain
`edgeT B A` (`+1` on an arrow `x → y` with `a_xy > 0`, `-1` on an arrow `y → x` with `a_xy > 0`). The
linear orders `o` with `η_o - edgeT B A` a coboundary (`IsPotA`) form the class `Λ(B)`
(`cntA_chordless`). This file proves the key step (`isPotA_step`): if `k` is linearly proper in such
an `o`, then the proper mutation `(μ_k B, moveLast o k)` again has this property for the mutated
seed. Only the mutation rule of `A` (`aT_mutate`, `aT_mutate_k`), `|a_xy| = |b_xy|`, the symmetry of
`A` and the red/green rule at `k` (`green_out`, `red_in`) enter; the hypotheses are stated abstractly.
-/

namespace QuiverMutation.COQ

open Matrix QuiverMutation

variable {n : ℕ}

/-- `η_o - edgeT B A` is the coboundary of `g` on joined pairs. -/
def IsPotA (B : Mat n) (A : Fin n → Fin n → ℤ) (o : Equiv.Perm (Fin n)) (g : Fin n → ℤ) : Prop :=
  ∀ v w, B v w ≠ 0 → eta B o v w - edgeT B A v w = g v - g w

/-- The mutation coefficient `m_p = [sgn(c_k) b_kp]₊` (`mcoef`), with the colour of `k` as a
proposition. -/
def mc (green : Prop) [Decidable green] (B : Mat n) (k p : Fin n) : ℤ :=
  if green then pos (B k p) else pos (-B k p)

lemma edgeT_anti {B : Mat n} (hB : IsSkew B) {A : Fin n → Fin n → ℤ} (hA : ∀ x y, A x y = A y x)
    (x y : Fin n) : edgeT B A y x = -edgeT B A x y := by
  unfold edgeT; rw [hB x y, hA y x]
  simp only [neg_pos, neg_lt_zero]; ring

lemma abs_eq_or {a b : ℤ} (h : |a| = |b|) : a = b ∨ a = -b := abs_eq_abs.1 h

/-- The arithmetic core of the step, for `p ∈ In(k)`, `q ∈ Out(k)`. -/
lemma core_arith {Bpq Apq X Y s : ℤ} (hX : 0 < X) (hs : (s = 1 ∧ Y = X) ∨ (s = 0 ∧ Y = -X))
    (hA : Apq = Bpq ∨ Apq = -Bpq)
    (hP : Bpq ≠ 0 → -(if Bpq < 0 then (1 : ℤ) else 0) -
      ((if 0 < Bpq ∧ 0 < Apq then 1 else 0) - (if Bpq < 0 ∧ 0 < Apq then 1 else 0)) = -s)
    (hB' : Bpq + X ≠ 0) :
    -(if Bpq + X < 0 then (1 : ℤ) else 0) -
      ((if 0 < Bpq + X ∧ 0 < Apq + Y then 1 else 0) - (if Bpq + X < 0 ∧ 0 < Apq + Y then 1 else 0)) =
      -s := by
  by_cases h0 : Bpq = 0
  · have hA0 : Apq = 0 := by rcases hA with h | h <;> rw [h, h0]; simp
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> omega
  · have hP' := hP h0
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hA with rfl | rfl <;>
      split_ifs at hP' ⊢ <;> omega

lemma eta_of_before {B : Mat n} {o : Equiv.Perm (Fin n)} {v w : Fin n} (h : opos o v < opos o w) :
    eta B o v w = -(if B v w < 0 then 1 else 0) := by
  unfold eta; split_ifs <;> omega

/-- **The step** (proof of [Ne, Thm 1.1], last paragraph): for a seed-type matrix `A`, a linear
order `o` with `η_o - edgeT B A` a coboundary and `k` linearly proper in `o`, the proper mutation
`(μ_k B, moveLast o k)` has `η - edgeT (μ_k B) A'` a coboundary, `A'` the mutated matrix. -/
theorem isPotA_step {B : Mat n} (hB : IsSkew B) {A A' : Fin n → Fin n → ℤ} {k : Fin n}
    (green : Prop) [Decidable green]
    (hAsym : ∀ x y, A x y = A y x) (hA'sym : ∀ x y, A' x y = A' y x)
    (hAabs : ∀ x y, x ≠ y → |A x y| = |B x y|)
    (hA' : ∀ p q, p ≠ k → q ≠ k → A' p q = A p q + mc green B k q * A p k +
      mc green B k p * A k q + mc green B k p * mc green B k q * 2)
    (hA'k : ∀ q, q ≠ k → A' k q = -(A k q + mc green B k q * 2))
    (hgr : green → ∀ q, 0 < B k q → A k q < 0)
    (hrd : ¬ green → ∀ p, 0 < B p k → A p k < 0)
    {o : Equiv.Perm (Fin n)} {g : Fin n → ℤ} (hP : IsPotA B A o g) (hk : IsLinProperAt B o k) :
    ∃ g', IsPotA (mutate k B) A' (moveLast o k) g' := by
  set B' := mutate k B with hB'def
  have hB' : IsSkew B' := mutate_isSkew hB
  set o' := moveLast o k with ho'
  set g' : Fin n → ℤ := fun v => g v + (if green then 0 else if v = k then 1 else 0) with hg'
  refine ⟨g', ?_⟩
  -- facts at `k`
  have hAk : ∀ q, q ≠ k → (A k q = B k q ∨ A k q = -B k q) := fun q hq =>
    abs_eq_or (hAabs k q (Ne.symm hq))
  have hAk0 : ∀ q, q ≠ k → B k q = 0 → A k q = 0 := by
    intro q hq h0; have := hAabs k q (Ne.symm hq); rw [h0, abs_zero] at this
    exact abs_eq_zero.1 this
  have hpk : ∀ q, 0 < B q k → q ≠ k := fun q h => ne_of_pos hB h
  have hkq : ∀ q, 0 < B k q → q ≠ k := fun q h => (ne_of_pos hB h).symm
  have hetak : ∀ q, eta B o k q = 0 := eta_linProper_j hB hk
  -- the potential on `k`-edges, before the mutation
  have hPk : ∀ q, B k q ≠ 0 → -edgeT B A k q = g k - g q := by
    intro q hq; have := hP k q hq; rw [hetak] at this; linarith
  -- Step 1: edges `(k, q)`
  have step1 : ∀ q, q ≠ k → B' k q ≠ 0 →
      eta B' o' k q - edgeT B' A' k q = g' k - g' q := by
    intro q hq hBq
    have hBq' : B k q ≠ 0 := by
      rw [hB'def, mutate_apply_k_left] at hBq; exact neg_ne_zero.1 hBq
    rw [eta_moveLast_j B o hq]
    have e1 := hPk q hBq'
    have hB'kq : B' k q = -B k q := mutate_apply_k_left _ _ _
    have hA'kq := hA'k q hq
    have hAkq := hAk q hq
    simp only [hg', if_true, if_neg hq]
    unfold edgeT at e1 ⊢
    rw [hB'kq, hA'kq]
    unfold mc
    by_cases hgreen : green
    · simp only [hgreen, if_true, add_zero]
      rcases lt_or_gt_of_ne hBq' with hlt | hlt
      · rw [show pos (B k q) = 0 from max_eq_right hlt.le]
        rcases hAkq with h | h <;> rw [h] at e1 ⊢ <;> split_ifs at e1 ⊢ <;> omega
      · have hneg := hgr hgreen q hlt
        rw [show pos (B k q) = B k q from max_eq_left hlt.le]
        rcases hAkq with h | h <;> rw [h] at e1 ⊢ <;> split_ifs at e1 ⊢ <;> omega
    · simp only [hgreen, if_false, if_true]
      rcases lt_or_gt_of_ne hBq' with hlt | hlt
      · have hneg := hrd hgreen q (by rw [hB]; linarith)
        rw [hAsym] at hneg
        rw [show pos (-B k q) = -B k q from max_eq_left (by linarith)]
        rcases hAkq with h | h <;> rw [h] at e1 hneg ⊢ <;> split_ifs at e1 ⊢ <;> omega
      · rw [show pos (-B k q) = 0 from max_eq_right (by linarith)]
        rcases hAkq with h | h <;> rw [h] at e1 ⊢ <;> split_ifs at e1 ⊢ <;> omega
  -- the claim is antisymmetric
  have hanti : ∀ v w, B' v w ≠ 0 → eta B' o' v w - edgeT B' A' v w = g' v - g' w →
      eta B' o' w v - edgeT B' A' w v = g' w - g' v := by
    intro v w _ h
    rw [eta_anti hB' o' v w, edgeT_anti hB' hA'sym v w]; linarith
  have hB'ne : ∀ v w, B' v w ≠ 0 → B' w v ≠ 0 := fun v w h => by
    rw [hB']; exact neg_ne_zero.2 h
  -- Step D: `p ∈ In(k)`, `q ∈ Out(k)`
  have stepD : ∀ p q, 0 < B p k → 0 < B k q → B' p q ≠ 0 →
      eta B' o' p q - edgeT B' A' p q = g' p - g' q := by
    intro p q hp hq hpq
    have hpne := hpk p hp; have hqne := hkq q hq
    have hlt1 := hk.1 p hp; have hlt2 := hk.2 q hq
    have hlt : opos o' p < opos o' q := (moveLast_lt_iff_of_ne o hpne hqne).2 (by omega)
    have hlt0 : opos o p < opos o q := by omega
    rw [eta_of_before hlt]
    have hB'pq : B' p q = B p q + B p k * B k q := by
      simp only [hB'def, mutate, hpne, hqne, or_self, if_false]
      rw [show pos (B p k) = B p k from max_eq_left hp.le, show pos (B k q) = B k q from max_eq_left hq.le,
        show pos (-B p k) = 0 from max_eq_right (by linarith)]
      ring
    have hX : 0 < B p k * B k q := mul_pos hp hq
    have hpq_ne : p ≠ q := fun e => by rw [e] at hp; rw [hB] at hp; linarith
    have hApq : A p q = B p q ∨ A p q = -B p q := abs_eq_or (hAabs p q hpq_ne)
    -- the old potential at `(p, q)`
    have hold : B p q ≠ 0 → -(if B p q < 0 then (1 : ℤ) else 0) - edgeT B A p q = g p - g q := by
      intro h; have := hP p q h; rwa [eta_of_before hlt0] at this
    -- the potential at `k`
    have hkp : B k p ≠ 0 := by rw [hB]; exact neg_ne_zero.2 hp.ne'
    have e_p := hPk p hkp
    have e_q := hPk q hq.ne'
    have hg'pq : g' p - g' q = g p - g q := by simp only [hg', if_neg hpne, if_neg hqne]; ring
    rw [hg'pq]
    unfold edgeT at hold e_p e_q ⊢
    rw [hB'pq]
    have hAkp := hAk p hpne
    have hAkq := hAk q hqne
    by_cases hgreen : green
    · -- `A' p q = A p q + b_kq · a_pk`
      have hA'pq : A' p q = A p q + B k q * A p k := by
        rw [hA' p q hpne hqne]; unfold mc
        simp only [hgreen, if_true]
        rw [show pos (B k p) = 0 from max_eq_right (by rw [hB]; linarith),
          show pos (B k q) = B k q from max_eq_left hq.le]
        ring
      rw [hA'pq]
      have hneg := hgr hgreen q hq
      have hapk : A p k = B p k ∨ A p k = -B p k := by
        rw [hAsym]; rcases hAkp with h | h <;> rw [h, hB] <;> simp
      have hs : ((if 0 < A p k then (1 : ℤ) else 0) = 1 ∧ B k q * A p k = B p k * B k q) ∨
          ((if 0 < A p k then (1 : ℤ) else 0) = 0 ∧ B k q * A p k = -(B p k * B k q)) := by
        rcases hapk with h | h
        · left; rw [h, if_pos hp]; exact ⟨rfl, by ring⟩
        · right; rw [h, if_neg (by linarith)]; exact ⟨rfl, by ring⟩
      have hgpq : g p - g q = -(if 0 < A p k then 1 else 0) := by
        rw [hAsym k p] at e_p; rw [hAk q hqne |>.resolve_left (by intro h; rw [h] at hneg; linarith)] at e_q
        have hkp' : B k p < 0 := by rw [hB]; linarith
        simp only [hkp', not_lt.2 hkp'.le, false_and, true_and, if_false, hq, not_lt.2 hq.le] at e_p e_q
        split_ifs at e_q <;> omega
      rw [hgpq]
      refine core_arith hX hs hApq (fun h => ?_) (by rwa [← hB'pq])
      rw [hold h, hgpq]
    · -- `A' p q = A p q + b_pk · a_kq`
      have hA'pq : A' p q = A p q + B p k * A k q := by
        rw [hA' p q hpne hqne]; unfold mc
        simp only [hgreen, if_false]
        rw [show pos (-B k p) = B p k from by rw [hB]; simp [pos, max_eq_left hp.le],
          show pos (-B k q) = 0 from max_eq_right (by linarith)]
        ring
      rw [hA'pq]
      have hs : ((if 0 < A k q then (1 : ℤ) else 0) = 1 ∧ B p k * A k q = B p k * B k q) ∨
          ((if 0 < A k q then (1 : ℤ) else 0) = 0 ∧ B p k * A k q = -(B p k * B k q)) := by
        rcases hAkq with h | h
        · left; rw [h, if_pos hq]; exact ⟨rfl, rfl⟩
        · right; rw [h, if_neg (by linarith)]; exact ⟨rfl, by ring⟩
      have hneg := hrd hgreen p hp
      have hgpq : g p - g q = -(if 0 < A k q then 1 else 0) := by
        rw [hAsym k p] at e_p
        have hkp' : B k p < 0 := by rw [hB]; linarith
        simp only [hkp', not_lt.2 hkp'.le, false_and, true_and, if_false, hq, not_lt.2 hq.le,
          not_lt.2 hneg.le] at e_p e_q
        split_ifs at e_q <;> omega
      rw [hgpq]
      refine core_arith hX hs hApq (fun h => ?_) (by rwa [← hB'pq])
      rw [hold h, hgpq]
  -- all edges
  intro v w hvw
  by_cases hv : v = k
  · subst hv
    have hw : w ≠ v := by rintro rfl; exact hvw (by have := hB' w w; omega)
    exact step1 w hw hvw
  by_cases hw : w = k
  · subst hw
    exact hanti w v (hB'ne v w hvw) (step1 v hv (hB'ne v w hvw))
  rw [eta_moveLast_of_ne _ o hv hw]
  have hg'vw : g' v - g' w = g v - g w := by simp only [hg', if_neg hv, if_neg hw]; ring
  by_cases h0 : B k v = 0 ∨ B k w = 0
  · -- not both joined to `k`: nothing changes
    have hBe : B' v w = B v w := mutate_eq_of_zero hB hv hw h0
    have hAe : A' v w = A v w := by
      rw [hA' v w hv hw]; unfold mc
      rcases h0 with h | h
      · have h1 : A v k = 0 := by rw [hAsym]; exact hAk0 v hv h
        rw [h1]; simp only [h, neg_zero, pos, max_self, ite_self]; ring
      · have h1 : A k w = 0 := hAk0 w hw h
        rw [h1]; simp only [h, neg_zero, pos, max_self, ite_self]; ring
    rw [hg'vw]
    have hBvw : B v w ≠ 0 := by rwa [hBe] at hvw
    have := hP v w hBvw
    unfold eta edgeT at this ⊢
    rw [hBe, hAe]; exact this
  push Not at h0
  obtain ⟨hkv, hkw⟩ := h0
  rcases lt_or_gt_of_ne hkv with hkv' | hkv' <;> rcases lt_or_gt_of_ne hkw with hkw' | hkw'
  · -- `v, w ∈ In(k)`
    have hvk : 0 < B v k := by rw [hB]; linarith
    have hwk : 0 < B w k := by rw [hB]; linarith
    have hBe : B' v w = B v w := by
      simp only [hB'def, mutate, hv, hw, or_self, if_false]
      rw [show pos (B k w) = 0 from max_eq_right hkw'.le,
        show pos (-B v k) = 0 from max_eq_right (by linarith)]; ring
    have hAe : A' v w = A v w := by
      rw [hA' v w hv hw]; unfold mc
      by_cases hgreen : green
      · simp only [hgreen, if_true]
        rw [show pos (B k v) = 0 from max_eq_right hkv'.le, show pos (B k w) = 0 from max_eq_right hkw'.le]
        ring
      · simp only [hgreen, if_false]
        have h1 := hrd hgreen v hvk; have h2 := hrd hgreen w hwk
        have e1 : A v k = -B v k := by
          rcases abs_eq_or (hAabs v k hv) with h | h <;> [linarith; exact h]
        have e2 : A k w = -B w k := by
          rw [hAsym]; rcases abs_eq_or (hAabs w k hw) with h | h <;> [linarith; exact h]
        rw [e1, e2, show pos (-B k v) = B v k from by rw [hB]; simp [pos, max_eq_left hvk.le],
          show pos (-B k w) = B w k from by rw [hB]; simp [pos, max_eq_left hwk.le]]
        ring
    rw [hg'vw]
    have hBvw : B v w ≠ 0 := by rwa [hBe] at hvw
    have := hP v w hBvw
    unfold eta edgeT at this ⊢
    rw [hBe, hAe]; exact this
  · -- `v ∈ Out(k)`, `w ∈ In(k)`... signs: `B k v < 0` (v ∈ In), `B k w > 0` (w ∈ Out)
    have hvk : 0 < B v k := by rw [hB]; linarith
    have := stepD v w hvk hkw' hvw
    rw [eta_moveLast_of_ne _ o hv hw] at this
    exact this
  · -- `v ∈ Out(k)`, `w ∈ In(k)`
    have hwk : 0 < B w k := by rw [hB]; linarith
    have := stepD w v hwk hkv' (hB'ne v w hvw)
    have h2 := hanti w v (hB'ne v w hvw) this
    rw [eta_moveLast_of_ne _ o hv hw] at h2
    exact h2
  · -- `v, w ∈ Out(k)`
    have hBe : B' v w = B v w := by
      simp only [hB'def, mutate, hv, hw, or_self, if_false]
      rw [show pos (B v k) = 0 from max_eq_right (by rw [hB]; linarith),
        show pos (-B k w) = 0 from max_eq_right (by linarith)]; ring
    have hAe : A' v w = A v w := by
      rw [hA' v w hv hw]; unfold mc
      by_cases hgreen : green
      · simp only [hgreen, if_true]
        have h1 := hgr hgreen v hkv'; have h2 := hgr hgreen w hkw'
        have e1 : A v k = -B k v := by
          rw [hAsym]; rcases abs_eq_or (hAabs k v (Ne.symm hv)) with h | h <;> [linarith; exact h]
        have e2 : A k w = -B k w := by
          rcases abs_eq_or (hAabs k w (Ne.symm hw)) with h | h <;> [linarith; exact h]
        rw [e1, e2, show pos (B k v) = B k v from max_eq_left hkv'.le,
          show pos (B k w) = B k w from max_eq_left hkw'.le]
        ring
      · simp only [hgreen, if_false]
        rw [show pos (-B k v) = 0 from max_eq_right (by linarith),
          show pos (-B k w) = 0 from max_eq_right (by linarith)]
        ring
    rw [hg'vw]
    have hBvw : B v w ≠ 0 := by rwa [hBe] at hvw
    have := hP v w hBvw
    unfold eta edgeT at this ⊢
    rw [hBe, hAe]; exact this

end QuiverMutation.COQ
