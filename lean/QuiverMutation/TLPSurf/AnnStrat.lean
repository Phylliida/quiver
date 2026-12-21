import QuiverMutation.TLPSurf.AnnState

/-!
# The sufficiency strategy: tools (TLPSURF4, affine A)

[P10] `P10-PROOF.md`, "All ranks of affine type A", "Sufficiency".

* `Legal B D k s`: the sign `s` is legal at `k` for degrees `D` (all out-degrees `0` for `s = 0`, all
  in-degrees `0` for `s = 1`).
* `test_update`, `test_copy`: the test after changing the chord and the height of one label.
* Neighbours of a flipped diagonal of a quadrilateral (`in_ac`, `out_ac`, `in_bd`, `out_bd`, and
  the converse arrow lemmas), `legal_of`, `deg_of`.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {m p q : ℕ}

/-- The sign `s` is legal at `k` for the degrees `D`. -/
def Legal {n : ℕ} (B : Mat n) (D : Fin n → Fin n → ℤ) (k : Fin n) (s : ℤ) : Prop :=
  (s = 0 → ∀ i, 0 < B k i → D k i = 0) ∧ (s = 1 → ∀ j, 0 < B j k → D j k = 0)

/-- The test after changing the chord of `k` to `y` and its height to `v`. -/
lemma test_update {T : Fin (m + 1) → ℕ × ℕ} {H : Fin (m + 1) → ℤ} (ht : Test p q T H)
    {k : Fin (m + 1)} {y : ℕ × ℕ} {v : ℤ}
    (h1 : ∀ j, j ≠ k → v - H j ≤ 1 ∧ H j - v ≤ 1)
    (h2 : IsBr p y → ∀ i, i ≠ k → ¬ IsBr p (T i) → H i ≤ v)
    (h3 : ¬ IsBr p y → ∀ j, j ≠ k → IsBr p (T j) → v ≤ H j)
    (h4 : IsOut p y → 4 ≤ p → ∀ i, i ≠ k → IsOut p (T i) → H i = v)
    (h5 : IsIn p y → 4 ≤ q → ∀ i, i ≠ k → IsIn p (T i) → H i = v) :
    Test p q (Function.update T k y) (Function.update H k v) := by
  refine ⟨fun i j => ?_, fun i j hi hj => ?_, fun hp i j hi hj => ?_, fun hq i j hi hj => ?_⟩
  · by_cases hik : i = k <;> by_cases hjk : j = k
    · rw [hik, hjk]; simp
    · rw [hik, Function.update_self, Function.update_of_ne hjk]; exact (h1 j hjk).1
    · rw [hjk, Function.update_self, Function.update_of_ne hik]; exact (h1 i hik).2
    · rw [Function.update_of_ne hik, Function.update_of_ne hjk]; exact ht.spread i j
  · by_cases hik : i = k <;> by_cases hjk : j = k
    · rw [hik] at hi; rw [hjk] at hj; exact absurd hj hi
    · rw [hik, Function.update_self] at hi ⊢
      rw [Function.update_of_ne hjk] at hj ⊢
      exact h3 hi j hjk hj
    · rw [hjk, Function.update_self] at hj ⊢
      rw [Function.update_of_ne hik] at hi ⊢
      exact h2 hj i hik hi
    · rw [Function.update_of_ne hik] at hi ⊢; rw [Function.update_of_ne hjk] at hj ⊢
      exact ht.per_le i j hi hj
  · by_cases hik : i = k <;> by_cases hjk : j = k
    · rw [hik, hjk]
    · rw [hik, Function.update_self] at hi ⊢
      rw [Function.update_of_ne hjk] at hj ⊢
      exact (h4 hi hp j hjk hj).symm
    · rw [hjk, Function.update_self] at hj ⊢
      rw [Function.update_of_ne hik] at hi ⊢
      exact h4 hj hp i hik hi
    · rw [Function.update_of_ne hik] at hi ⊢; rw [Function.update_of_ne hjk] at hj ⊢
      exact ht.outer hp i j hi hj
  · by_cases hik : i = k <;> by_cases hjk : j = k
    · rw [hik, hjk]
    · rw [hik, Function.update_self] at hi ⊢
      rw [Function.update_of_ne hjk] at hj ⊢
      exact (h5 hi hq j hjk hj).symm
    · rw [hjk, Function.update_self] at hj ⊢
      rw [Function.update_of_ne hik] at hi ⊢
      exact h5 hj hq i hik hi
    · rw [Function.update_of_ne hik] at hi ⊢; rw [Function.update_of_ne hjk] at hj ⊢
      exact ht.inner hq i j hi hj

/-- The test after giving `k` the chord `y` and the height of a label `l ≠ k` of the same kind. -/
lemma test_copy {T : Fin (m + 1) → ℕ × ℕ} {H : Fin (m + 1) → ℤ} (ht : Test p q T H)
    {k l : Fin (m + 1)} (hl : l ≠ k) {y : ℕ × ℕ}
    (hkind : (IsBr p y ↔ IsBr p (T l)) ∧ (IsOut p y ↔ IsOut p (T l)) ∧ (IsIn p y ↔ IsIn p (T l))) :
    Test p q (Function.update T k y) (Function.update H k (H l)) := by
  refine test_update ht (fun j _ => ⟨ht.spread l j, ht.spread j l⟩)
    (fun hy i _ hi => ht.per_le i l hi (hkind.1.1 hy))
    (fun hy j _ hj => ht.per_le l j (fun h => hy (hkind.1.2 h)) hj)
    (fun hy hp i _ hi => ht.outer hp i l hi (hkind.2.1.1 hy))
    (fun hy hq i _ hi => ht.inner hq i l hi (hkind.2.2.1 hy))

lemma test_congr {T T' : Fin (m + 1) → ℕ × ℕ} {H : Fin (m + 1) → ℤ}
    (hk : ∀ i, (IsBr p (T' i) ↔ IsBr p (T i)) ∧ (IsOut p (T' i) ↔ IsOut p (T i)) ∧
      (IsIn p (T' i) ↔ IsIn p (T i))) (ht : Test p q T H) : Test p q T' H :=
  ⟨ht.spread, fun i j hi hj => ht.per_le i j (fun h => hi ((hk i).1.2 h)) ((hk j).1.1 hj),
    fun hp i j hi hj => ht.outer hp i j ((hk i).2.1.1 hi) ((hk j).2.1.1 hj),
    fun hq i j hi hj => ht.inner hq i j ((hk i).2.2.1 hi) ((hk j).2.2.1 hj)⟩

section Nbr

variable {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T)
include hT

/-- A chord arrow between carrying chords is an arrow of the matrix. -/
lemma AnnTri.arr_of_sits {i j : Fin (m + 1)} {x y : ℕ × ℕ} (hx : Sits p c T i x)
    (hy : Sits p c T j y) (h : ArrE (AE p q c T) x y) : 0 < annB p q c T i j := by
  by_contra hc; exact hT.no_arr (not_lt.1 hc) hx hy h

/-- A bridge edge carries a label. -/
lemma AnnTri.sits_of_br {x : ℕ × ℕ} (hx : AE p q c T x) (hb : IsBr p x) : ∃ j, Sits p c T j x := by
  rcases hT.side_or_label hx with h | ⟨j, -, rfl⟩
  · unfold IsSide at h; unfold IsBr at hb
    rcases h with ⟨h1, h2, h3 | h3⟩
    · refine ⟨c, Or.inr ⟨rfl, ?_⟩⟩; ext <;> simp only <;> omega
    · refine ⟨c, Or.inl ?_⟩; rw [hT.cut]; ext <;> simp only <;> omega
  · exact ⟨j, sits_self j⟩

/-- A diagonal edge carries a label. -/
lemma AnnTri.sits_of_diag {x : ℕ × ℕ} (hx : AE p q c T x) (h2 : x.1 + 2 ≤ x.2)
    (h3 : ¬ (x.1 = 0 ∧ x.2 = p + q + 1)) : ∃ j, j ≠ c ∧ T j = x :=
  hT.label_of_edge hx h2 h3

/-- No label on a short side other than `(p, p+1)`. -/
lemma AnnTri.no_sits_short {j : Fin (m + 1)} {x : ℕ × ℕ} (h1 : x.1 + 1 = x.2)
    (h2 : x ≠ (p, p + 1)) : ¬ Sits p c T j x := by
  rintro (h | ⟨-, h⟩)
  · by_cases hj : j = c
    · rw [hj, hT.cut] at h; rw [h] at h1; simp only at h1; have := hT.hp; omega
    · have := hT.lt hj; rw [← h] at this; omega
  · exact h2 h

/-- A peripheral carrying chord is the chord of the label. -/
lemma AnnTri.sits_per {j : Fin (m + 1)} {x : ℕ × ℕ} (h : Sits p c T j x) (hx : ¬ IsBr p x) :
    x = T j ∧ j ≠ c := by
  rcases h with h | ⟨hj, h⟩
  · refine ⟨h, fun hj => hx ?_⟩
    rw [h, hj]; exact hT.br_cut
  · exfalso; apply hx; rw [h]; unfold IsBr; simp only; have := hT.hq; omega

lemma AnnTri.kind_sits {j : Fin (m + 1)} {x : ℕ × ℕ} (h : Sits p c T j x) :
    (IsBr p x ↔ IsBr p (T j)) ∧ (IsOut p x ↔ IsOut p (T j)) ∧ (IsIn p x ↔ IsIn p (T j)) := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  · rw [hT.cut]; unfold IsBr IsOut IsIn; simp only; have := hT.hq; have := hT.hp; omega

/-- Degrees on arrows between carrying chords. -/
lemma AnnTri.deg_of {H : Fin (m + 1) → ℤ}
    (hdeg : ∀ i j, 0 < annB p q c T i j →
      0 ≤ gP p T i j + H j - H i ∧ gP p T i j + H j - H i ≤ 1)
    {i j : Fin (m + 1)} {x y : ℕ × ℕ} (hx : Sits p c T i x) (hy : Sits p c T j y)
    (h : ArrE (AE p q c T) x y) : 0 ≤ gC p x y + H j - H i ∧ gC p x y + H j - H i ≤ 1 := by
  rw [← hT.gP_eq_gC hx hy]; exact hdeg i j (hT.arr_of_sits hx hy h)

/-- Legality from the neighbour chords. -/
lemma AnnTri.legal_of {H : Fin (m + 1) → ℤ} {k : Fin (m + 1)} {κ : ℕ × ℕ}
    (hκ : Sits p c T k κ) {X1 X2 Y1 Y2 : ℕ × ℕ}
    (hin : ∀ j, 0 < annB p q c T j k → ∃ x, Sits p c T j x ∧ (x = X1 ∨ x = X2))
    (hout : ∀ i, 0 < annB p q c T k i → ∃ x, Sits p c T i x ∧ (x = Y1 ∨ x = Y2)) {s : ℤ}
    (h0 : s = 0 → ∀ i x, Sits p c T i x → (x = Y1 ∨ x = Y2) → gC p κ x + H i - H k = 0)
    (h1 : s = 1 → ∀ j x, Sits p c T j x → (x = X1 ∨ x = X2) → gC p x κ + H k - H j = 0) :
    Legal (annB p q c T) (fun i j => gP p T i j + H j - H i) k s := by
  refine ⟨fun hs i hi => ?_, fun hs j hj => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := hout i hi
    simp only; rw [hT.gP_eq_gC hκ hx]; exact h0 hs i x hx hx'
  · obtain ⟨x, hx, hx'⟩ := hin j hj
    simp only; rw [hT.gP_eq_gC hx hκ]; exact h1 hs j x hx hx'

section Quad

variable {k : Fin (m + 1)} (hk : k ≠ c) {a b e d : ℕ}
  (hq : Quad (p + q + 2) (T ∘ c.succAbove) a b e d)
include hk hq

lemma AnnTri.in_ac (hka : T k = (a, e)) {j : Fin (m + 1)} (h : 0 < annB p q c T j k) :
    ∃ x, Sits p c T j x ∧ (x = (a, b) ∨ x = (e, d)) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hT.exists_arr h
  rw [sits_of_ne hk hy, hka] at hxy
  exact ⟨x, hx, (arrE_to_ac hT.tri hq (hT.sits_edge hx)).1 hxy⟩

lemma AnnTri.out_ac (hka : T k = (a, e)) {i : Fin (m + 1)} (h : 0 < annB p q c T k i) :
    ∃ x, Sits p c T i x ∧ (x = (b, e) ∨ x = (a, d)) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hT.exists_arr h
  rw [sits_of_ne hk hx, hka] at hxy
  exact ⟨y, hy, (arrE_from_ac hT.tri hq (hT.sits_edge hy)).1 hxy⟩

lemma AnnTri.in_bd (hkb : T k = (b, d)) {j : Fin (m + 1)} (h : 0 < annB p q c T j k) :
    ∃ x, Sits p c T j x ∧ (x = (b, e) ∨ x = (a, d)) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hT.exists_arr h
  rw [sits_of_ne hk hy, hkb] at hxy
  exact ⟨x, hx, (arrE_to_bd hT.tri hq (hT.sits_edge hx)).1 hxy⟩

lemma AnnTri.out_bd (hkb : T k = (b, d)) {i : Fin (m + 1)} (h : 0 < annB p q c T k i) :
    ∃ x, Sits p c T i x ∧ (x = (a, b) ∨ x = (e, d)) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hT.exists_arr h
  rw [sits_of_ne hk hx, hkb] at hxy
  exact ⟨y, hy, (arrE_from_bd hT.tri hq (hT.sits_edge hy)).1 hxy⟩

lemma AnnTri.arrin_ac (hka : T k = (a, e)) {j : Fin (m + 1)} {x : ℕ × ℕ} (hx : Sits p c T j x)
    (h : x = (a, b) ∨ x = (e, d)) : ArrE (AE p q c T) x (T k) := by
  rw [hka]; exact (arrE_to_ac hT.tri hq (hT.sits_edge hx)).2 h

lemma AnnTri.arrout_ac (hka : T k = (a, e)) {i : Fin (m + 1)} {x : ℕ × ℕ} (hx : Sits p c T i x)
    (h : x = (b, e) ∨ x = (a, d)) : ArrE (AE p q c T) (T k) x := by
  rw [hka]; exact (arrE_from_ac hT.tri hq (hT.sits_edge hx)).2 h

lemma AnnTri.arrin_bd (hkb : T k = (b, d)) {j : Fin (m + 1)} {x : ℕ × ℕ} (hx : Sits p c T j x)
    (h : x = (b, e) ∨ x = (a, d)) : ArrE (AE p q c T) x (T k) := by
  rw [hkb]; exact (arrE_to_bd hT.tri hq (hT.sits_edge hx)).2 h

lemma AnnTri.arrout_bd (hkb : T k = (b, d)) {i : Fin (m + 1)} {x : ℕ × ℕ} (hx : Sits p c T i x)
    (h : x = (a, b) ∨ x = (e, d)) : ArrE (AE p q c T) (T k) x := by
  rw [hkb]; exact (arrE_from_bd hT.tri hq (hT.sits_edge hx)).2 h

end Quad

end Nbr

end QuiverMutation.TLP.Annulus
