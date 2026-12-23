import QuiverMutation.SimpleDesc.PhaseCostKInv

/-!
# Validity of the per-phase budgets: more tools

* `p_agree`: the pairing at `j` only sees the coordinates adjacent to `j`.
* `comp_mono'`, `comp_insert_eq`: components grow with the occupied set, and do not change when the new label is
  not adjacent to them.
* `affNull_comp`: an affine component (stabilized growth vector killed by `G`) carries an affine null vector.
* `affine_adj_not_psd`: an occupied set containing an affine component and a label adjacent to it is not positive
  semidefinite (`Q(2d + e_j) = 4·Σ d_a G_aj + 2 < 0`).
* list-filter counting lemmas.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ}

lemma comp_mono' {G : Mat n} {A A' : Finset (Fin n)} (h : A ⊆ A') (l : Fin n) : comp G A l ⊆ comp G A' l := by
  have : ∀ k, (reachStep G A)^[k] {l} ⊆ (reachStep G A')^[k] {l} := by
    intro k
    induction k with
    | zero => exact subset_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro x hx
      rcases mem_union.1 hx with hx | hx
      · exact mem_union_left _ (ih hx)
      · obtain ⟨hxA, m, hm, hxm⟩ := mem_filter.1 hx
        exact mem_union_right _ (mem_filter.2 ⟨h hxA, m, ih hm, hxm⟩)
  exact this n

/-! ### Lists -/

lemma filter_append_single {α : Type} (p : α → Bool) (L : List α) (x : α) :
    (L ++ [x]).filter p = L.filter p ++ (if p x then [x] else []) := by
  rw [List.filter_append]
  by_cases h : p x <;> simp [h]

lemma filter_congr_mem {α : Type} {p q : α → Bool} :
    ∀ L : List α, (∀ x ∈ L, p x = q x) → L.filter p = L.filter q
  | [], _ => rfl
  | a :: L, h => by
    have ha := h a (by simp)
    have := filter_congr_mem L (fun x hx => h x (by simp [hx]))
    by_cases hp : p a = true
    · simp [List.filter_cons, hp, ← ha, this]
    · have hq : q a = false := by rw [← ha]; simpa using hp
      simp [List.filter_cons, hp, hq, this]

lemma length_filter_split {α : Type} [DecidableEq α] (C₀ C : Finset α) (h : C₀ ⊆ C) :
    ∀ L : List α, (L.filter (fun x => decide (x ∈ C))).length =
      (L.filter (fun x => decide (x ∈ C₀))).length + (L.filter (fun x => decide (x ∈ C \ C₀))).length
  | [] => rfl
  | a :: L => by
    have ih := length_filter_split C₀ C h L
    by_cases h0 : a ∈ C₀
    · have h1 : a ∈ C := h h0
      simp [List.filter_cons, h0, h1, ih]; omega
    · by_cases h1 : a ∈ C
      · simp [List.filter_cons, h0, h1, ih]; omega
      · simp [List.filter_cons, h0, h1, ih]

lemma filter_eq_self_of_mem {α : Type} [DecidableEq α] {A : Finset α} :
    ∀ L : List α, (∀ x ∈ L, x ∈ A) → L.filter (fun x => decide (x ∈ A)) = L
  | [], _ => rfl
  | a :: L, h => by
    have ha := h a (by simp)
    simp [List.filter_cons, ha, filter_eq_self_of_mem L (fun x hx => h x (by simp [hx]))]

/-! ### Quadratic form -/

lemma Q_add_left (G : Mat n) (u v w : Vec n) : UGFinite.Q G (u + v) w = UGFinite.Q G u w + UGFinite.Q G v w := by
  simp only [UGFinite.Q, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma Q_add_right (G : Mat n) (u v w : Vec n) : UGFinite.Q G u (v + w) = UGFinite.Q G u v + UGFinite.Q G u w := by
  simp only [UGFinite.Q, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma Q_smul_left (G : Mat n) (k : ℤ) (u w : Vec n) : UGFinite.Q G (k • u) w = k * UGFinite.Q G u w := by
  simp only [UGFinite.Q, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma Q_smul_right (G : Mat n) (k : ℤ) (u w : Vec n) : UGFinite.Q G u (k • w) = k * UGFinite.Q G u w := by
  simp only [UGFinite.Q, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma Q_ev_right (G : Mat n) (u : Vec n) (j : Fin n) : UGFinite.Q G u (ev j) = ∑ a, u a * G a j := by
  simp [UGFinite.Q, ev, Pi.single_apply]

lemma Q_ev_left (G : Mat n) (u : Vec n) (j : Fin n) : UGFinite.Q G (ev j) u = ∑ b, G j b * u b := by
  simp [UGFinite.Q, ev, Pi.single_apply]

namespace Ctx

variable {c : Ctx n}

lemma p_agree {R W : Vec n} {j : Fin n} (h : ∀ m, R m ≠ W m → c.G m j = 0) : c.p R j = c.p W j := by
  unfold p
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : R m = W m
  · rw [hm]
  · rw [h m hm, mul_zero, mul_zero]

lemma comp_insert_eq {A : Finset (Fin n)} {j l : Fin n} (hl : l ∈ A) (hna : ∀ m ∈ comp c.G A l, c.G j m = 0) :
    comp c.G (insert j A) l = comp c.G A l := by
  apply Subset.antisymm _ (comp_mono' (subset_insert _ _) l)
  refine comp_subset_closed (c := c) ⟨(comp_subset _ _ hl).trans (subset_insert _ _), fun x hx m hm hxm => ?_⟩
    (self_mem_comp _ _ _)
  rcases mem_insert.1 hx with rfl | hx
  · exact absurd (hna m hm) hxm
  · exact comp_closed _ _ hm hx hxm

lemma affNull_comp {A : Finset (Fin n)} {b : Vec n} (hgi : GI c A b) {j : Fin n} (hj : j ∈ A)
    (haff : ∀ l ∈ comp c.G A j, gb c.G b l = 0) : AffNull c.G (comp c.G A j) := by
  refine ⟨Ctx.marks (comp c.G A j) b, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
  · simp only [Ctx.marks, if_pos hl]; exact hgi.ok.pos l (comp_subset _ _ hj hl)
  · simp [Ctx.marks, hl]
  · rw [← haff l hl]
    unfold gb
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Ctx.marks]
    split_ifs with hm
    · rfl
    · by_cases hmA : m ∈ A
      · have := comp_sep hl hmA hm
        rw [c.gsym] at this
        simp [this]
      · simp [hgi.ok.zero m hmA]

/-- **An affine component with an adjacent label is not positive semidefinite.** -/
lemma affine_adj_not_psd (hcO : CtxOK c) {A' D : Finset (Fin n)} (hDA : D ⊆ A') (hS : ∀ l ∈ A', c.inS l)
    {j : Fin n} (hjA : j ∈ A') (hjD : j ∉ D) (haff : AffNull c.G D) {m₀ : Fin n} (hm₀ : m₀ ∈ D)
    (hadj : c.G j m₀ ≠ 0) (hpsd : UGStrategy.PSDon c.G A') : False := by
  obtain ⟨d, hd1, hd0, hdG⟩ := haff
  have hsupp : ∀ i, i ∉ A' → ((2 : ℤ) • d + ev j) i = 0 := by
    intro i hi
    have hiD : i ∉ D := fun h => hi (hDA h)
    have hij : i ≠ j := fun h => hi (h ▸ hjA)
    simp [hd0 i hiD, ev, Pi.single_apply, hij]
  have hQ := hpsd _ hsupp
  have hdd : UGFinite.Q c.G d d = 0 := by
    unfold UGFinite.Q
    refine Finset.sum_eq_zero fun a _ => ?_
    have : ∑ b, d a * c.G a b * d b = d a * ∑ b, c.G a b * d b := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [this]
    by_cases ha : a ∈ D
    · rw [hdG a ha, mul_zero]
    · rw [hd0 a ha, zero_mul]
  have hs : ∑ a, d a * c.G a j ≤ -1 := by
    have hterm : ∀ a, d a * c.G a j ≤ 0 := by
      intro a
      by_cases ha : a ∈ D
      · have haj : a ≠ j := fun h => hjD (h ▸ ha)
        have := hcO.obt a j (hS a (hDA ha)) (hS j hjA) haj
        have := hd1 a ha
        nlinarith
      · rw [hd0 a ha, zero_mul]
    have hm : d m₀ * c.G m₀ j ≤ -1 := by
      have h1 := hd1 m₀ hm₀
      have hm₀j : m₀ ≠ j := fun h => hjD (h ▸ hm₀)
      have h2 := hcO.obt m₀ j (hS m₀ (hDA hm₀)) (hS j hjA) hm₀j
      have h3 : c.G m₀ j ≠ 0 := by rw [c.gsym]; exact hadj
      have h4 : c.G m₀ j ≤ -1 := by omega
      nlinarith
    calc ∑ a, d a * c.G a j = d m₀ * c.G m₀ j + ∑ a ∈ univ.erase m₀, d a * c.G a j := by
          exact (Finset.add_sum_erase _ _ (mem_univ _)).symm
      _ ≤ -1 + 0 := by
          gcongr
          exact Finset.sum_nonpos fun a _ => hterm a
      _ = -1 := by ring
  have hexp : UGFinite.Q c.G ((2 : ℤ) • d + ev j) ((2 : ℤ) • d + ev j) =
      4 * UGFinite.Q c.G d d + 4 * ∑ a, d a * c.G a j + c.G j j := by
    rw [Q_add_left, Q_add_right, Q_add_right, Q_smul_left, Q_smul_left, Q_smul_right, Q_smul_right,
      Q_ev_right, Q_ev_left, Q_ev_right]
    have : ∑ b, c.G j b * d b = ∑ a, d a * c.G a j :=
      Finset.sum_congr rfl fun a _ => by rw [c.gsym]; ring
    rw [this]
    simp [ev, Pi.single_apply]
    ring
  rw [hexp, hdd, hcO.diag j] at hQ
  omega

end Ctx

end QuiverMutation.SimpleDesc.Phase
