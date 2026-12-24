import QuiverMutation.SimpleDesc.EvictSort5IdWalk

/-!
# LEVICT step 5, identification: the walks `walkAt` (cycle) and `walkDt` (two-ended fork)

* `walkAt_eq`: on a block labelled by the cycle, the walk from any node goes around the cycle along a labelling
  (a rotation, possibly followed by the reflection, of the given one).
* `walkDt_eq`: on a block labelled by `D̃_{m−1}` with marks `dltD` (leaves `1`, spine `2`), the walk from the
  first leaf lists the block along a labelling (an automorphic image of the given one) with the same marks.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

variable {n : ℕ} {c : Ctx n} {C : Finset (Fin n)} {m : ℕ} {g : ℕ → Fin n} {nb : Fin n → List (Fin n)}

/-! ### The cycle -/

theorem walkAt_eq (hnb : NbOK c C nb) (hcard : C.card = m) {Cl : List (Fin n)} (hlen : Cl.length = m)
    (hm : 3 ≤ m) (h : IsoN c C m (adjC m) g) {d₀ : Fin n} (hs : Cl.headD d₀ ∈ C) :
    ∃ g', IsoN c C m (adjC m) g' ∧ walkAt Cl nb d₀ = (List.range m).map g' := by
  obtain ⟨a, ha, hga⟩ := h.surj hcard _ hs
  -- rotate the labelling so that the start gets label `0`
  have h₁ : IsoN c C m (adjC m) (g ∘ rotN m a) :=
    h.comp (fun t ht => by unfold rotN; split_ifs <;> omega)
      (fun x hx y hy e => by unfold rotN at e; split_ifs at e <;> omega)
      (fun x hx y hy => by unfold rotN adjC; split_ifs <;> gram_fin)
  set g₁ := g ∘ rotN m a with hg₁
  have hg₁0 : g₁ 0 = Cl.headD d₀ := by
    rw [← hga]; simp only [hg₁, Function.comp_apply, rotN]; rw [if_pos (by omega), add_zero]
  have hN0 : Nset (adjC m) m 0 = {1, m - 1} := by
    ext b; simp only [mem_Nset, mem_insert, mem_singleton]; unfold adjC; omega
  -- the first step goes to label `1` or `m − 1`; reflect in the second case
  obtain ⟨w, hw, -, hfw⟩ := find?_nb_some hnb h₁ hcard (a := 0) (v := 1) (p := fun x => x != g₁ 0)
    (by omega) (by rw [hN0]; simp) (bne_iff_ne.2 (h₁.ne (by omega) (by omega) (by omega)))
  obtain ⟨g', hg', hg'0, hg'1⟩ : ∃ g', IsoN c C m (adjC m) g' ∧ g' 0 = g₁ 0 ∧ g' 1 = g₁ w := by
    rw [hN0] at hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact ⟨g₁, h₁, rfl, rfl⟩
    · refine ⟨g₁ ∘ reflC m, h₁.comp (fun t ht => by unfold reflC; split_ifs <;> omega)
        (fun x hx y hy e => by unfold reflC at e; split_ifs at e <;> omega)
        (fun x hx y hy => by unfold reflC adjC; split_ifs <;> gram_fin), ?_, ?_⟩
      · simp [reflC]
      · simp [reflC]
  refine ⟨g', hg', ?_⟩
  unfold walkAt
  simp only [hlen]
  rw [← hg₁0, ← hg'0]
  refine pathW_eq nb m g' (g' 0) (fun _ => ?_) (fun t ht => ?_)
  · rw [hg'0, hg'1]; exact hfw
  · exact step_nb hnb hg' hcard ht (fun b hb => by
      obtain ⟨-, -, hj⟩ := mem_Nset.1 hb; unfold adjC at hj; omega) (by unfold adjC; omega)

/-! ### The two-ended fork -/

/-- The marks of `D̃_{m−1}` in the standard labelling (leaves `1`, spine `2`). -/
def dltD (m t : ℕ) : ℤ := if t < 2 ∨ m - 2 ≤ t then 1 else 2

/-- A labelling by `D̃_{m−1}` carrying the marks `b` to `dltD`. -/
def IsoDt (c : Ctx n) (C : Finset (Fin n)) (m : ℕ) (g : ℕ → Fin n) (b : Vec n) : Prop :=
  IsoN c C m (adjDtm m) g ∧ ∀ t < m, b (g t) = dltD m t

lemma IsoDt.comp {b : Vec n} (h : IsoDt c C m g b) {ρ : ℕ → ℕ} (hρ : ∀ t < m, ρ t < m)
    (hinj : ∀ x < m, ∀ y < m, ρ x = ρ y → x = y) (hadj : ∀ x < m, ∀ y < m, (adjDtm m (ρ x) (ρ y) ↔ adjDtm m x y))
    (hd : ∀ t < m, dltD m (ρ t) = dltD m t) : IsoDt c C m (g ∘ ρ) b :=
  ⟨h.1.comp hρ hinj hadj, fun t ht => by simp only [Function.comp_apply]; rw [h.2 _ (hρ t ht), hd t ht]⟩

lemma IsoDt.comp_swap01 {b : Vec n} (hm : 6 ≤ m) (h : IsoDt c C m g b) : IsoDt c C m (g ∘ swap01) b :=
  h.comp (fun t ht => by unfold swap01; split_ifs <;> omega)
    (fun x hx y hy e => by unfold swap01 at e; split_ifs at e <;> omega)
    (fun x hx y hy => by unfold swap01 adjDtm FiniteType.adjDt; split_ifs <;> gram_fin)
    (fun t ht => by unfold swap01 dltD; split_ifs <;> gram_fin)

lemma IsoDt.comp_rev {b : Vec n} (hm : 6 ≤ m) (h : IsoDt c C m g b) : IsoDt c C m (g ∘ revN m) b :=
  h.comp (fun t ht => by unfold revN; omega)
    (fun x hx y hy e => by unfold revN at e; omega)
    (fun x hx y hy => by unfold revN adjDtm FiniteType.adjDt; omega)
    (fun t ht => by unfold revN dltD; split_ifs <;> gram_fin)

lemma IsoDt.comp_swapEnd {b : Vec n} (hm : 6 ≤ m) (h : IsoDt c C m g b) : IsoDt c C m (g ∘ swapEnd m) b :=
  h.comp (fun t ht => by unfold swapEnd; split_ifs <;> omega)
    (fun x hx y hy e => by unfold swapEnd at e; split_ifs at e <;> omega)
    (fun x hx y hy => by unfold swapEnd adjDtm FiniteType.adjDt; split_ifs <;> gram_fin)
    (fun t ht => by unfold swapEnd dltD; split_ifs <;> gram_fin)

lemma map_range_add3 (g : ℕ → Fin n) (K : ℕ) :
    (List.range (K + 3)).map g = g 0 :: g 1 :: g 2 :: (List.range K).map (fun t => g (t + 3)) := by
  simp only [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

theorem walkDt_eq (hnb : NbOK c C nb) (hcard : C.card = m) {Cl : List (Fin n)} (hCl : ∀ l, l ∈ Cl ↔ l ∈ C)
    (hlen : Cl.length = m) (hm : 8 ≤ m) {b : Vec n} (h : IsoDt c C m g b) (d₀ : Fin n) :
    ∃ g', IsoDt c C m g' b ∧ walkDt Cl nb d₀ = (List.range m).map g' := by
  have hN01 : ∀ a, a = 0 ∨ a = 1 → Nset (adjDtm m) m a = {2} := by
    intro a ha; ext x; simp only [mem_Nset, mem_singleton]; unfold adjDtm FiniteType.adjDt; omega
  have hN2 : Nset (adjDtm m) m 2 = {0, 1, 3} := by
    ext x; simp only [mem_Nset, mem_insert, mem_singleton]; unfold adjDtm FiniteType.adjDt; omega
  have hN3 : Nset (adjDtm m) m 3 = {2, 4} := by
    ext x; simp only [mem_Nset, mem_insert, mem_singleton]; unfold adjDtm FiniteType.adjDt; omega
  have hNb : Nset (adjDtm m) m (m - 3) = {m - 4, m - 2, m - 1} := by
    ext x; simp only [mem_Nset, mem_insert, mem_singleton]; unfold adjDtm FiniteType.adjDt; omega
  have hNi : ∀ t, 3 ≤ t + 1 → t + 1 ≤ m - 4 → ∀ x ∈ Nset (adjDtm m) m (t + 1), x = t ∨ x = t + 2 := by
    intro t ht1 ht2 x hx; obtain ⟨-, -, hj⟩ := mem_Nset.1 hx; unfold adjDtm FiniteType.adjDt at hj; omega
  have hadjs : ∀ t, 2 ≤ t → t + 1 ≤ m - 3 → adjDtm m t (t + 1) := by
    intro t h1 h2; unfold adjDtm FiniteType.adjDt; omega
  -- the start: a leaf
  obtain ⟨x, hx, hx1⟩ : ∃ x, Cl.find? (fun l => decide ((nb l).length = 1)) = some x ∧ (nb x).length = 1 := by
    rcases hf : Cl.find? (fun l => decide ((nb l).length = 1)) with _ | x
    · rw [List.find?_eq_none] at hf
      exfalso; refine hf (g 0) ((hCl _).2 (h.1.1 0 (by omega))) ?_
      rw [decide_eq_true_iff, nb_length hnb h.1 hcard (by omega), hN01 0 (Or.inl rfl)]; simp
    · have := List.find?_some hf
      exact ⟨x, rfl, of_decide_eq_true this⟩
  obtain ⟨a, ha, rfl⟩ := h.1.surj hcard x ((hCl x).1 (List.mem_of_find?_eq_some hx))
  rw [nb_length hnb h.1 hcard ha] at hx1
  have hleaf : a = 0 ∨ a = 1 ∨ a = m - 2 ∨ a = m - 1 := by
    by_contra hne
    have : 1 < (Nset (adjDtm m) m a).card := Finset.one_lt_card.2 ⟨a - 1,
      mem_Nset.2 ⟨by omega, by omega, by unfold adjDtm FiniteType.adjDt; omega⟩, a + 1,
      mem_Nset.2 ⟨by omega, by omega, by unfold adjDtm FiniteType.adjDt; omega⟩, by omega⟩
    omega
  -- normalize the start to label `0`
  obtain ⟨g₁, h₁, hg₁0⟩ : ∃ g₁, IsoDt c C m g₁ b ∧ g₁ 0 = g a := by
    rcases hleaf with rfl | rfl | rfl | rfl
    · exact ⟨g, h, rfl⟩
    · exact ⟨g ∘ swap01, h.comp_swap01 (by omega), by simp [swap01]⟩
    · refine ⟨(g ∘ revN m) ∘ swap01, (h.comp_rev (by omega)).comp_swap01 (by omega), ?_⟩
      show g (revN m (swap01 0)) = g (m - 2)
      unfold swap01 revN; rw [if_pos rfl]; exact congrArg g (by omega)
    · exact ⟨g ∘ revN m, h.comp_rev (by omega), by simp [revN]⟩
  have hs : (Cl.find? (fun l => decide ((nb l).length = 1))).getD d₀ = g₁ 0 := by
    rw [hx, Option.getD_some, hg₁0]
  have hb₁ : (nb (g₁ 0)).headD d₀ = g₁ 2 :=
    headD_nb hnb h₁.1 hcard (by omega) (fun x hx => by rw [hN01 0 (Or.inl rfl)] at hx; exact mem_singleton.1 hx)
      (by rw [hN01 0 (Or.inl rfl)]; simp) d₀
  have hℓ : (nb (g₁ 2)).find? (fun x => x != g₁ 0 && decide ((nb x).length = 1)) = some (g₁ 1) := by
    refine find?_nb hnb h₁.1 hcard (by omega) (fun x hx hp => ?_) (by rw [hN2]; simp) ?_
    · rw [hN2] at hx
      simp only [mem_insert, mem_singleton] at hx
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      rcases hx with rfl | rfl | rfl
      · exact absurd rfl hp.1
      · rfl
      · rw [nb_length hnb h₁.1 hcard (by omega), hN3, card_pair (by omega)] at hp; omega
    · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
      refine ⟨h₁.1.ne (by omega) (by omega) (by omega), ?_⟩
      rw [nb_length hnb h₁.1 hcard (by omega), hN01 1 (Or.inr rfl)]; simp
  have hnx : (nb (g₁ 2)).find? (fun x => x != g₁ 0 && x != g₁ 1) = some (g₁ 3) := by
    refine find?_nb hnb h₁.1 hcard (by omega) (fun x hx hp => ?_) (by rw [hN2]; simp) ?_
    · rw [hN2] at hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simp at hp
      · simp at hp
      · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne]
      exact ⟨h₁.1.ne (by omega) (by omega) (by omega), h₁.1.ne (by omega) (by omega) (by omega)⟩
  -- the branch at the far end
  obtain ⟨w, hw, hpw, hfw⟩ := find?_nb_some hnb h₁.1 hcard (a := m - 3) (v := m - 2)
    (p := fun x => x != g₁ (m - 4)) (by omega) (by rw [hNb]; simp)
    (bne_iff_ne.2 (h₁.1.ne (by omega) (by omega) (by omega)))
  have hw' : w = m - 2 ∨ w = m - 1 := by
    rw [hNb] at hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · simp at hpw
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨g', hg', hag, hgw⟩ : ∃ g', IsoDt c C m g' b ∧ (∀ t ≤ m - 3, g' t = g₁ t) ∧ g' (m - 2) = g₁ w := by
    rcases hw' with rfl | rfl
    · exact ⟨g₁, h₁, fun _ _ => rfl, rfl⟩
    · refine ⟨g₁ ∘ swapEnd m, h₁.comp_swapEnd (by omega), fun t ht => ?_, ?_⟩
      · simp only [Function.comp_apply, swapEnd]; rw [if_neg (by omega), if_neg (by omega)]
      · show g₁ (swapEnd m (m - 2)) = g₁ (m - 1)
        unfold swapEnd; rw [if_pos rfl]
  have hpath : pathW nb (m - 4) (g' 2) (g' 3) = (List.range (m - 4)).map (fun t => g' (t + 3)) := by
    refine pathW_eq nb (m - 4) (fun t => g' (t + 3)) (g' 2) (fun _ => ?_) (fun t ht => ?_)
    · exact step_nb hnb hg'.1 hcard (t := 2) (by omega) (hNi 2 (by omega) (by omega))
        (hadjs 3 (by omega) (by omega))
    · show (nb (g' (t + 3 + 1))).find? (fun x => x != g' (t + 3)) = some (g' (t + 3 + 2))
      by_cases ht' : t + 3 + 1 ≤ m - 4
      · exact step_nb hnb hg'.1 hcard (by omega) (hNi (t + 3) (by omega) ht') (hadjs _ (by omega) (by omega))
      · obtain rfl : t = m - 7 := by omega
        rw [show m - 7 + 3 + 1 = m - 3 by omega, show m - 7 + 3 + 2 = m - 2 by omega,
          show m - 7 + 3 = m - 4 by omega, hag _ le_rfl, hag _ (by omega), hgw]
        exact hfw
  have hL : [g₁ 0, g₁ 1, g₁ 2] ++ pathW nb (m - 4) (g₁ 2) (g₁ 3) = (List.range (m - 1)).map g' := by
    rw [← hag 0 (by omega), ← hag 1 (by omega), ← hag 2 (by omega), ← hag 3 (by omega), hpath,
      show m - 1 = m - 4 + 3 by omega, map_range_add3]
    rfl
  refine ⟨g', hg', ?_⟩
  unfold walkDt finishFork
  simp only [hs, hb₁, hℓ, hnx, Option.getD_some, hlen]
  rw [hL, getD_map_range (by omega), getD_map_range (by omega), getD_map_range (by omega)]
  have hlast : (nb (g' (m - 3))).find? (fun x => x != g' (m - 4) && x != g' (m - 2)) = some (g' (m - 1)) := by
    refine find?_nb hnb hg'.1 hcard (by omega) (fun x hx hp => ?_) (by rw [hNb]; simp) ?_
    · rw [hNb] at hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simp at hp
      · simp at hp
      · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne]
      exact ⟨hg'.1.ne (by omega) (by omega) (by omega), hg'.1.ne (by omega) (by omega) (by omega)⟩
  rw [hlast, Option.getD_some, map_range_succ, show m - 1 + 1 = m by omega]

end QuiverMutation.SimpleDesc.EvictSort5
