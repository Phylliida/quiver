import QuiverMutation.SimpleDesc.EvictSort5IdBase
import QuiverMutation.AffClass.Bound

/-!
# LEVICT step 5, identification: the models as standard graphs, and the walks `walkA`, `walkD`

* Standard adjacencies on `{0, …, m−1}`: the path `adjA`, the fork `adjDm m` (path `0 − ⋯ − (m−2)` and the edge
  `(m−3) − (m−1)`, as `FPSTData.adjD`), the cycle `adjC m`, the two-ended fork `adjDtm m` (as
  `FiniteType.adjDt (m−1)`). The Gram matrices of the models of `EvictCoord*` are `stdG` of these through the index
  maps of `tryModelC` (`gramA_std`, `gramD_std`, `gramAt_std`, `gramDt_std`).
* `walkA_eq`, `walkD_eq`: on a block labelled by the path (fork), the walk lists the block along a labelling
  (from either end of the path; from the far leaf of the fork, both short leaves in either order).
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

variable {n : ℕ}

/-! ### Standard adjacencies and the model Gram matrices -/

/-- The path on `ℕ`. -/
def adjA (a b : ℕ) : Prop := a + 1 = b ∨ b + 1 = a
/-- The fork `D_m`: the path `0 − ⋯ − (m−2)` and the edge `(m−3) − (m−1)`. -/
def adjDm (m a b : ℕ) : Prop := FPSTData.adjD m a b ∨ FPSTData.adjD m b a
/-- The cycle on `{0, …, m−1}`. -/
def adjC (m a b : ℕ) : Prop := a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b + 1 = m) ∨ (b = 0 ∧ a + 1 = m)
/-- The two-ended fork `D̃_{m−1}`: leaves `0, 1` at `2`, the spine `2 − ⋯ − (m−3)`, leaves `m−2, m−1` at `m−3`. -/
def adjDtm (m a b : ℕ) : Prop := FiniteType.adjDt (m - 1) a b ∨ FiniteType.adjDt (m - 1) b a

/-- Finishing tactic for the case splits of the Gram comparisons. -/
macro "gram_fin" : tactic =>
  `(tactic| ((try simp only [false_and, and_false, or_false, false_or, true_and, and_true, true_or, or_true,
      not_false_eq_true, not_true_eq_false] at *) <;>
    first | rfl | omega | (simp_all <;> omega)))

lemma gramA_std (m : ℕ) (i j : Fin m) : gramZ (aZ m) i j = stdG adjA i.val j.val := by
  rw [gram_A]; unfold stdG adjA; simp only [Fin.ext_iff]
  split_ifs <;> gram_fin

lemma gramD_std (k : ℕ) (i j : Fin (k + 2)) : gramZ (dZ k) i j = stdG (adjDm (k + 2)) i.val j.val := by
  rw [gram_D']; unfold stdG adjDm FPSTData.adjD; simp only [Fin.ext_iff]
  have := i.isLt; have := j.isLt
  split_ifs <;> gram_fin

lemma gramAt_std {k : ℕ} (hk : 2 ≤ k) (i j : Option (Fin k)) :
    gramZ (atZ k) i j = stdG (adjC (k + 1)) (idxO i) (idxO j) := by
  rcases i with _ | i <;> rcases j with _ | j
  · rw [gram_At_none k (by omega)]; simp [idxO, stdG_self]
  · rw [gram_At_none_some]; unfold stdG adjC; simp only [idxO]
    have := j.isLt
    split_ifs <;> gram_fin
  · rw [gramZ_symm, gram_At_none_some]; unfold stdG adjC; simp only [idxO]
    have := i.isLt
    split_ifs <;> gram_fin
  · rw [gram_At_some, gram_A]; unfold stdG adjC; simp only [idxO, Fin.ext_iff]
    have := i.isLt; have := j.isLt
    split_ifs <;> gram_fin

lemma gram_Dt_none (k : ℕ) : gramZ (dtZ k) none none = 2 := by
  have h01 : ((1 : Fin (k + 2)) : ℕ) = 1 := by simp
  rw [gramZ]; simp only [dtZ, Pi.neg_apply, neg_mul, mul_neg, neg_neg]; rw [sumZ_sa]
  simp [h01]

lemma gramDt_std {k : ℕ} (hk : 2 ≤ k) (i j : Option (Fin (k + 2))) :
    gramZ (dtZ k) i j = stdG (adjDtm (k + 3)) (idxO i) (idxO j) := by
  have h01 : ((1 : Fin (k + 2)) : ℕ) = 1 := by simp
  have h00 : ((0 : Fin (k + 2)) : ℕ) = 0 := by simp
  rcases i with _ | i <;> rcases j with _ | j
  · rw [gram_Dt_none]; simp [idxO, stdG_self]
  · rw [gram_Dt_none_some, dZ_apply, dZ_apply]; unfold stdG adjDtm FiniteType.adjDt
    rw [h00, h01]; clear h00 h01
    simp only [idxO]
    have := j.isLt
    split_ifs <;> gram_fin
  · rw [gramZ_symm, gram_Dt_none_some, dZ_apply, dZ_apply]; unfold stdG adjDtm FiniteType.adjDt
    rw [h00, h01]; clear h00 h01
    simp only [idxO]
    have := i.isLt
    split_ifs <;> gram_fin
  · show gramZ (dZ k) i j = _
    clear h00 h01
    rw [gram_D']; unfold stdG adjDtm FiniteType.adjDt; simp only [idxO, Fin.ext_iff]
    have := i.isLt; have := j.isLt
    split_ifs <;> gram_fin

/-! ### Index maps -/

lemma unFin_val (m : ℕ) (i : Fin m) : unFin m i.val = some i := by simp [unFin]

lemma unO_idxO (k : ℕ) (i : Option (Fin k)) : unO k (idxO i) = some i := by
  rcases i with _ | i
  · rfl
  · simp [idxO, unO, unFin]

lemma idxO_lt {k : ℕ} (i : Option (Fin k)) : idxO i < k + 1 := by
  rcases i with _ | i
  · simp [idxO]
  · simp [idxO]

/-! ### Automorphisms of the standard graphs -/

/-- Reversal `t ↦ m − 1 − t`. -/
def revN (m t : ℕ) : ℕ := m - 1 - t
/-- Exchange of the two short leaves `m − 2`, `m − 1`. -/
def swapEnd (m t : ℕ) : ℕ := if t = m - 2 then m - 1 else if t = m - 1 then m - 2 else t
/-- Exchange of `0` and `1`. -/
def swap01 (t : ℕ) : ℕ := if t = 0 then 1 else if t = 1 then 0 else t
/-- Rotation by `a` of the cycle. -/
def rotN (m a t : ℕ) : ℕ := if a + t < m then a + t else a + t - m
/-- Reflection of the cycle fixing `0`. -/
def reflC (m t : ℕ) : ℕ := if t = 0 then 0 else m - t

/-! ### Neighbour lists through labellings -/

variable {c : Ctx n} {C : Finset (Fin n)} {m : ℕ} {adj : ℕ → ℕ → Prop} {g : ℕ → Fin n}
  {nb : Fin n → List (Fin n)}

lemma find?_nb (hnb : NbOK c C nb) (h : IsoN c C m adj g) (hcard : C.card = m) {a v : ℕ} (ha : a < m)
    {p : Fin n → Bool} (hu : ∀ b ∈ Nset adj m a, p (g b) = true → b = v) (hv : v ∈ Nset adj m a)
    (hp : p (g v) = true) : (nb (g a)).find? p = some (g v) := by
  refine find?_eq_of (fun x hx hpx => ?_) ((mem_nb hnb h hcard ha _).2 ⟨v, hv, rfl⟩) hp
  obtain ⟨b, hb, rfl⟩ := (mem_nb hnb h hcard ha x).1 hx
  rw [hu b hb hpx]

lemma find?_nb_some (hnb : NbOK c C nb) (h : IsoN c C m adj g) (hcard : C.card = m) {a v : ℕ} (ha : a < m)
    {p : Fin n → Bool} (hv : v ∈ Nset adj m a) (hp : p (g v) = true) :
    ∃ w ∈ Nset adj m a, p (g w) = true ∧ (nb (g a)).find? p = some (g w) := by
  rcases hf : (nb (g a)).find? p with _ | x
  · rw [List.find?_eq_none] at hf
    exact absurd hp (hf _ ((mem_nb hnb h hcard ha _).2 ⟨v, hv, rfl⟩))
  · obtain ⟨w, hw, rfl⟩ := (mem_nb hnb h hcard ha x).1 (List.mem_of_find?_eq_some hf)
    have := List.find?_some hf
    exact ⟨w, hw, this, rfl⟩

/-- A step along a labelled path. -/
lemma step_nb (hnb : NbOK c C nb) (h : IsoN c C m adj g) (hcard : C.card = m) {t : ℕ} (ht : t + 2 < m)
    (hN : ∀ b ∈ Nset adj m (t + 1), b = t ∨ b = t + 2) (hadj : adj (t + 1) (t + 2)) :
    (nb (g (t + 1))).find? (fun x => x != g t) = some (g (t + 2)) := by
  refine find?_nb hnb h hcard (by omega) (fun b hb hp => ?_) (mem_Nset.2 ⟨ht, by omega, hadj⟩)
    (bne_iff_ne.2 (h.ne ht (by omega) (by omega)))
  rcases hN b hb with rfl | rfl
  · simp at hp
  · rfl

lemma headD_nb (hnb : NbOK c C nb) (h : IsoN c C m adj g) (hcard : C.card = m) {a v : ℕ} (ha : a < m)
    (hN : ∀ b ∈ Nset adj m a, b = v) (hv : v ∈ Nset adj m a) (d : Fin n) : (nb (g a)).headD d = g v := by
  have hmem := (mem_nb hnb h hcard ha (g v)).2 ⟨v, hv, rfl⟩
  rcases hl : nb (g a) with _ | ⟨x, xs⟩
  · rw [hl] at hmem; simp at hmem
  · have hx : x ∈ nb (g a) := by rw [hl]; simp
    obtain ⟨b, hb, rfl⟩ := (mem_nb hnb h hcard ha x).1 hx
    rw [List.headD_cons, hN b hb]

lemma map_range_succ (g : ℕ → Fin n) (K : ℕ) :
    (List.range K).map g ++ [g K] = (List.range (K + 1)).map g := by
  rw [List.range_succ, List.map_append]; rfl

/-! ### The path `A_m` -/

theorem walkA_eq (hnb : NbOK c C nb) (hcard : C.card = m) {Cl : List (Fin n)} (hCl : ∀ l, l ∈ Cl ↔ l ∈ C)
    (hlen : Cl.length = m) (hm : 2 ≤ m) (h : IsoN c C m adjA g) (d₀ : Fin n) :
    ∃ g', IsoN c C m adjA g' ∧ walkA Cl nb d₀ = (List.range m).map g' := by
  have hN0 : Nset adjA m 0 = {1} := by ext b; simp only [mem_Nset, mem_singleton, adjA]; omega
  obtain ⟨x, hx, hxp⟩ : ∃ x, Cl.find? (fun l => decide ((nb l).length ≤ 1)) = some x ∧ (nb x).length ≤ 1 := by
    rcases hf : Cl.find? (fun l => decide ((nb l).length ≤ 1)) with _ | x
    · rw [List.find?_eq_none] at hf
      exfalso; refine hf (g 0) ((hCl _).2 (h.1 0 (by omega))) ?_
      rw [decide_eq_true_iff, nb_length hnb h hcard (by omega), hN0]; simp
    · have := List.find?_some hf
      exact ⟨x, rfl, of_decide_eq_true this⟩
  have hxC : x ∈ C := (hCl x).1 (List.mem_of_find?_eq_some hx)
  obtain ⟨a, ha, rfl⟩ := h.surj hcard x hxC
  rw [nb_length hnb h hcard ha] at hxp
  have ha' : a = 0 ∨ a = m - 1 := by
    by_contra hne
    have : 1 < (Nset adjA m a).card := Finset.one_lt_card.2 ⟨a - 1,
      mem_Nset.2 ⟨by omega, by omega, by unfold adjA; omega⟩, a + 1,
      mem_Nset.2 ⟨by omega, by omega, by unfold adjA; omega⟩, by omega⟩
    omega
  obtain ⟨g', hg', hg0⟩ : ∃ g', IsoN c C m adjA g' ∧ g' 0 = g a := by
    rcases ha' with rfl | rfl
    · exact ⟨g, h, rfl⟩
    · refine ⟨g ∘ revN m, h.comp (fun t ht => by unfold revN; omega)
        (fun a ha b hb e => by unfold revN at e; omega) (fun a ha b hb => by unfold revN adjA; omega), ?_⟩
      simp [revN]
  refine ⟨g', hg', ?_⟩
  unfold walkA
  simp only [hx, Option.getD_some, hlen]
  rw [← hg0]
  refine pathW_eq nb m g' (g' 0) (fun h1 => ?_) (fun t ht => ?_)
  · refine find?_nb hnb hg' hcard (by omega) (fun b hb _ => ?_)
      (mem_Nset.2 ⟨h1, by omega, by unfold adjA; omega⟩) (bne_iff_ne.2 (hg'.ne h1 (by omega) (by omega)))
    rw [hN0] at hb; exact mem_singleton.1 hb
  · exact step_nb hnb hg' hcard ht (fun b hb => by
      obtain ⟨-, -, hj⟩ := mem_Nset.1 hb; unfold adjA at hj; omega) (by unfold adjA; omega)

/-! ### The fork `D_m` -/

theorem walkD_eq (hnb : NbOK c C nb) (hcard : C.card = m) {Cl : List (Fin n)} (hCl : ∀ l, l ∈ Cl ↔ l ∈ C)
    (hlen : Cl.length = m) (hm : 5 ≤ m) (h : IsoN c C m (adjDm m) g) (d₀ : Fin n) :
    ∃ g', IsoN c C m (adjDm m) g' ∧ walkD Cl nb d₀ = (List.range m).map g' := by
  have hN0 : Nset (adjDm m) m 0 = {1} := by
    ext b; simp only [mem_Nset, mem_singleton, adjDm, FPSTData.adjD]; omega
  have hN1 : Nset (adjDm m) m 1 = {0, 2} := by
    ext b; simp only [mem_Nset, mem_insert, mem_singleton, adjDm, FPSTData.adjD]; omega
  have hNb : Nset (adjDm m) m (m - 3) = {m - 4, m - 2, m - 1} := by
    ext b; simp only [mem_Nset, mem_insert, mem_singleton, adjDm, FPSTData.adjD]; omega
  have hNl : ∀ a, a = m - 2 ∨ a = m - 1 → Nset (adjDm m) m a = {m - 3} := by
    intro a ha; ext b; simp only [mem_Nset, mem_singleton, adjDm, FPSTData.adjD]; omega
  have hNi : ∀ t, t + 1 ≤ m - 4 → ∀ b ∈ Nset (adjDm m) m (t + 1), b = t ∨ b = t + 2 := by
    intro t ht b hb; obtain ⟨-, -, hj⟩ := mem_Nset.1 hb; unfold adjDm FPSTData.adjD at hj; omega
  -- the start is the far leaf `g 0`
  set P : Fin n → Bool := fun l => decide ((nb l).length = 1) && decide (((nb l).headD d₀ |> nb).length = 2)
    with hP
  have hP0 : P (g 0) = true := by
    simp only [hP, Bool.and_eq_true, decide_eq_true_eq]
    rw [nb_length hnb h hcard (by omega), hN0, headD_nb hnb h hcard (by omega) (v := 1)
      (fun b hb => by rw [hN0] at hb; exact mem_singleton.1 hb) (by rw [hN0]; simp),
      nb_length hnb h hcard (by omega), hN1]
    simp
  have hPa : ∀ a < m, P (g a) = true → a = 0 := by
    intro a ha hPa
    simp only [hP, Bool.and_eq_true, decide_eq_true_eq] at hPa
    obtain ⟨h1, h2⟩ := hPa
    rw [nb_length hnb h hcard ha] at h1
    by_contra ha0
    by_cases hint : a ≤ m - 3
    · have : 1 < (Nset (adjDm m) m a).card := Finset.one_lt_card.2 ⟨a - 1,
        mem_Nset.2 ⟨by omega, by omega, by unfold adjDm FPSTData.adjD; omega⟩, a + 1,
        mem_Nset.2 ⟨by omega, by omega, by unfold adjDm FPSTData.adjD; omega⟩, by omega⟩
      omega
    · have hl := hNl a (by omega)
      rw [headD_nb hnb h hcard ha (v := m - 3) (fun b hb => by rw [hl] at hb; exact mem_singleton.1 hb)
        (by rw [hl]; simp), nb_length hnb h hcard (by omega), hNb] at h2
      rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)] at h2
      omega
  have hs : Cl.find? P = some (g 0) := by
    rcases hf : Cl.find? P with _ | x
    · rw [List.find?_eq_none] at hf
      exact absurd hP0 (hf (g 0) ((hCl _).2 (h.1 0 (by omega))))
    · obtain ⟨a, ha, rfl⟩ := h.surj hcard x ((hCl x).1 (List.mem_of_find?_eq_some hf))
      have := List.find?_some hf
      rw [hPa a ha this]
  -- the branch: the walk turns to one of the short leaves
  obtain ⟨w, hw, hpw, hfw⟩ := find?_nb_some hnb h hcard (a := m - 3) (v := m - 2)
    (p := fun x => x != g (m - 4)) (by omega) (by rw [hNb]; simp)
    (bne_iff_ne.2 (h.ne (by omega) (by omega) (by omega)))
  have hw' : w = m - 2 ∨ w = m - 1 := by
    rw [hNb] at hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · simp at hpw
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨g', hg', hag, hgw⟩ : ∃ g', IsoN c C m (adjDm m) g' ∧ (∀ t ≤ m - 3, g' t = g t) ∧ g' (m - 2) = g w := by
    rcases hw' with rfl | rfl
    · exact ⟨g, h, fun _ _ => rfl, rfl⟩
    · refine ⟨g ∘ swapEnd m, h.comp (fun t ht => by unfold swapEnd; split_ifs <;> omega)
        (fun a ha b hb e => by unfold swapEnd at e; split_ifs at e <;> omega)
        (fun a ha b hb => by unfold swapEnd adjDm FPSTData.adjD; split_ifs <;> omega),
        fun t ht => ?_, ?_⟩
      · simp only [Function.comp_apply, swapEnd]; rw [if_neg (by omega), if_neg (by omega)]
      · show g (swapEnd m (m - 2)) = g (m - 1)
        unfold swapEnd; rw [if_pos rfl]
  have hpath : pathW nb (m - 1) (g 0) (g 0) = (List.range (m - 1)).map g' := by
    rw [← hag 0 (by omega)]
    refine pathW_eq nb (m - 1) g' (g' 0) (fun h1 => ?_) (fun t ht => ?_)
    · refine find?_nb hnb hg' hcard (by omega) (fun b hb _ => ?_)
        (by rw [hN0]; simp) (bne_iff_ne.2 (hg'.ne (by omega) (by omega) (by omega)))
      rw [hN0] at hb; exact mem_singleton.1 hb
    · by_cases ht' : t + 1 ≤ m - 4
      · exact step_nb hnb hg' hcard (by omega) (hNi t ht') (by unfold adjDm FPSTData.adjD; omega)
      · obtain rfl : t = m - 4 := by omega
        rw [show m - 4 + 1 = m - 3 by omega, show m - 4 + 2 = m - 2 by omega, hag _ le_rfl,
          hag _ (by omega), hgw]
        exact hfw
  refine ⟨g', hg', ?_⟩
  unfold walkD finishFork
  simp only [← hP, hs, Option.getD_some, hlen, hpath]
  rw [getD_map_range (by omega), getD_map_range (by omega), getD_map_range (by omega)]
  have hlast : (nb (g' (m - 3))).find? (fun x => x != g' (m - 4) && x != g' (m - 2)) = some (g' (m - 1)) := by
    refine find?_nb hnb hg' hcard (by omega) (fun b hb hp => ?_) (by rw [hNb]; simp) ?_
    · rw [hNb] at hb
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · simp at hp
      · simp at hp
      · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne]
      exact ⟨hg'.ne (by omega) (by omega) (by omega), hg'.ne (by omega) (by omega) (by omega)⟩
  rw [hlast, Option.getD_some, map_range_succ, show m - 1 + 1 = m by omega]

end QuiverMutation.SimpleDesc.EvictSort5
