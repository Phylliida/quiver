import QuiverMutation.SimpleDesc.EvictSort5Model

/-!
# LEVICT step 5, identification: generic tools (`LEVICT-PROOF.md` §6 "Types")

A block `C` (`m = |C|` nodes) is *labelled by a standard graph* `adj` on `{0, …, m−1}` through `g : ℕ → Fin n`
(`IsoN`): `g` maps `{0, …, m−1}` into `C` and `G (g a) (g b) = stdG adj a b` (`2` on the diagonal, `−1` on edges,
`0` otherwise). Then:
* `g` is injective on `{0, …, m−1}` and onto `C` (`IsoN.inj`, `IsoN.surj`), the neighbour lists of the block are
  the images of the standard neighbourhoods (`mem_nb`, `nb_length`);
* automorphisms of the standard graph give new labellings (`IsoN.comp`);
* the walk `pathW` follows a labelled path (`pathW_eq`), using `find?_eq_of`;
* `vchk_model`: the candidate built from the list `(range m).map g` passes the identification check `VChk` of
  any model whose Gram matrix is `stdG adj` through its index map.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed

variable {n : ℕ}

/-! ### Standard Gram matrices and labellings -/

open Classical in
/-- The Gram matrix of a (symmetric) graph `adj` on `ℕ`: `2` on the diagonal, `−1` on edges, else `0`. -/
noncomputable def stdG (adj : ℕ → ℕ → Prop) (a b : ℕ) : ℤ := if a = b then 2 else if adj a b then -1 else 0

lemma stdG_self (adj : ℕ → ℕ → Prop) (a : ℕ) : stdG adj a a = 2 := by simp [stdG]

lemma stdG_adj {adj : ℕ → ℕ → Prop} {a b : ℕ} (hab : a ≠ b) (h : adj a b) : stdG adj a b = -1 := by
  simp [stdG, hab, h]

lemma stdG_not {adj : ℕ → ℕ → Prop} {a b : ℕ} (hab : a ≠ b) (h : ¬ adj a b) : stdG adj a b = 0 := by
  simp [stdG, hab, h]

/-- `g` labels the block `C` by the standard graph `adj` on `{0, …, m−1}`. -/
def IsoN (c : Ctx n) (C : Finset (Fin n)) (m : ℕ) (adj : ℕ → ℕ → Prop) (g : ℕ → Fin n) : Prop :=
  (∀ a < m, g a ∈ C) ∧ ∀ a < m, ∀ b < m, c.G (g a) (g b) = stdG adj a b

variable {c : Ctx n} {C : Finset (Fin n)} {m : ℕ} {adj : ℕ → ℕ → Prop} {g : ℕ → Fin n}

lemma IsoN.inj (h : IsoN c C m adj g) {a b : ℕ} (ha : a < m) (hb : b < m) (e : g a = g b) : a = b := by
  by_contra hab
  have h1 := h.2 a ha b hb
  have h2 := h.2 b hb b hb
  rw [e, h2, stdG_self] at h1
  unfold stdG at h1
  split_ifs at h1 <;> omega

lemma IsoN.ne (h : IsoN c C m adj g) {a b : ℕ} (ha : a < m) (hb : b < m) (hab : a ≠ b) : g a ≠ g b :=
  fun e => hab (h.inj ha hb e)

lemma IsoN.surj (h : IsoN c C m adj g) (hcard : C.card = m) : ∀ l ∈ C, ∃ a < m, g a = l := by
  have himg : (range m).image g = C := by
    refine eq_of_subset_of_card_le (fun l hl => ?_) ?_
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hl; exact h.1 a (mem_range.1 ha)
    · rw [card_image_of_injOn (fun a ha b hb e => h.inj (mem_range.1 ha) (mem_range.1 hb) e), card_range,
        hcard]
  intro l hl
  rw [← himg] at hl
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hl
  exact ⟨a, mem_range.1 ha, rfl⟩

/-- Automorphisms of the standard graph give new labellings. -/
lemma IsoN.comp (h : IsoN c C m adj g) {ρ : ℕ → ℕ} (hρ : ∀ t < m, ρ t < m)
    (hinj : ∀ a < m, ∀ b < m, ρ a = ρ b → a = b) (hadj : ∀ a < m, ∀ b < m, (adj (ρ a) (ρ b) ↔ adj a b)) :
    IsoN c C m adj (g ∘ ρ) := by
  refine ⟨fun a ha => h.1 _ (hρ a ha), fun a ha b hb => ?_⟩
  simp only [Function.comp_apply]
  rw [h.2 _ (hρ a ha) _ (hρ b hb)]
  by_cases hab : a = b
  · subst hab; rw [stdG_self, stdG_self]
  · have hab' : ρ a ≠ ρ b := fun e => hab (hinj a ha b hb e)
    by_cases hj : adj a b
    · rw [stdG_adj hab hj, stdG_adj hab' ((hadj a ha b hb).2 hj)]
    · rw [stdG_not hab hj, stdG_not hab' (fun e => hj ((hadj a ha b hb).1 e))]

/-! ### Neighbour lists through a labelling -/

open Classical in
/-- The standard neighbourhood of `a`. -/
noncomputable def Nset (adj : ℕ → ℕ → Prop) (m a : ℕ) : Finset ℕ := (range m).filter fun b => b ≠ a ∧ adj a b

lemma mem_Nset {a b : ℕ} : b ∈ Nset adj m a ↔ b < m ∧ b ≠ a ∧ adj a b := by
  simp [Nset]

variable {nb : Fin n → List (Fin n)}

lemma mem_nb (hnb : NbOK c C nb) (h : IsoN c C m adj g) (hcard : C.card = m) {a : ℕ} (ha : a < m)
    (l : Fin n) : l ∈ nb (g a) ↔ ∃ b ∈ Nset adj m a, g b = l := by
  rw [hnb.1 _ (h.1 a ha)]
  constructor
  · rintro ⟨hlC, hne, hG⟩
    obtain ⟨b, hb, rfl⟩ := h.surj hcard l hlC
    have hba : b ≠ a := fun e => hne (by rw [e])
    refine ⟨b, mem_Nset.2 ⟨hb, hba, ?_⟩, rfl⟩
    by_contra hj
    rw [h.2 a ha b hb, stdG_not (Ne.symm hba) hj] at hG
    exact hG rfl
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨hbm, hba, hj⟩ := mem_Nset.1 hb
    refine ⟨h.1 b hbm, h.ne hbm ha hba, ?_⟩
    rw [h.2 a ha b hbm, stdG_adj (Ne.symm hba) hj]
    decide

lemma nb_length (hnb : NbOK c C nb) (h : IsoN c C m adj g) (hcard : C.card = m) {a : ℕ} (ha : a < m) :
    (nb (g a)).length = (Nset adj m a).card := by
  rw [← List.toFinset_card_of_nodup (hnb.2 _ (h.1 a ha))]
  have : (nb (g a)).toFinset = (Nset adj m a).image g := by
    ext l; rw [List.mem_toFinset, mem_nb hnb h hcard ha, mem_image]
  rw [this, card_image_of_injOn (fun x hx y hy e => h.inj (mem_Nset.1 hx).1 (mem_Nset.1 hy).1 e)]

/-! ### Walks -/

lemma find?_eq_of {α : Type*} {p : α → Bool} {l : List α} {v : α} (hu : ∀ x ∈ l, p x = true → x = v)
    (hv : v ∈ l) (hp : p v = true) : l.find? p = some v := by
  rcases hf : l.find? p with _ | w
  · rw [List.find?_eq_none] at hf; exact absurd hp (hf v hv)
  · rw [hu w (List.mem_of_find?_eq_some hf) (List.find?_some hf)]

/-- **The walk follows a labelled path**: if every step's `find?` returns the next label, the walk lists the
labels in order. -/
lemma pathW_eq (nb : Fin n → List (Fin n)) : ∀ (K : ℕ) (f : ℕ → Fin n) (p : Fin n),
    (1 < K → (nb (f 0)).find? (fun x => x != p) = some (f 1)) →
    (∀ t, t + 2 < K → (nb (f (t + 1))).find? (fun x => x != f t) = some (f (t + 2))) →
    pathW nb K p (f 0) = (List.range K).map f
  | 0, _, _, _, _ => rfl
  | 1, f, p, _, _ => by
    simp only [pathW, List.range_one, List.map_cons, List.map_nil]
    split <;> rfl
  | K + 2, f, p, h0, hs => by
    rw [show pathW nb (K + 1 + 1) p (f 0) = f 0 :: (match (nb (f 0)).find? (fun x => x != p) with
        | none => [] | some nx => pathW nb (K + 1) (f 0) nx) from rfl, h0 (by omega)]
    have ih : pathW nb (K + 1) (f 0) (f 1) = (List.range (K + 1)).map (fun t => f (t + 1)) :=
      pathW_eq nb (K + 1) (fun t => f (t + 1)) (f 0) (fun _ => hs 0 (by omega))
        (fun t ht => hs (t + 1) (by omega))
    show f 0 :: pathW nb (K + 1) (f 0) (f 1) = _
    rw [ih, List.range_succ_eq_map (n := K + 1), List.map_cons, List.map_map]
    rfl

/-! ### The check through a labelling -/

section Check

variable {J : Type} [Fintype J] [DecidableEq J]

/-- **A labelled bijection passes the check.** -/
lemma vchk_of_bij {Gm : Matrix J J ℤ} {mnb : J → List J} {π : J → Fin n} {pos : Fin n → Option J}
    (hnb : NbOK c C nb) (hm : MnbOK Gm mnb) (hcard : Fintype.card J = C.card) (hinj : Function.Injective π)
    (hC : ∀ i, π i ∈ C) (hG : ∀ i j, c.G (π i) (π j) = Gm i j) (hpos : ∀ i, pos (π i) = some i) :
    VChk c C nb Gm mnb π pos := by
  have hsurj : ∀ l ∈ C, ∃ i, π i = l := by
    have himg : univ.image π = C := by
      refine eq_of_subset_of_card_le (fun l hl => ?_) ?_
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hl; exact hC i
      · rw [card_image_of_injective _ hinj, card_univ, hcard]
    intro l hl
    rw [← himg] at hl
    obtain ⟨i, -, hi⟩ := mem_image.1 hl
    exact ⟨i, hi⟩
  have hmem : ∀ i l, l ∈ nb (π i) ↔ ∃ j, j ∈ mnb i ∧ π j = l := by
    intro i l
    rw [hnb.1 _ (hC i)]
    constructor
    · rintro ⟨hlC, hne, hGl⟩
      obtain ⟨j, rfl⟩ := hsurj l hlC
      refine ⟨j, (hm.1 i j).2 ⟨fun e => hne (by rw [e]), ?_⟩, rfl⟩
      rw [← hG]; exact hGl
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨hji, hGm⟩ := (hm.1 i j).1 hj
      exact ⟨hC j, fun e => hji (hinj e), by rw [hG]; exact hGm⟩
  refine ⟨hcard, fun i => ⟨hpos i, hC i, hG i i, ?_, fun l hl j hj => ?_⟩⟩
  · rw [← List.toFinset_card_of_nodup (hnb.2 _ (hC i)), ← List.toFinset_card_of_nodup (hm.2 i)]
    have : (nb (π i)).toFinset = (mnb i).toFinset.image π := by
      ext l; rw [List.mem_toFinset, hmem, mem_image]; simp only [List.mem_toFinset]
    rw [this, card_image_of_injective _ hinj]
  · obtain ⟨j', hj', rfl⟩ := (hmem i l).1 hl
    rw [hpos j'] at hj
    have e := Option.some.inj hj
    subst e
    exact ⟨rfl, hj', hG i _⟩

lemma getD_map_range {f : ℕ → Fin n} {m t : ℕ} (ht : t < m) (d : Fin n) :
    ((List.range m).map f).getD t d = f t := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]
  rfl

lemma idxOf?_map_range (h : IsoN c C m adj g) {t : ℕ} (ht : t < m) :
    ((List.range m).map g).idxOf? (g t) = some t := by
  rw [List.idxOf?_eq_some_iff]
  refine ⟨by simpa using ht, by simp, fun s hs => ?_⟩
  simp only [List.getElem_map, List.getElem_range]
  exact h.ne (by omega) ht (by omega)

/-- **The candidate of a labelled list passes the check** of every model with Gram matrix `stdG adj` through its
index map `idx` (with partial inverse `unidx`). -/
lemma vchk_model {Gm : Matrix J J ℤ} {mnb : J → List J} (hnb : NbOK c C nb) (hm : MnbOK Gm mnb)
    (hcard : C.card = m) (hJ : Fintype.card J = m) (h : IsoN c C m adj g) {idx : J → ℕ}
    {unidx : ℕ → Option J} (hidx : ∀ i, idx i < m) (hun : ∀ i, unidx (idx i) = some i)
    (hGm : ∀ i j, Gm i j = stdG adj (idx i) (idx j)) (d₀ : Fin n) :
    VChk c C nb Gm mnb (fun i => ((List.range m).map g).getD (idx i) d₀)
      (fun l => (((List.range m).map g).idxOf? l).bind unidx) := by
  have hπ : ∀ i, ((List.range m).map g).getD (idx i) d₀ = g (idx i) := fun i => getD_map_range (hidx i) d₀
  refine vchk_of_bij hnb hm (by rw [hJ, hcard]) (fun i j e => ?_) (fun i => ?_) (fun i j => ?_) (fun i => ?_)
  · simp only [hπ] at e
    have := h.inj (hidx i) (hidx j) e
    have h2 := hun j
    rw [← this, hun i] at h2
    exact Option.some.inj h2
  · simp only [hπ]; exact h.1 _ (hidx i)
  · simp only [hπ]; rw [h.2 _ (hidx i) _ (hidx j), hGm]
  · simp only [hπ]; rw [idxOf?_map_range h (hidx i), Option.bind_some, hun]

end Check

/-- A passing candidate makes `tryModelC` return a total. -/
lemma tryModelC_ne_none {J : Type} [Fintype J] [DecidableEq J] {C : Finset (Fin n)} {Gm : Matrix J J ℤ}
    {mnb : J → List J} {idx : J → ℕ} {unidx : ℕ → Option J} {L : List (Fin n)} {d₀ : Fin n}
    {ok : (J → Fin n) → Prop} [DecidablePred ok] {totC : (J → ℤ) → Costed (J → ℤ)} {pv : Vec n}
    (hv : VChk c C nb Gm mnb (fun i => L.getD (idx i) d₀) (fun l => (L.idxOf? l).bind unidx))
    (hok : ok fun i => L.getD (idx i) d₀) :
    (tryModelC c C nb Gm mnb idx unidx L d₀ ok totC pv).val ≠ none := by
  unfold tryModelC
  simp only [val_bind]
  rw [if_pos ⟨hv, hok⟩]
  simp [val_bind, val_pure]

end QuiverMutation.SimpleDesc.EvictSort5
