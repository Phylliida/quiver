import QuiverMutation.DyadicDecide.WindingCyc

/-!
# Tree paths (`tree_path`) and fundamental cycles (DYAD3)

For a rooted tree given by `par` with `depth v = depth p + 1` when `par v = some p` (unique root of depth `0`),
`treePath par depth a b` (`a ≠ b`) is a nodup list from `a` to `b` whose consecutive entries are tree pairs
(`treePath_spec`). Invariants of `treePathLoop` (reversed ancestor chains `ra = x :: …`, `rb = y :: …`):
`ra.tail` is at depth `≥ depth y`, `rb.tail` at depth `> depth x`, and the chains meet only in equal heads.
-/

namespace QuiverMutation.Dyadic.Wind

variable {n : ℕ} (par : Fin n → Option (Fin n)) (depth : Fin n → ℕ)

/-- Ancestor chain: each entry is the parent of the next. -/
def AC (l : List (Fin n)) : Prop := l.IsChain (fun a b => par b = some a)

/-- The loop invariant. -/
structure TInv (a b : Fin n) (ra rb : List (Fin n)) : Prop where
  acA : AC par ra
  acB : AC par rb
  lastA : ra.getLast? = some a
  lastB : rb.getLast? = some b
  jA : ∀ x y, ra.head? = some x → rb.head? = some y → ∀ z ∈ ra.tail, depth y ≤ depth z
  jB : ∀ x y, ra.head? = some x → rb.head? = some y → ∀ z ∈ rb.tail, depth x < depth z
  meet : ∀ x y, ra.head? = some x → rb.head? = some y → ∀ z ∈ ra, z ∈ rb → z = x ∧ z = y

variable {par depth}

variable (hpar : ∀ v p, par v = some p → depth v = depth p + 1)
include hpar

lemma AC.pairwise {l : List (Fin n)} (h : AC par l) : l.Pairwise (fun u w => depth u < depth w) := by
  have : l.IsChain (fun u w => depth u < depth w) := h.imp fun u w e => by rw [hpar w u e]; omega
  exact List.isChain_iff_pairwise.1 this

lemma AC.nodup {l : List (Fin n)} (h : AC par l) : l.Nodup :=
  (h.pairwise hpar).imp fun h e => by subst e; exact lt_irrefl _ h

omit hpar in
lemma AC.cons {x x' : Fin n} {l : List (Fin n)} (h : AC par (x :: l)) (e : par x = some x') :
    AC par (x' :: x :: l) := List.IsChain.cons_cons e h

variable (hroot : ∀ u v, par u = none → par v = none → u = v) (hd0 : ∀ v, par v = none → depth v = 0)
include hroot hd0

lemma tinv_step {a b x y : Fin n} {ra rb : List (Fin n)} (h : TInv par depth a b (x :: ra) (y :: rb))
    (hxy : x ≠ y) :
    (depth y ≤ depth x → ∃ x', par x = some x' ∧ TInv par depth a b (x' :: x :: ra) (y :: rb)) ∧
    (¬ depth y ≤ depth x → ∃ y', par y = some y' ∧ TInv par depth a b (x :: ra) (y' :: y :: rb)) := by
  have hK := h.meet x y rfl rfl
  have hJA := h.jA x y rfl rfl
  have hJB := h.jB x y rfl rfl
  constructor
  · intro hle
    obtain ⟨x', hx'⟩ : ∃ x', par x = some x' := by
      cases hpx : par x with
      | some x' => exact ⟨x', rfl⟩
      | none =>
        exfalso
        have h0 := hd0 x hpx
        have hpy : par y = none := by
          cases hpy : par y with
          | none => rfl
          | some y' => have := hpar y y' hpy; omega
        exact hxy (hroot x y hpx hpy)
    have hdx := hpar x x' hx'
    refine ⟨x', hx', ⟨h.acA.cons hx', h.acB, ?_, h.lastB, ?_, ?_, ?_⟩⟩
    · have := h.lastA; simp only [List.getLast?_cons] at this ⊢; exact this
    · rintro _ _ ⟨⟩ hy' z hz
      simp only [List.head?_cons, Option.some.injEq] at hy'; subst hy'
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hle
      · exact hJA z hz
    · rintro _ _ ⟨⟩ hy' z hz
      simp only [List.head?_cons, Option.some.injEq] at hy'; subst hy'
      have := hJB z hz; omega
    · rintro _ _ ⟨⟩ hy' z hz hzb
      simp only [List.head?_cons, Option.some.injEq] at hy'; subst hy'
      rcases List.mem_cons.1 hz with rfl | hz
      · rcases List.mem_cons.1 hzb with rfl | hzb
        · exact ⟨rfl, rfl⟩
        · have := hJB _ hzb; omega
      · exact absurd ((hK z hz hzb).1.symm.trans (hK z hz hzb).2) hxy
  · intro hlt
    push Not at hlt
    obtain ⟨y', hy'⟩ : ∃ y', par y = some y' := by
      cases hpy : par y with
      | some y' => exact ⟨y', rfl⟩
      | none => have := hd0 y hpy; omega
    have hdy := hpar y y' hy'
    refine ⟨y', hy', ⟨h.acA, h.acB.cons hy', h.lastA, ?_, ?_, ?_, ?_⟩⟩
    · have := h.lastB; simp only [List.getLast?_cons] at this ⊢; exact this
    · rintro _ _ hx'' ⟨⟩ z hz
      simp only [List.head?_cons, Option.some.injEq] at hx''; subst hx''
      have := hJA z hz; omega
    · rintro _ _ hx'' ⟨⟩ z hz
      simp only [List.head?_cons, Option.some.injEq] at hx''; subst hx''
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hlt
      · exact hJB z hz
    · rintro _ _ hx'' ⟨⟩ z hz hzb
      simp only [List.head?_cons, Option.some.injEq] at hx''; subst hx''
      rcases List.mem_cons.1 hzb with rfl | hzb
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨rfl, rfl⟩
        · have := hJA _ hz; omega
      · exact absurd ((hK z hz hzb).1.symm.trans (hK z hz hzb).2) hxy

lemma tinv_len {a b x y : Fin n} {ra rb : List (Fin n)} (h : TInv par depth a b (x :: ra) (y :: rb))
    (hxy : x ≠ y) : (x :: ra).length + (y :: rb).length ≤ n := by
  have hnd : ((x :: ra) ++ (y :: rb)).Nodup := List.nodup_append.2 ⟨h.acA.nodup hpar, h.acB.nodup hpar,
    fun z hz z' hz' e => by subst e; exact hxy ((h.meet x y rfl rfl z hz hz').1.symm.trans
      (h.meet x y rfl rfl z hz hz').2)⟩
  have := hnd.length_le_card
  simp only [Fintype.card_fin, List.length_append] at this
  exact this

lemma treePathLoop_spec {a b : Fin n} : ∀ (f : ℕ) (ra rb : List (Fin n)), ra ≠ [] → rb ≠ [] →
    TInv par depth a b ra rb → n + 1 ≤ f + ra.length + rb.length →
    TInv par depth a b (treePathLoop par depth f ra rb).1 (treePathLoop par depth f ra rb).2 ∧
      (treePathLoop par depth f ra rb).1 ≠ [] ∧
      (treePathLoop par depth f ra rb).1.head? = (treePathLoop par depth f ra rb).2.head?
  | f, x :: ra, y :: rb, _, _, h, hf => by
    by_cases hxy : x = y
    · subst hxy; cases f <;> simp [treePathLoop, h]
    cases f with
    | zero =>
      have := tinv_len hpar hroot hd0 h hxy; simp at hf this; omega
    | succ f =>
      obtain ⟨h1, h2⟩ := tinv_step hpar hroot hd0 h hxy
      simp only [treePathLoop, if_neg hxy]
      split_ifs with hle
      · obtain ⟨x', hx', h'⟩ := h1 hle
        rw [hx', Option.getD_some]
        exact treePathLoop_spec f _ _ (by simp) (by simp) h' (by simp at hf ⊢; omega)
      · obtain ⟨y', hy', h'⟩ := h2 hle
        rw [hy', Option.getD_some]
        exact treePathLoop_spec f _ _ (by simp) (by simp) h' (by simp at hf ⊢; omega)

/-- **`tree_path`**: a nodup list from `a` to `b` along tree pairs. -/
theorem treePath_spec {a b : Fin n} (hab : a ≠ b) :
    (treePath par depth a b).Nodup ∧ (treePath par depth a b).head? = some a ∧
      (treePath par depth a b).getLast? = some b ∧
      (treePath par depth a b).IsChain (fun u w => par u = some w ∨ par w = some u) := by
  have h0 : TInv par depth a b [a] [b] := ⟨List.isChain_singleton _, List.isChain_singleton _, rfl, rfl,
    by simp, by simp, by
      rintro _ _ ⟨⟩ ⟨⟩ z hz hz'
      simp only [List.mem_singleton] at hz hz'
      exact absurd (hz.symm.trans hz') hab⟩
  obtain ⟨h, hne, hhead⟩ := treePathLoop_spec hpar hroot hd0 (2 * n) [a] [b] (by simp) (by simp) h0
    (by simp; omega)
  have key : treePath par depth a b = (treePathLoop par depth (2 * n) [a] [b]).1.reverse ++
      (treePathLoop par depth (2 * n) [a] [b]).2.tail := rfl
  rw [key]
  generalize treePathLoop par depth (2 * n) [a] [b] = R at h hne hhead ⊢
  obtain ⟨ra, rb⟩ := R
  obtain ⟨x, ra', hra⟩ := List.exists_cons_of_ne_nil hne
  have hrb : rb ≠ [] := by intro e; have := h.lastB; rw [e] at this; simp at this
  obtain ⟨y, rb', hrb'⟩ := List.exists_cons_of_ne_nil hrb
  rw [hra, hrb'] at hhead
  simp only [List.head?_cons, Option.some.injEq] at hhead
  subst hhead
  rw [hra, hrb'] at h ⊢
  simp only [List.tail_cons]
  have hndA := h.acA.nodup hpar
  have hndB := h.acB.nodup hpar
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine List.nodup_append.2 ⟨List.nodup_reverse.2 hndA, (List.nodup_cons.1 hndB).2, fun z hz z' hz' e => ?_⟩
    subst e
    have := (h.meet x x rfl rfl z (List.mem_reverse.1 hz) (List.mem_cons_of_mem _ hz')).2
    subst this
    exact (List.nodup_cons.1 hndB).1 hz'
  · have := h.lastA
    rw [List.head?_append, List.head?_reverse, this]; rfl
  · cases rb' with
    | nil =>
      have := h.lastB; simp only [List.getLast?_singleton, Option.some.injEq] at this; subst this
      simp
    | cons z rb'' =>
      have := h.lastB
      rw [List.getLast?_append, List.getLast?_cons] at *
      simp only [List.getLast?_cons] at this
      simpa using this
  · rw [List.isChain_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.isChain_reverse]; exact h.acA.imp fun u w e => Or.inl e
    · exact (List.isChain_cons.1 h.acB).2.imp fun u w e => Or.inr e
    · intro u hu w hw
      rw [List.getLast?_reverse, List.head?_cons, Option.mem_some_iff] at hu
      subst hu
      cases rb' with
      | nil => simp at hw
      | cons z rb'' =>
        simp only [List.head?_cons, Option.mem_some_iff] at hw
        subst hw
        exact Or.inr ((List.isChain_cons.1 h.acB).1 _ rfl)

end QuiverMutation.Dyadic.Wind
