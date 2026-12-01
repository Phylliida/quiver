import QuiverMutation.LinN.RootConfig

/-!
# Theorem N, Lemma 2.1 (part 3): connected positive definite sets of size `≥ 9` are of type A or D

`docs/lean-ug/LINN-BLUEPRINT.md` §1, step 4. `U` connected (`Conn`), `|U| ≥ 9`, `A` positive definite. Take a
longest path `p 0, …, p L` in `U` (`exists_longest`). An outside vertex `u` adjacent to `p j` with `j ≤ L − j`
(`main_case`):
* `j = 0`: a longer path; `j ≥ 3`: Ẽ₇; `j = 2`, `L ≥ 7`: Ẽ₈;
* `j = 2`, `L ≤ 6`: a second outside vertex `w` adjacent to `P ∪ {u}` gives Ẽ₆ (at `u`), D̃₄ (at `p 2`), or D̃
  (at another `p i`);
* `j = 1`: a further vertex gives a longer path (at `u`), D̃₄ (at `p 1`) or D̃ (at `p i`).
Hence (`structure_AD`) `U = P` or `U = P ∪ {u}` with `u ~ p 1`.
-/

namespace QuiverMutation.LinN

open UGFinite Finset

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ}

/-! ### Ẽ₆, Ẽ₇, Ẽ₈ -/

lemma inj_of_nodup {m : ℕ} {f : Fin m → ι} (h : (List.ofFn f).Nodup) : Function.Injective f :=
  List.nodup_ofFn.1 h

/-- **Ẽ₆** (arms 2, 2, 2). -/
theorem e6_false (hA : GCM A) (hpd : PosDefZ A) {c a1 a2 b1 b2 d1 d2 : ι}
    (hnd : [c, a1, a2, b1, b2, d1, d2].Nodup) (h1 : A c a1 = -1) (h2 : A a1 a2 = -1) (h3 : A c b1 = -1)
    (h4 : A b1 b2 = -1) (h5 : A c d1 = -1) (h6 : A d1 d2 = -1) : False := by
  refine config_false hA hpd ![c, a1, a2, b1, b2, d1, d2] (inj_of_nodup (by simpa using hnd))
    [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)] ?_ ![3, 2, 1, 2, 1, 2, 1] ?_ 0 (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simpa
  · intro a; fin_cases a <;> decide

/-- **Ẽ₇** (arms 1, 3, 3). -/
theorem e7_false (hA : GCM A) (hpd : PosDefZ A) {c a1 b1 b2 b3 d1 d2 d3 : ι}
    (hnd : [c, a1, b1, b2, b3, d1, d2, d3].Nodup) (h1 : A c a1 = -1) (h2 : A c b1 = -1) (h3 : A b1 b2 = -1)
    (h4 : A b2 b3 = -1) (h5 : A c d1 = -1) (h6 : A d1 d2 = -1) (h7 : A d2 d3 = -1) : False := by
  refine config_false hA hpd ![c, a1, b1, b2, b3, d1, d2, d3] (inj_of_nodup (by simpa using hnd))
    [(0, 1), (0, 2), (2, 3), (3, 4), (0, 5), (5, 6), (6, 7)] ?_ ![4, 2, 3, 2, 1, 3, 2, 1] ?_ 0 (by decide)
    (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simpa
  · intro a; fin_cases a <;> decide

/-- **Ẽ₈** (arms 1, 2, 5). -/
theorem e8_false (hA : GCM A) (hpd : PosDefZ A) {c a1 b1 b2 d1 d2 d3 d4 d5 : ι}
    (hnd : [c, a1, b1, b2, d1, d2, d3, d4, d5].Nodup) (h1 : A c a1 = -1) (h2 : A c b1 = -1)
    (h3 : A b1 b2 = -1) (h4 : A c d1 = -1) (h5 : A d1 d2 = -1) (h6 : A d2 d3 = -1) (h7 : A d3 d4 = -1)
    (h8 : A d4 d5 = -1) : False := by
  refine config_false hA hpd ![c, a1, b1, b2, d1, d2, d3, d4, d5] (inj_of_nodup (by simpa using hnd))
    [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8)] ?_ ![6, 3, 4, 2, 5, 4, 3, 2, 1] ?_ 0
    (by decide) (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simpa
  · intro a; fin_cases a <;> decide

/-! ### Paths inside `U` -/

/-- `p 0, …, p L` is a path inside `U`. -/
structure PathIn (A : Matrix ι ι ℤ) (U : Finset ι) (p : ℕ → ι) (L : ℕ) : Prop where
  path : PathOn A p 0 L
  mem : ∀ k ≤ L, p k ∈ U

/-- The vertex set of the path. -/
def Pset (p : ℕ → ι) (L : ℕ) : Finset ι := (range (L + 1)).image p

lemma mem_Pset {p : ℕ → ι} {L : ℕ} {x : ι} : x ∈ Pset p L ↔ ∃ k ≤ L, p k = x := by
  simp [Pset]

variable {U : Finset ι} {p : ℕ → ι} {L : ℕ}

lemma PathIn.ne (h : PathIn A U p L) {a b : ℕ} (ha : a ≤ L) (hb : b ≤ L) (hab : a ≠ b) : p a ≠ p b :=
  fun e => hab (h.path.inj a b (zero_le _) ha (zero_le _) hb e)

lemma PathIn.adjI (hA : GCM A) (h : PathIn A U p L) {a b : ℕ} (ha : a ≤ L) (hb : b ≤ L)
    (hab : a + 1 = b ∨ b + 1 = a) : A (p a) (p b) = -1 := by
  rcases hab with rfl | rfl
  · exact h.path.adj a (zero_le _) (by omega)
  · rw [hA.symm]; exact h.path.adj b (zero_le _) (by omega)

lemma PathIn.sub (h : PathIn A U p L) {a b : ℕ} (hb : b ≤ L) : PathOn A p a b :=
  ⟨fun x y _ hx _ hy e => h.path.inj x y (zero_le _) (hx.trans hb) (zero_le _) (hy.trans hb) e,
    fun k _ hk => h.path.adj k (zero_le _) (by omega)⟩

lemma PathIn.card_Pset (h : PathIn A U p L) : (Pset p L).card = L + 1 := by
  rw [Pset, card_image_of_injOn, card_range]
  intro a ha b hb hab
  simp only [coe_range, Set.mem_Iio] at ha hb
  exact h.path.inj a b (zero_le _) (by omega) (zero_le _) (by omega) hab

lemma PathIn.Pset_sub (h : PathIn A U p L) : Pset p L ⊆ U := by
  intro x hx; obtain ⟨k, hk, rfl⟩ := mem_Pset.1 hx; exact h.mem k hk

lemma PathIn.le_card (h : PathIn A U p L) : L + 1 ≤ U.card := h.card_Pset ▸ card_le_card h.Pset_sub

/-- A longest path in `U`. -/
structure Longest (A : Matrix ι ι ℤ) (U : Finset ι) (p : ℕ → ι) (L : ℕ) : Prop where
  pin : PathIn A U p L
  max : ∀ (q : ℕ → ι) (L' : ℕ), PathIn A U q L' → L' ≤ L

theorem exists_longest (hU : U.Nonempty) : ∃ p L, Longest A U p L := by
  classical
  obtain ⟨u, hu⟩ := hU
  let P : ℕ → Prop := fun L => ∃ p, PathIn A U p L
  have h0 : P 0 := ⟨fun _ => u, ⟨⟨fun a b _ ha _ hb _ => by omega, fun k _ hk => by omega⟩, fun _ _ => hu⟩⟩
  obtain ⟨p, hp⟩ := Nat.findGreatest_spec (P := P) (zero_le U.card) h0
  exact ⟨p, _, hp, fun q L' hq => Nat.le_findGreatest (by have := hq.le_card; omega) ⟨q, hq⟩⟩

/-- Prepending a vertex. -/
def cons (u : ι) (p : ℕ → ι) : ℕ → ι := fun k => if k = 0 then u else p (k - 1)

lemma PathIn.cons (h : PathIn A U p L) {u : ι} (hu : u ∈ U) (hup : ∀ k ≤ L, p k ≠ u)
    (hadj : A u (p 0) = -1) : PathIn A U (cons u p) (L + 1) := by
  refine ⟨⟨fun a b _ ha _ hb hab => ?_, fun k _ hk => ?_⟩, fun k hk => ?_⟩
  · simp only [LinN.cons] at hab
    split_ifs at hab with h1 h2 h2
    · omega
    · exact absurd hab.symm (hup _ (by omega))
    · exact absurd hab (hup _ (by omega))
    · have := h.path.inj _ _ (zero_le _) (by omega) (zero_le _) (by omega) hab; omega
  · simp only [LinN.cons]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa using hadj
    · rw [if_neg (by omega), if_neg (by omega)]
      have := h.path.adj (k - 1) (zero_le _) (by omega)
      rwa [show k - 1 + 1 = k + 1 - 1 by omega] at this
  · simp only [LinN.cons]; split_ifs
    · exact hu
    · exact h.mem _ (by omega)

/-- Dropping the first vertex. -/
lemma PathIn.tail (h : PathIn A U p L) (hL : 1 ≤ L) : PathIn A U (fun k => p (k + 1)) (L - 1) :=
  ⟨⟨fun a b _ ha _ hb hab => by
      have := h.path.inj _ _ (zero_le _) (by omega) (zero_le _) (by omega) hab; omega,
    fun k _ hk => h.path.adj (k + 1) (zero_le _) (by omega)⟩, fun k hk => h.mem _ (by omega)⟩

/-- Reversal. -/
def rev (p : ℕ → ι) (L : ℕ) : ℕ → ι := fun k => p (L - k)

lemma PathIn.rev (hA : GCM A) (h : PathIn A U p L) : PathIn A U (rev p L) L := by
  refine ⟨⟨fun a b _ ha _ hb hab => ?_, fun k _ hk => ?_⟩, fun k hk => h.mem _ (by omega)⟩
  · have := h.path.inj _ _ (zero_le _) (by omega) (zero_le _) (by omega) hab; omega
  · simp only [LinN.rev]
    have := h.path.adj (L - k - 1) (zero_le _) (by omega)
    rw [show L - k - 1 + 1 = L - k by omega] at this
    rw [show L - (k + 1) = L - k - 1 by omega, hA.symm]; exact this

lemma Longest.rev (hA : GCM A) (h : Longest A U p L) : Longest A U (rev p L) L := ⟨h.pin.rev hA, h.max⟩

lemma Pset_rev : Pset (rev p L) L = Pset p L := by
  ext x; simp only [mem_Pset, LinN.rev]
  exact ⟨fun ⟨k, hk, e⟩ => ⟨L - k, by omega, e⟩, fun ⟨k, hk, e⟩ => ⟨L - k, by omega, by rw [← e]; congr 1; omega⟩⟩

/-- The first vertex of a longest path has no neighbour outside the path. -/
lemma Longest.no_out0 (hA : GCM A) (h : Longest A U p L) {w : ι} (hw : w ∈ U) (hwp : ∀ k ≤ L, p k ≠ w) :
    A (p 0) w ≠ -1 := by
  intro e
  have := h.max _ _ (h.pin.cons hw hwp (by rw [hA.symm]; exact e))
  omega

/-- The last vertex of a longest path has no neighbour outside the path. -/
lemma Longest.no_outL (hA : GCM A) (h : Longest A U p L) {w : ι} (hw : w ∈ U) (hwp : ∀ k ≤ L, p k ≠ w) :
    A (p L) w ≠ -1 := by
  have := (h.rev hA).no_out0 hA hw (fun k hk => hwp (L - k) (by omega))
  simpa [LinN.rev] using this

lemma adj_or_zero (hA : GCM A) (hpd : PosDefZ A) {i j : ι} (hij : i ≠ j) : A i j = 0 ∨ A i j = -1 := by
  have := off_ge hA hpd hij; have := hA.off i j hij; omega

/-! ### The case analysis -/

/-- **The main case**: an outside vertex `u` adjacent to `p j`, `j ≤ L − j`, forces `j = 1` and `U = P ∪ {u}`. -/
theorem main_case (hA : GCM A) (hpd : PosDefZ A) (hconn : Conn A U) (h9 : 9 ≤ U.card)
    (hL : Longest A U p L) {u : ι} (huU : u ∈ U) (hup : ∀ k ≤ L, p k ≠ u) {j : ℕ} (hjL : j ≤ L)
    (hju : A (p j) u = -1) (hj : j ≤ L - j) : j = 1 ∧ U = insert u (Pset p L) := by
  have hP := hL.pin
  have hne : ∀ a b, a ≤ L → b ≤ L → a ≠ b → p a ≠ p b := fun a b ha hb hab => hP.ne ha hb hab
  have hadj : ∀ a b, a ≤ L → b ≤ L → (a + 1 = b ∨ b + 1 = a) → A (p a) (p b) = -1 :=
    fun a b ha hb hab => hP.adjI hA ha hb hab
  have huV : u ∉ Pset p L := fun h => by obtain ⟨k, hk, e⟩ := mem_Pset.1 h; exact hup k hk e
  have hVU : insert u (Pset p L) ⊆ U := insert_subset huU hP.Pset_sub
  have hcardV : (insert u (Pset p L)).card = L + 2 := by rw [card_insert_of_notMem huV, hP.card_Pset]
  -- a second outside vertex, adjacent to `P ∪ {u}`, when `U ≠ P ∪ {u}`
  have second : U ≠ insert u (Pset p L) → ∃ w ∈ U, w ≠ u ∧ (∀ k ≤ L, p k ≠ w) ∧
      (A u w = -1 ∨ ∃ i ≤ L, A (p i) w = -1) := by
    intro hneq
    obtain ⟨x, hx, w, hw, hwV, hxw⟩ := hconn _ hVU ⟨u, mem_insert_self _ _⟩ (Ne.symm hneq)
    have hwu : w ≠ u := fun e => hwV (e ▸ mem_insert_self _ _)
    have hwp : ∀ k ≤ L, p k ≠ w := fun k hk e => hwV (mem_insert_of_mem (mem_Pset.2 ⟨k, hk, e⟩))
    have hxw' : x ≠ w := fun e => hwV (e ▸ hx)
    have hA1 : A x w = -1 := (adj_or_zero hA hpd hxw').resolve_left hxw
    refine ⟨w, hw, hwu, hwp, ?_⟩
    rcases mem_insert.1 hx with rfl | hx
    · exact Or.inl hA1
    · obtain ⟨i, hi, rfl⟩ := mem_Pset.1 hx; exact Or.inr ⟨i, hi, hA1⟩
  rcases Nat.lt_or_ge j 1 with h0 | h1
  · -- `j = 0`
    exact absurd (by rwa [show j = 0 by omega] at hju) (hL.no_out0 hA huU hup)
  rcases Nat.lt_or_ge j 3 with h3 | h3
  swap
  · -- `j ≥ 3`: Ẽ₇
    exfalso
    refine e7_false hA hpd (c := p j) (a1 := u) (b1 := p (j - 1)) (b2 := p (j - 2)) (b3 := p (j - 3))
      (d1 := p (j + 1)) (d2 := p (j + 2)) (d3 := p (j + 3)) ?_ hju (hadj _ _ (by omega) (by omega) (by omega))
      (hadj _ _ (by omega) (by omega) (by omega)) (hadj _ _ (by omega) (by omega) (by omega))
      (hadj _ _ (by omega) (by omega) (by omega)) (hadj _ _ (by omega) (by omega) (by omega))
      (hadj _ _ (by omega) (by omega) (by omega))
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    repeat' apply And.intro
    all_goals first
      | exact not_false
      | exact hne _ _ (by omega) (by omega) (by omega)
      | exact hup _ (by omega)
      | exact (hup _ (by omega)).symm
  rcases Nat.lt_or_ge j 2 with h2 | h2
  · -- `j = 1`
    obtain rfl : j = 1 := by omega
    refine ⟨rfl, ?_⟩
    by_contra hneq
    obtain ⟨w, hw, hwu, hwp, hwa⟩ := second hneq
    rcases hwa with hwa | ⟨i, hi, hwa⟩
    · -- a longer path `w, u, p 1, …, p L`
      have ht := hP.tail (by omega)
      have h1' := ht.cons huU (fun k hk => hup (k + 1) (by omega)) (by rw [hA.symm]; exact hju)
      have h2' := h1'.cons hw (fun k hk => by
          simp only [LinN.cons]; split_ifs
          · exact hwu.symm
          · exact hwp _ (by omega)) (by simp only [LinN.cons, if_true]; rw [hA.symm]; exact hwa)
      have := hL.max _ _ h2'
      omega
    · rcases Nat.lt_or_ge i 1 with hi0 | hi1
      · exact hL.no_out0 hA hw hwp (by rwa [show i = 0 by omega] at hwa)
      rcases Nat.lt_or_ge i L with hiL | hiL
      swap
      · exact hL.no_outL hA hw hwp (by rwa [show i = L by omega] at hwa)
      -- D̃ on the path `p 1, …, p i`, leaves `p 0, u` and `p (i+1), w`
      refine dtilde_false hA hpd (i := 1) (j := i) hi1 (hP.sub (by omega)) (a := p 0) (b := u)
        (c := p (i + 1)) (d := w) (fun k h1 h2 => ⟨hne _ _ (by omega) (by omega) (by omega), hup _ (by omega),
          hne _ _ (by omega) (by omega) (by omega), hwp _ (by omega)⟩) (hup _ (by omega))
        (hne _ _ (by omega) (by omega) (by omega)) (hwp _ (by omega)) (hup _ (by omega)).symm hwu.symm
        (hwp _ (by omega)) (hadj _ _ (by omega) (by omega) (by omega)) hju
        (hadj _ _ (by omega) (by omega) (by omega)) hwa
  -- `j = 2`
  obtain rfl : j = 2 := by omega
  rcases Nat.lt_or_ge L 7 with hL7 | hL7
  swap
  · -- Ẽ₈
    exfalso
    refine e8_false hA hpd (c := p 2) (a1 := u) (b1 := p 1) (b2 := p 0) (d1 := p 3) (d2 := p 4) (d3 := p 5)
      (d4 := p 6) (d5 := p 7) ?_ hju (hadj _ _ (by omega) (by omega) (by omega))
      (hadj _ _ (by omega) (by omega) (by omega)) (hadj _ _ (by omega) (by omega) (by omega))
      (hadj _ _ (by omega) (by omega) (by omega)) (hadj _ _ (by omega) (by omega) (by omega))
      (hadj _ _ (by omega) (by omega) (by omega)) (hadj _ _ (by omega) (by omega) (by omega))
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    repeat' apply And.intro
    all_goals first
      | exact not_false
      | exact hne _ _ (by omega) (by omega) (by omega)
      | exact hup _ (by omega)
      | exact (hup _ (by omega)).symm
  -- `L ≤ 6`: a second outside vertex
  exfalso
  have hneq : U ≠ insert u (Pset p L) := fun e => by rw [← e] at hcardV; omega
  obtain ⟨w, hw, hwu, hwp, hwa⟩ := second hneq
  rcases hwa with hwa | ⟨i, hi, hwa⟩
  · -- Ẽ₆
    refine e6_false hA hpd (c := p 2) (a1 := p 1) (a2 := p 0) (b1 := p 3) (b2 := p 4) (d1 := u) (d2 := w) ?_
      (hadj _ _ (by omega) (by omega) (by omega)) (hadj _ _ (by omega) (by omega) (by omega))
      (hadj _ _ (by omega) (by omega) (by omega)) (hadj _ _ (by omega) (by omega) (by omega)) hju hwa
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    repeat' apply And.intro
    all_goals first
      | exact not_false
      | exact hne _ _ (by omega) (by omega) (by omega)
      | exact hup _ (by omega)
      | exact (hup _ (by omega)).symm
      | exact hwp _ (by omega)
      | exact (hwp _ (by omega)).symm
      | exact hwu
      | exact hwu.symm
  rcases Nat.lt_or_ge i 1 with hi0 | hi1
  · exact hL.no_out0 hA hw hwp (by rwa [show i = 0 by omega] at hwa)
  rcases Nat.lt_or_ge i L with hiL | hiL
  swap
  · exact hL.no_outL hA hw hwp (by rwa [show i = L by omega] at hwa)
  rcases lt_trichotomy i 2 with hi2 | rfl | hi2
  · -- `i = 1`: D̃ on `p 1, p 2`, leaves `p 0, w` and `p 3, u`
    obtain rfl : i = 1 := by omega
    refine dtilde_false hA hpd (i := 1) (j := 2) (by omega) (hP.sub (by omega)) (a := p 0) (b := w)
      (c := p 3) (d := u) (fun k h1 h2 => ⟨hne _ _ (by omega) (by omega) (by omega), hwp _ (by omega),
        hne _ _ (by omega) (by omega) (by omega), hup _ (by omega)⟩) (hwp _ (by omega))
      (hne _ _ (by omega) (by omega) (by omega)) (hup _ (by omega)) (hwp _ (by omega)).symm hwu
      (hup _ (by omega)) (hadj _ _ (by omega) (by omega) (by omega)) hwa
      (hadj _ _ (by omega) (by omega) (by omega)) hju
  · -- `i = 2`: D̃₄ at `p 2`
    refine dtilde_false hA hpd (i := 2) (j := 2) le_rfl (hP.sub (by omega)) (a := p 1) (b := p 3)
      (c := u) (d := w) (fun k h1 h2 => ⟨hne _ _ (by omega) (by omega) (by omega),
        hne _ _ (by omega) (by omega) (by omega), hup _ (by omega), hwp _ (by omega)⟩)
      (hne _ _ (by omega) (by omega) (by omega)) (hup _ (by omega)) (hwp _ (by omega))
      (hup _ (by omega)) (hwp _ (by omega)) hwu.symm (hadj _ _ (by omega) (by omega) (by omega))
      (hadj _ _ (by omega) (by omega) (by omega)) hju hwa
  · -- `3 ≤ i`: D̃ on `p 2, …, p i`, leaves `p 1, u` and `p (i+1), w`
    refine dtilde_false hA hpd (i := 2) (j := i) hi2.le (hP.sub (by omega)) (a := p 1) (b := u)
      (c := p (i + 1)) (d := w) (fun k h1 h2 => ⟨hne _ _ (by omega) (by omega) (by omega), hup _ (by omega),
        hne _ _ (by omega) (by omega) (by omega), hwp _ (by omega)⟩) (hup _ (by omega))
      (hne _ _ (by omega) (by omega) (by omega)) (hwp _ (by omega)) (hup _ (by omega)).symm hwu.symm
      (hwp _ (by omega)) (hadj _ _ (by omega) (by omega) (by omega)) hju
      (hadj _ _ (by omega) (by omega) (by omega)) hwa

/-- **Structure theorem**: a connected positive definite set of size `≥ 9` is a path (type A) or a path with
one extra vertex adjacent to its second vertex (type D). -/
theorem structure_AD (hA : GCM A) (hpd : PosDefZ A) (hconn : Conn A U) (h9 : 9 ≤ U.card) :
    ∃ p L, PathIn A U p L ∧ (U = Pset p L ∨
      ∃ u, u ∉ Pset p L ∧ U = insert u (Pset p L) ∧ A (p 1) u = -1 ∧ 1 ≤ L) := by
  have hUne : U.Nonempty := card_pos.1 (by omega)
  obtain ⟨p, L, hL⟩ := exists_longest (A := A) hUne
  have hsub := hL.pin.Pset_sub
  by_cases hU : U = Pset p L
  · exact ⟨p, L, hL.pin, Or.inl hU⟩
  obtain ⟨x, hx, u, huU, huV, hxu⟩ := hconn _ hsub ⟨p 0, mem_Pset.2 ⟨0, zero_le _, rfl⟩⟩ (Ne.symm hU)
  obtain ⟨j, hj, rfl⟩ := mem_Pset.1 hx
  have hup : ∀ k ≤ L, p k ≠ u := fun k hk e => huV (mem_Pset.2 ⟨k, hk, e⟩)
  have hju : A (p j) u = -1 := (adj_or_zero hA hpd (hup j hj)).resolve_left hxu
  rcases le_or_gt j (L - j) with hjj | hjj
  · obtain ⟨rfl, hUe⟩ := main_case hA hpd hconn h9 hL huU hup hj hju hjj
    exact ⟨p, L, hL.pin, Or.inr ⟨u, huV, hUe, hju, hj⟩⟩
  · have hr := hL.rev hA
    have hupr : ∀ k ≤ L, rev p L k ≠ u := fun k hk => hup _ (by omega)
    have hjur : A (rev p L (L - j)) u = -1 := by simp only [LinN.rev]; rwa [show L - (L - j) = j by omega]
    obtain ⟨h1, hUe⟩ := main_case hA hpd hconn h9 hr huU hupr (by omega) hjur (by omega)
    rw [Pset_rev] at hUe
    refine ⟨rev p L, L, hr.pin, Or.inr ⟨u, by rwa [Pset_rev], by rwa [Pset_rev], ?_, by omega⟩⟩
    rw [← h1]; exact hjur

end QuiverMutation.LinN
