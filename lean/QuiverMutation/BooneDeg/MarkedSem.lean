import QuiverMutation.BooneDeg.TowerNF

/-!
# BOONEDEG, part A5: the marked subgroup and the junction lemma

Generic towers (`G`, `ds`, a *good* subgroup `B ≤ G`):
* `exists_redB`: every element of `⟨emb B, letters⟩` is the value of a REDUCED multi-word with all pieces
  in `B` (left closure induction; only a pinch at the front can appear, and it stays in `B` by goodness);
* `invMW`: the inverse multi-word (`val_invMW`, `RedT_invMW`);
* **`junction`**: if a reduced multi-word `(x, (i, b, g) :: rest)` has value in `⟨emb B, letters⟩`, then
  `x * c ∈ B` for some `c ∈ Asub ds i (!b)` (Britton's lemma at the junction of the inverse and a reduced
  `B`-form).

For `AffineReach` (`S` the goal component): `labSub S` is good (`good_labSub`) and the marked subgroup is
`⟨emb (labSub S), letters⟩` (`marked_eq`).
-/

namespace BooneDeg

open WordProblem WordProblem.AffineReach HNNExtension

section Generic

variable {G : Type} [Group G] (ds : List (HNNData G)) (B : Subgroup G)

/-- `B` is good for all data. -/
def Good : Prop := ∀ D ∈ ds, ∀ h : D.H, (h : G) ∈ B ↔ (D.φ h : G) ∈ B

local notation "E" => tower G ds

theorem valT_nil (x : G) : valT E x [] = (E).emb x := by simp [valT]

theorem valT_cons (x : G) (i : ℕ) (b : Bool) (g : G) (rest : List (ℕ × Bool × G)) :
    valT E x ((i, b, g) :: rest) = (E).emb x * sgn E i b * valT E g rest := by
  simp [valT, mul_assoc]

theorem valT_append (x : G) (L M : List (ℕ × Bool × G)) :
    valT E x (L ++ M) = valT E x L * (M.map fun e => sgn E e.1 e.2.1 * (E).emb e.2.2).prod := by
  simp [valT, mul_assoc]

theorem sgn_not (i : ℕ) (b : Bool) : sgn E i (!b) = (sgn E i b)⁻¹ := by
  cases b <;> simp [sgn]

/-- The semantic pinch preserves `B`. -/
theorem pinchS (hgood : Good ds B) {i : ℕ} (hi : i < ds.length) {b : Bool} {g : G}
    (hg : g ∈ Asub ds i b) (hgB : g ∈ B) :
    ∃ g' ∈ B, sgn E i b * (E).emb g * sgn E i (!b) = (E).emb g' := by
  have hD : ds[i]? = some ds[i] := List.getElem?_eq_getElem hi
  have hmem : ds[i] ∈ ds := List.getElem_mem hi
  have hA : Asub ds i b = if b then (ds[i]).H else (ds[i]).K := by rw [Asub, hD]
  rw [hA] at hg
  cases b
  · simp only [Bool.false_eq_true, if_false] at hg
    let k : (ds[i]).K := ⟨g, hg⟩
    refine ⟨(ds[i]).φ.symm k, ?_, ?_⟩
    · have := hgood _ hmem ((ds[i]).φ.symm k)
      rw [MulEquiv.apply_symm_apply] at this
      exact this.2 hgB
    · have hr := tower_letter_rel ds i hi ((ds[i]).φ.symm k)
      rw [MulEquiv.apply_symm_apply] at hr
      simp only [sgn, Bool.false_eq_true, if_false, Bool.not_false, if_true]
      change (E).letter i * (E).emb _ = (E).emb g * (E).letter i at hr
      calc ((E).letter i)⁻¹ * (E).emb g * (E).letter i = ((E).letter i)⁻¹ * ((E).emb g * (E).letter i) := by
            rw [mul_assoc]
        _ = _ := by rw [← hr, inv_mul_cancel_left]
  · simp only [if_true] at hg
    refine ⟨(ds[i]).φ ⟨g, hg⟩, (hgood _ hmem ⟨g, hg⟩).1 hgB, ?_⟩
    have hr := tower_letter_rel ds i hi ⟨g, hg⟩
    simp only [sgn, if_true, Bool.not_true, Bool.false_eq_true, if_false]
    rw [hr, mul_inv_cancel_right]

/-- Left multiplication of a reduced `B`-form by a signed letter. -/
theorem front_letter (hgood : Good ds B) {i : ℕ} (hi : i < ds.length) (b : Bool) {b0 : G}
    {L : List (ℕ × Bool × G)} (hb0 : b0 ∈ B) (hLB : ∀ e ∈ L, e.2.2 ∈ B) (hL : RedT ds L) :
    ∃ b0' L', b0' ∈ B ∧ (∀ e ∈ L', e.2.2 ∈ B) ∧ RedT ds L' ∧
      valT E b0' L' = sgn E i b * valT E b0 L := by
  by_cases hp : ∃ g' L'', L = (i, !b, g') :: L'' ∧ b0 ∈ Asub ds i b
  · obtain ⟨g', L'', rfl, hA⟩ := hp
    obtain ⟨g'', hg''B, hg''⟩ := pinchS ds B hgood hi hA hb0
    refine ⟨g'' * g', L'', mul_mem hg''B (hLB _ List.mem_cons_self),
      fun e he => hLB e (List.mem_cons_of_mem _ he), ⟨(List.isChain_cons.1 hL.1).2,
        fun e he => hL.2 e (List.mem_cons_of_mem _ he)⟩, ?_⟩
    rw [valT_cons]
    simp only [valT, map_mul, ← mul_assoc]
    rw [← hg'']
  · refine ⟨1, (i, b, b0) :: L, one_mem _, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hb0
      · exact hLB e he
    · refine List.isChain_cons.2 ⟨?_, hL.1⟩
      intro y hy
      rcases L with _ | ⟨⟨j, c, g'⟩, L''⟩
      · cases hy
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        simp only [NoPinch, not_and]
        rintro rfl rfl hA
        exact hp ⟨g', L'', rfl, hA⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hi
      · exact hL.2 e he
    · rw [valT_cons, map_one, one_mul]

/-- **Reduced `B`-forms** of the elements of `⟨emb B, letters⟩`. -/
theorem exists_redB (hgood : Good ds B) {y : (E).P} (hy : y ∈ (E).closure B) :
    ∃ b0 L, b0 ∈ B ∧ (∀ e ∈ L, e.2.2 ∈ B) ∧ RedT ds L ∧ valT E b0 L = y := by
  have hlet : ∀ x ∈ (E).letters, ∃ i, i < ds.length ∧ x = (E).letter i := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have hi' : i < ds.length := by rwa [tower_letters_length] at hi
    exact ⟨i, hi', by simp [Tower.letter, List.getElem?_eq_getElem hi]⟩
  induction hy using Subgroup.closure_induction_left with
  | one => exact ⟨1, [], one_mem _, by simp, ⟨List.isChain_nil, by simp⟩, by simp [valT]⟩
  | mul_left x hx y _ ih =>
    obtain ⟨b0, L, hb0, hLB, hL, rfl⟩ := ih
    rcases hx with ⟨b, hb, rfl⟩ | hx
    · exact ⟨b * b0, L, mul_mem hb hb0, hLB, hL, by simp [valT, mul_assoc]⟩
    · obtain ⟨i, hi, rfl⟩ := hlet x hx
      have := front_letter ds B hgood hi true hb0 hLB hL
      simpa [sgn] using this
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨b0, L, hb0, hLB, hL, rfl⟩ := ih
    rcases hx with ⟨b, hb, rfl⟩ | hx
    · exact ⟨b⁻¹ * b0, L, mul_mem (inv_mem hb) hb0, hLB, hL, by simp [valT, mul_assoc]⟩
    · obtain ⟨i, hi, rfl⟩ := hlet x hx
      have := front_letter ds B hgood hi false hb0 hLB hL
      simpa [sgn] using this

/-! ### The inverse multi-word -/

/-- The inverse of a multi-word. -/
def invMW : G → List (ℕ × Bool × G) → G × List (ℕ × Bool × G)
  | x, [] => (x⁻¹, [])
  | x, (i, b, g) :: rest => ((invMW g rest).1, (invMW g rest).2 ++ [(i, !b, x⁻¹)])

theorem val_invMW : ∀ (x : G) (F : List (ℕ × Bool × G)),
    valT E (invMW x F).1 (invMW x F).2 = (valT E x F)⁻¹
  | x, [] => by simp [invMW, valT]
  | x, (i, b, g) :: rest => by
    simp only [invMW]
    rw [valT_append, val_invMW g rest, valT_cons]
    simp [sgn_not, mul_assoc]

theorem invMW_getLast (x : G) (i : ℕ) (b : Bool) (g : G) (rest : List (ℕ × Bool × G)) :
    (invMW x ((i, b, g) :: rest)).2.getLast? = some (i, !b, x⁻¹) := by
  simp [invMW]

theorem Asub_inv {i : ℕ} {b : Bool} {g : G} : g⁻¹ ∈ Asub ds i b ↔ g ∈ Asub ds i b := inv_mem_iff

theorem RedT_invMW : ∀ (x : G) (F : List (ℕ × Bool × G)), RedT ds F → RedT ds (invMW x F).2
  | x, [], _ => ⟨List.isChain_nil, by simp [invMW]⟩
  | x, (i, b, g) :: rest, hF => by
    have hrest : RedT ds rest := ⟨(List.isChain_cons.1 hF.1).2, fun e he => hF.2 e (List.mem_cons_of_mem _ he)⟩
    have ih := RedT_invMW g rest hrest
    simp only [invMW]
    refine ⟨List.IsChain.append ih.1 (List.isChain_singleton _) ?_, ?_⟩
    · intro y hy z hz
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
      subst hz
      rcases rest with _ | ⟨⟨i2, b2, g2⟩, rest'⟩
      · simp [invMW] at hy
      · rw [invMW_getLast] at hy
        simp only [Option.mem_def, Option.some.injEq] at hy
        subst hy
        have hnp := (List.isChain_cons.1 hF.1).1 (i2, b2, g2) rfl
        simp only [NoPinch, not_and] at hnp ⊢
        intro h1 h2 h3
        subst h1
        rw [Bool.not_not] at h2
        subst h2
        rw [Bool.not_not, Asub_inv] at h3
        exact hnp rfl rfl h3
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact ih.2 e he
      · simp only [List.mem_singleton] at he; subst he; exact hF.2 (i, b, g) List.mem_cons_self

/-- **The junction lemma.** -/
theorem junction (hgood : Good ds B) {x : G} {i : ℕ} {b : Bool} {g : G} {rest : List (ℕ × Bool × G)}
    (hF : RedT ds ((i, b, g) :: rest)) (hm : valT E x ((i, b, g) :: rest) ∈ (E).closure B) :
    ∃ c ∈ Asub ds i (!b), x * c ∈ B := by
  obtain ⟨b0, L, hb0, -, hL, hval⟩ := exists_redB ds B hgood hm
  by_contra hno
  set R' := (invMW g rest).2
  set y' := (invMW g rest).1
  have hinv := RedT_invMW ds x _ hF
  simp only [invMW] at hinv
  -- the concatenation
  have hred : RedT ds (R' ++ (i, !b, x⁻¹ * b0) :: L) := by
    refine ⟨?_, ?_⟩
    · have hc1 : (R' ++ [(i, !b, x⁻¹ * b0)]).IsChain (NoPinch ds) := by
        have h0 := hinv.1
        rw [List.isChain_append] at h0 ⊢
        exact ⟨h0.1, List.isChain_singleton _, fun a ha c hc => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
          subst hc
          have := h0.2.2 a ha _ rfl
          simpa [NoPinch] using this⟩
      rw [show R' ++ (i, !b, x⁻¹ * b0) :: L = (R' ++ [(i, !b, x⁻¹ * b0)]) ++ L by simp]
      refine List.IsChain.append hc1 hL.1 ?_
      intro a ha c hc
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def,
        Option.some.injEq] at ha
      subst ha
      simp only [NoPinch, not_and]
      rintro rfl hcb hA
      apply hno
      refine ⟨x⁻¹ * b0, hA, by simpa using hb0⟩
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact hinv.2 e (List.mem_append_left _ he)
      · rcases List.mem_cons.1 he with rfl | he
        · exact hF.2 (i, b, g) List.mem_cons_self
        · exact hL.2 e he
  have hone : valT E y' (R' ++ (i, !b, x⁻¹ * b0) :: L) = 1 := by
    have key : valT E y' R' * (sgn E i (!b) * (E).emb x⁻¹) = (valT E x ((i, b, g) :: rest))⁻¹ := by
      have h1 := val_invMW ds x ((i, b, g) :: rest)
      simp only [invMW] at h1
      rw [valT_append] at h1
      simpa using h1
    have h2 : valT E b0 L = (E).emb b0 * (L.map fun e => sgn E e.1 e.2.1 * (E).emb e.2.2).prod := rfl
    rw [valT_append, List.map_cons, List.prod_cons, map_mul]
    calc _ = (valT E y' R' * (sgn E i (!b) * (E).emb x⁻¹)) * ((E).emb b0 *
          (L.map fun e => sgn E e.1 e.2.1 * (E).emb e.2.2).prod) := by simp only [mul_assoc]
      _ = 1 := by rw [key, ← h2, hval, inv_mul_cancel]
  exact britton_multi ds y' _ hred (by simp) ⟨1, by rw [map_one, hone]⟩

end Generic

end BooneDeg
