import QuiverMutation.SmallCancel.Corridor.Converse

/-!
# Cutting along a corridor (corridor layer, part 7)

`docs/collatz/BAND-BLUEPRINT.md`, §8.

* `outer_merge_tok`: deleting an edge between the outer face and an inner face `F` merges `F` into the outer face;
  the remaining inner faces (and their tokens) are those of the old diagram other than `F`.
* `split_pieces_tok`: if both darts of an edge lie on the outer face `e A₁ ē A₂`, then `A₁` and `A₂` are products of
  conjugated inverse face readings, with disjoint sets of tokens (the edge is a bridge).
-/

namespace SmallCancel.Diagram

open Equiv

variable {E : Type*} [Fintype E] [DecidableEq E] {A : Type*}

/-- The data carried through the cutting: Euler, labels, tokens. -/
structure TD (D : Diag E A) (inv : A → A) (tok : E × Bool → ℕ) (Fc : ℕ → List A → Prop) : Prop where
  euler : Euler D.φ
  lab : ∀ d, D.lab (rev d) = inv (D.lab d)
  tk : TokInv D D.o tok Fc

theorem inner_change_o {D : Diag E A} {o' z : E × Bool} (h : D.φ.SameCycle D.o o') :
    Inner ⟨D.φ, D.lab, o'⟩ o' z ↔ Inner D D.o z := by
  simp only [Inner]
  constructor
  · rintro ⟨h1, h2, -⟩; exact ⟨h1, fun h' => h2 (h.symm.trans h'), fun h' => h2 (h.symm.trans h')⟩
  · rintro ⟨h1, h2, -⟩; exact ⟨h1, fun h' => h2 (h.trans h'), fun h' => h2 (h.trans h')⟩

theorem TD.change_o {D : Diag E A} {inv : A → A} {tok : E × Bool → ℕ} {Fc : ℕ → List A → Prop}
    (hD : TD D inv tok Fc) {o' : E × Bool} (h : D.φ.SameCycle D.o o') : TD ⟨D.φ, D.lab, o'⟩ inv tok Fc := by
  refine ⟨hD.euler, hD.lab, ⟨fun z w hz hzw => ?_, fun z C hz hin => ?_, fun z z' hz hz' hzz => ?_⟩⟩
  · exact hD.tk.const z w ((inner_change_o h).1 hz) hzw
  · exact hD.tk.face z C hz ((inner_change_o h).1 hin)
  · exact hD.tk.inj z z' ((inner_change_o h).1 hz) ((inner_change_o h).1 hz') hzz

/-- **Merging an inner face into the outer face.** -/
theorem outer_merge_tok {D : Diag E A} {inv : A → A} {tok : E × Bool → ℕ} {Fc : ℕ → List A → Prop}
    (hD : TD D inv tok Fc) {e : E × Bool} {X Y : List (E × Bool)} (hX : Cyc D.φ e X)
    (hY : Cyc D.φ (rev e) Y) (hoe : D.φ.SameCycle D.o e) (hne : ¬ D.φ.SameCycle e (rev e))
    (hFg : ¬ ghost D.φ (rev e)) :
    ∃ φ', Euler φ' ∧ ghost φ' e ∧ live φ' + 2 ≤ live D.φ ∧ (∀ z Z, X ++ Y = z :: Z → Cyc φ' z Z) ∧
      ∀ o', o' ∈ X ++ Y → TD ⟨φ', D.lab, o'⟩ inv tok Fc ∧
        ∀ y, Inner ⟨φ', D.lab, o'⟩ o' y → Inner D D.o y ∧ ¬ D.φ.SameCycle (rev e) y := by
  obtain ⟨φ', he', hg, hmerge, hkeep⟩ := deleteEdge_spec hX hY hne hD.euler
  have heg : ¬ ghost D.φ e := fun h => hFg ((ghost_iff_rev e).1 h)
  have hdisj : ∀ w C, Cyc D.φ w C → w ∉ e :: X → w ∉ rev e :: Y →
      ∀ v ∈ w :: C, v ∉ e :: X ∧ v ∉ rev e :: Y := by
    intro w C hw h1 h2 v hv
    have hwv : D.φ.SameCycle w v := (hw.sameCycle_iff).2 hv
    refine ⟨fun h' => h1 ?_, fun h' => h2 ?_⟩
    · exact (hX.sameCycle_iff).1 (((hX.sameCycle_iff).2 h').trans hwv.symm)
    · exact (hY.sameCycle_iff).1 (((hY.sameCycle_iff).2 h').trans hwv.symm)
  have hghost : ∀ w, ghost D.φ w → ghost φ' w := by
    intro w hw
    have hwX : w ∉ e :: X := fun h' =>
      heg ((ghost_comp (compSetoid_of_sameCycle ((hX.sameCycle_iff).2 h'))).2 hw)
    have hwY : w ∉ rev e :: Y := fun h' => hFg
      ((ghost_comp (compSetoid_of_sameCycle ((hY.sameCycle_iff).2 h'))).2 hw)
    exact (hkeep w [rev w] hw.cyc (hdisj w [rev w] hw.cyc hwX hwY)).ghost
  refine ⟨φ', he', hg, live_add_two hghost hg heg, hmerge, fun o' ho' => ?_⟩
  obtain ⟨z₀, Z₀, hz₀⟩ : ∃ z Z, X ++ Y = z :: Z := by
    cases h : X ++ Y with
    | nil => rw [h] at ho'; simp at ho'
    | cons z Z => exact ⟨z, Z, rfl⟩
  have hM := hmerge z₀ Z₀ hz₀
  have hMo : φ'.SameCycle z₀ o' := (hM.sameCycle_iff).2 (by rw [← hz₀]; exact ho')
  -- a new inner dart lies on an old inner face other than `F`
  have hcl : ∀ y, Inner ⟨φ', D.lab, o'⟩ o' y → ∀ C₀, Cyc D.φ y C₀ →
      Cyc φ' y C₀ ∧ Inner D D.o y ∧ ¬ D.φ.SameCycle (rev e) y := by
    intro y hy C₀ h0
    have hyXY : y ∉ X ++ Y := fun h' => hy.2.1 (hMo.symm.trans ((hM.sameCycle_iff).2 (by rw [← hz₀]; exact h')))
    have h1 : y ∉ e :: X := by
      simp only [List.mem_cons, not_or]
      exact ⟨fun h' => hy.1 (h' ▸ hg), fun h' => hyXY (List.mem_append_left _ h')⟩
    have h2 : y ∉ rev e :: Y := by
      simp only [List.mem_cons, not_or]
      exact ⟨fun h' => hy.1 (h' ▸ hg.rev_ghost), fun h' => hyXY (List.mem_append_right _ h')⟩
    have hc := hkeep y C₀ h0 (hdisj y C₀ h0 h1 h2)
    refine ⟨hc, ⟨fun hgy => hy.1 ?_, fun h' => h1 ?_, fun h' => h1 ?_⟩, fun h' => h2 ((hY.sameCycle_iff).1 h')⟩
    · exact (hkeep y [rev y] hgy.cyc (hdisj y [rev y] hgy.cyc h1 h2)).ghost
    · exact (hX.sameCycle_iff).1 (hoe.symm.trans h')
    · exact (hX.sameCycle_iff).1 (hoe.symm.trans h')
  refine ⟨⟨he', hD.lab, ⟨fun z w hz hzw => ?_, fun z C hz hin => ?_, fun z z' hz hz' hzz => ?_⟩⟩,
    fun y hy => ?_⟩
  · obtain ⟨C₀, h0⟩ := exists_cyc D.φ z
    obtain ⟨hc, hin, -⟩ := hcl z hz C₀ h0
    exact hD.tk.const z w hin ((h0.sameCycle_iff).2 ((hc.sameCycle_iff).1 hzw))
  · obtain ⟨C₀, h0⟩ := exists_cyc D.φ z
    obtain ⟨hc, hin, -⟩ := hcl z hin C₀ h0
    rw [hz.unique hc]
    exact hD.tk.face z C₀ h0 hin
  · obtain ⟨C₀, h0⟩ := exists_cyc D.φ z
    obtain ⟨hc, hin, -⟩ := hcl z hz C₀ h0
    obtain ⟨C₀', h0'⟩ := exists_cyc D.φ z'
    obtain ⟨-, hin', -⟩ := hcl z' hz' C₀' h0'
    exact (hc.sameCycle_iff).2 ((h0.sameCycle_iff).1 (hD.tk.inj z z' hin hin' hzz))
  · obtain ⟨C₀, h0⟩ := exists_cyc D.φ y
    obtain ⟨-, hin, hnF⟩ := hcl y hy C₀ h0
    exact ⟨hin, hnF⟩

/-- Tokens for the component of a new face, when every face away from it is an old inner face. -/
theorem comptok_of {D : Diag E A} {inv : A → A} {tok : E × Bool → ℕ} {Fc : ℕ → List A → Prop}
    (hD : TD D inv tok Fc) {φ' : Perm (E × Bool)}
    (hkeep : ∀ y C, Cyc D.φ y C → ¬ D.φ.SameCycle D.o y → Cyc φ' y C) {z : E × Bool}
    (hfar : ∀ y, ¬ ghost φ' y → compSetoid φ' rev z y → ¬ φ'.SameCycle z y → ¬ D.φ.SameCycle D.o y) :
    CompTok φ' D.lab z tok Fc ∧
      ∀ y, ¬ ghost φ' y → compSetoid φ' rev z y → ¬ φ'.SameCycle z y → Inner D D.o y := by
  have hold : ∀ y, ¬ ghost φ' y → compSetoid φ' rev z y → ¬ φ'.SameCycle z y →
      ∀ C₀, Cyc D.φ y C₀ → Cyc φ' y C₀ ∧ Inner D D.o y := by
    intro y hyg hyc hyn C₀ h0
    have hno := hfar y hyg hyc hyn
    refine ⟨hkeep y C₀ h0 hno, fun hg => hyg ?_, hno, hno⟩
    exact (hkeep y [rev y] hg.cyc hno).ghost
  refine ⟨⟨fun y C hy hyg hyc hyn => ?_, fun y y' hyg hyc hyn hyg' hyc' hyn' htok => ?_⟩,
    fun y hyg hyc hyn => ?_⟩
  · obtain ⟨C₀, h0⟩ := exists_cyc D.φ y
    obtain ⟨hc, hin⟩ := hold y hyg hyc hyn C₀ h0
    rw [hy.unique hc]
    exact ⟨fun w hw => hD.tk.const y w hin ((h0.sameCycle_iff).2 hw), hD.tk.face y C₀ h0 hin⟩
  · obtain ⟨C₀, h0⟩ := exists_cyc D.φ y
    obtain ⟨hc, hin⟩ := hold y hyg hyc hyn C₀ h0
    obtain ⟨C₀', h0'⟩ := exists_cyc D.φ y'
    obtain ⟨-, hin'⟩ := hold y' hyg' hyc' hyn' C₀' h0'
    exact (hc.sameCycle_iff).2 ((h0.sameCycle_iff).1 (hD.tk.inj y y' hin hin' htok))
  · obtain ⟨C₀, h0⟩ := exists_cyc D.φ y
    exact (hold y hyg hyc hyn C₀ h0).2

variable {α : Type*} [DecidableEq α]

/-- The tokens of a cval-list come from inner faces. -/
def TokOK (D : Diag E (α × Bool)) (tok : E × Bool → ℕ) (Fc : ℕ → List (α × Bool) → Prop)
    (out : List (FreeGroup α × List (α × Bool) × ℕ)) : Prop :=
  (out.map fun e => e.2.2).Nodup ∧ ∀ e ∈ out, Fc e.2.2 e.2.1 ∧ ∃ y, Inner D D.o y ∧ tok y = e.2.2

/-- One piece cut off by contracting an edge with an empty arc. -/
theorem piece_contract {Fc : ℕ → List (α × Bool) → Prop} {D : Diag E (α × Bool)} {tok : E × Bool → ℕ}
    (hD : TD D finv tok Fc) {e : E × Bool} {X₁ X₂ : List (E × Bool)}
    (hc : Cyc D.φ e (X₁ ++ rev e :: X₂)) (hoe : D.φ.SameCycle D.o e) (h0 : X₁ = [] ∨ X₂ = []) :
    ∃ out, FreeGroup.mk ((X₂ ++ X₁).map D.lab) = cval out ∧ TokOK D tok Fc out := by
  obtain ⟨φ', he', hg, hkeep, -, hcontr⟩ := removeEdge_spec e hD.euler
  cases hL : X₂ ++ X₁ with
  | nil => exact ⟨[], rfl, by simp [TokOK]⟩
  | cons x X =>
    have hcx := hcontr X₁ X₂ hc x X hL
    have hmem : ∀ y, D.φ.SameCycle D.o y ↔ y ∈ e :: (X₁ ++ rev e :: X₂) := fun y =>
      ⟨fun h => (hc.sameCycle_iff).1 (hoe.symm.trans h), fun h => hoe.trans ((hc.sameCycle_iff).2 h)⟩
    have hk : ∀ y C, Cyc D.φ y C → ¬ D.φ.SameCycle D.o y → Cyc φ' y C := by
      intro y C hy hno
      refine hkeep y C hy (fun h => hno ?_) (fun h => hno ?_)
      · exact (hmem e).2 List.mem_cons_self |>.trans ((hy.sameCycle_iff).2 h).symm
      · exact ((hmem (rev e)).2 (by simp)).trans ((hy.sameCycle_iff).2 h).symm
    have hfar : ∀ y, ¬ ghost φ' y → compSetoid φ' rev x y → ¬ φ'.SameCycle x y →
        ¬ D.φ.SameCycle D.o y := by
      intro y hyg _ hyn hy
      rw [hmem] at hy
      simp only [List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | h | rfl | h
      · exact hyg hg
      · exact hyn ((hcx.sameCycle_iff).2 (by rw [← hL]; simp [h]))
      · exact hyg hg.rev_ghost
      · exact hyn ((hcx.sameCycle_iff).2 (by rw [← hL]; simp [h]))
    obtain ⟨hT, hinner⟩ := comptok_of hD hk hfar
    obtain ⟨out, hval, hnd, hprop⟩ := converse_tok _ φ' D.lab x X tok rfl he' hD.lab hcx hT
    refine ⟨out, by rw [← hval, ← hL], hnd, fun e he => ?_⟩
    obtain ⟨hf, y, hyg, hyc, hyn, hyt⟩ := hprop e he
    exact ⟨hf, y, hinner y hyg hyc hyn, hyt⟩

/-- **Cutting at a bridge on the outer face.** -/
theorem split_pieces_tok {Fc : ℕ → List (α × Bool) → Prop} {D : Diag E (α × Bool)} {tok : E × Bool → ℕ}
    (hD : TD D finv tok Fc) {e : E × Bool} {X₁ X₂ : List (E × Bool)}
    (hc : Cyc D.φ e (X₁ ++ rev e :: X₂)) (hoe : D.φ.SameCycle D.o e) :
    ∃ out₁ out₂, FreeGroup.mk (X₁.map D.lab) = cval out₁ ∧ FreeGroup.mk (X₂.map D.lab) = cval out₂ ∧
      TokOK D tok Fc (out₁ ++ out₂) := by
  by_cases h1 : X₁ = []
  · obtain ⟨out, hval, hok⟩ := piece_contract hD hc hoe (Or.inl h1)
    subst h1
    exact ⟨[], out, rfl, by simpa using hval, by simpa using hok⟩
  by_cases h2 : X₂ = []
  · obtain ⟨out, hval, hok⟩ := piece_contract hD hc hoe (Or.inr h2)
    subst h2
    exact ⟨out, [], by simpa using hval, rfl, by simpa using hok⟩
  obtain ⟨h₁, B₁, rfl⟩ : ∃ h B, X₁ = h :: B := by
    cases X₁ with
    | nil => exact absurd rfl h1
    | cons h B => exact ⟨h, B, rfl⟩
  obtain ⟨h₂, B₂, rfl⟩ : ∃ h B, X₂ = h :: B := by
    cases X₂ with
    | nil => exact absurd rfl h2
    | cons h B => exact ⟨h, B, rfl⟩
  obtain ⟨φ', he', hg, hc₁, hc₂, hkeep, -, hdisc⟩ := split_spec hD.euler hc
  have hmem : ∀ y, D.φ.SameCycle D.o y ↔ y ∈ e :: (h₁ :: B₁ ++ rev e :: h₂ :: B₂) := fun y =>
    ⟨fun h => (hc.sameCycle_iff).1 (hoe.symm.trans h), fun h => hoe.trans ((hc.sameCycle_iff).2 h)⟩
  have hk : ∀ y C, Cyc D.φ y C → ¬ D.φ.SameCycle D.o y → Cyc φ' y C := by
    intro y C hy hno
    refine hkeep y C hy (fun h => hno ?_)
    exact ((hmem e).2 List.mem_cons_self).trans ((hy.sameCycle_iff).2 h).symm
  have hfar : ∀ (z z' : E × Bool) (Z Z' : List (E × Bool)), Cyc φ' z Z → Cyc φ' z' Z' →
      ¬ compSetoid φ' rev z z' →
      (∀ y, y ∈ e :: (h₁ :: B₁ ++ rev e :: h₂ :: B₂) → y = e ∨ y = rev e ∨ y ∈ z :: Z ∨ y ∈ z' :: Z') →
      ∀ y, ¬ ghost φ' y → compSetoid φ' rev z y → ¬ φ'.SameCycle z y → ¬ D.φ.SameCycle D.o y := by
    intro z z' Z Z' hz hz' hzz' hsplit y hyg hyc hyn hy
    rcases hsplit y ((hmem y).1 hy) with rfl | rfl | h | h
    · exact hyg hg
    · exact hyg hg.rev_ghost
    · exact hyn ((hz.sameCycle_iff).2 h)
    · exact hzz' ((compSetoid φ' rev).trans hyc
        ((compSetoid φ' rev).symm (compSetoid_of_sameCycle ((hz'.sameCycle_iff).2 h))))
  have hs1 : ∀ y, y ∈ e :: (h₁ :: B₁ ++ rev e :: h₂ :: B₂) →
      y = e ∨ y = rev e ∨ y ∈ h₁ :: B₁ ∨ y ∈ h₂ :: B₂ := by
    intro y hy; simp only [List.mem_cons, List.mem_append] at hy ⊢; tauto
  obtain ⟨hT₁, hin₁⟩ := comptok_of hD hk (hfar h₁ h₂ B₁ B₂ hc₁ hc₂ hdisc hs1)
  obtain ⟨hT₂, hin₂⟩ := comptok_of hD hk (hfar h₂ h₁ B₂ B₁ hc₂ hc₁
    (fun h => hdisc ((compSetoid φ' rev).symm h)) (fun y hy => by
      rcases hs1 y hy with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))))
  obtain ⟨o₁, hv₁, hn₁, hp₁⟩ := converse_tok _ φ' D.lab h₁ B₁ tok rfl he' hD.lab hc₁ hT₁
  obtain ⟨o₂, hv₂, hn₂, hp₂⟩ := converse_tok _ φ' D.lab h₂ B₂ tok rfl he' hD.lab hc₂ hT₂
  refine ⟨o₁, o₂, hv₁, hv₂, ⟨?_, fun e he => ?_⟩⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hn₁, hn₂, fun i hi j hj hij => ?_⟩
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.1 hi
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.1 hj
    obtain ⟨-, y₁, hyg₁, hyc₁, hyn₁, hyt₁⟩ := hp₁ e₁ he₁
    obtain ⟨-, y₂, hyg₂, hyc₂, hyn₂, hyt₂⟩ := hp₂ e₂ he₂
    have hin1 := hin₁ y₁ hyg₁ hyc₁ hyn₁
    have hin2 := hin₂ y₂ hyg₂ hyc₂ hyn₂
    have hsc := hD.tk.inj y₁ y₂ hin1 hin2 (by rw [hyt₁, hyt₂]; exact hij)
    obtain ⟨C₁, hC₁⟩ := exists_cyc D.φ y₁
    have hsc' : φ'.SameCycle y₁ y₂ :=
      ((hk y₁ C₁ hC₁ hin1.2.1).sameCycle_iff).2 ((hC₁.sameCycle_iff).1 hsc)
    exact hdisc ((compSetoid φ' rev).trans hyc₁ ((compSetoid φ' rev).trans
      (compSetoid_of_sameCycle hsc') ((compSetoid φ' rev).symm hyc₂)))
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨hf, y, hyg, hyc, hyn, hyt⟩ := hp₁ e he
      exact ⟨hf, y, hin₁ y hyg hyc hyn, hyt⟩
    · obtain ⟨hf, y, hyg, hyc, hyn, hyt⟩ := hp₂ e he
      exact ⟨hf, y, hin₂ y hyg hyc hyn, hyt⟩

/-! ### The corridor walk -/

/-- A corridor face: entry letter, first side, exit letter, second side, token. -/
abbrev Side (α : Type*) := (α × Bool) × List (α × Bool) × (α × Bool) × List (α × Bool) × ℕ

/-- The side of the corridor along the second arc. -/
def sideA (l : List (Side α)) : List (α × Bool) := (l.map fun q => q.2.1).flatten

/-- The side of the corridor along the first arc. -/
def sideB (l : List (Side α)) : List (α × Bool) := (l.reverse.map fun q => q.2.2.2.1).flatten

theorem sideA_cons (q : Side α) (l : List (Side α)) : sideA (q :: l) = q.2.1 ++ sideA l := by
  simp [sideA]

theorem sideB_cons (q : Side α) (l : List (Side α)) : sideB (q :: l) = sideB l ++ q.2.2.2.1 := by
  simp [sideB]

/-- The stable letters chain through the corridor. -/
def SChain : (α × Bool) → List (Side α) → (α × Bool) → Prop
  | a, [], b => b = a
  | a, q :: l, b => q.1 = a ∧ SChain (finv q.2.2.1) l b

theorem split_one_st {st : α × Bool → Bool} {D : Type*} (lab : D → α × Bool) :
    ∀ (Y : List D), (Y.map lab).countP st = 1 →
      ∃ Ya e Yb, Y = Ya ++ e :: Yb ∧ st (lab e) ∧ (Ya.map lab).countP st = 0 ∧ (Yb.map lab).countP st = 0
  | [], h => by simp at h
  | y :: Y, h => by
    by_cases hy : st (lab y)
    · refine ⟨[], y, Y, rfl, hy, rfl, ?_⟩
      simp only [List.map_cons, List.countP_cons, hy, if_true] at h; omega
    · simp only [List.map_cons, List.countP_cons, hy] at h
      obtain ⟨Ya, e, Yb, rfl, he, ha, hb⟩ := split_one_st lab Y (by simpa using h)
      exact ⟨y :: Ya, e, Yb, rfl, he, by simp [hy, ha], hb⟩

theorem locate_st {st : α × Bool → Bool} {s : α × Bool} (hs : st s) :
    ∀ (Yb Om Ya P₁ P₂ : List (α × Bool)), Yb.countP st = 0 → Ya.countP st = 0 →
      Yb ++ Om ++ Ya = P₁ ++ s :: P₂ → ∃ X₁ X₂, Om = X₁ ++ s :: X₂ ∧ P₁ = Yb ++ X₁ ∧ P₂ = X₂ ++ Ya := by
  intro Yb Om Ya P₁ P₂ hb ha h
  -- `s` is not in `Yb`, not in `Ya`
  have hsYb : s ∉ Yb := fun h' => by
    have := List.countP_pos_iff.2 ⟨s, h', hs⟩; omega
  have hsYa : s ∉ Ya := fun h' => by
    have := List.countP_pos_iff.2 ⟨s, h', hs⟩; omega
  rw [List.append_assoc] at h
  obtain ⟨c, hc⟩ | ⟨c, hc⟩ := List.append_eq_append_iff.1 h
  · -- `P₁ = Yb ++ c`
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨d, hd⟩ | ⟨d, hd⟩ := List.append_eq_append_iff.1 h2.symm
    · obtain ⟨h3, h4⟩ := hd
      cases d with
      | nil =>
        simp only [List.append_nil] at h3
        cases Ya with
        | nil => simp at h4
        | cons y Ya' =>
          simp only [List.nil_append, List.cons.injEq] at h4
          exact absurd (h4.1 ▸ List.mem_cons_self) hsYa
      | cons d D' =>
        simp only [List.cons_append, List.cons.injEq] at h4
        obtain ⟨rfl, rfl⟩ := h4
        exact ⟨c, D', h3, h1, rfl⟩
    · obtain ⟨h3, h4⟩ := hd
      -- `s` would lie in `Ya`
      exfalso; apply hsYa
      rw [h4]; simp
  · obtain ⟨h1, h2⟩ := hc
    cases c with
    | nil =>
      simp only [List.append_nil] at h1
      simp only [List.nil_append] at h2
      cases Om with
      | nil => simp at h2; exact absurd (by rw [← h2]; exact List.mem_cons_self) hsYa
      | cons o Om' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact ⟨[], Om', rfl, by simp [h1], rfl⟩
    | cons c C =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exfalso; apply hsYb; rw [h1, ← h2.1]; simp

/-- **Cutting along a corridor.** Starting from a stable outer dart, the corridor faces are merged into the outer
face one by one; at the far end the outer face is cut at a bridge. The two pieces are `sideB ++ P₁` and
`P₂ ++ sideA`, with derivations whose tokens are disjoint from each other and from the corridor faces. -/
theorem cut_corridor {Fc : ℕ → List (α × Bool) → Prop} (st : α × Bool → Bool)
    (hst : ∀ a, st (finv a) = st a) (hF2 : ∀ i l, Fc i l → l.countP st = 0 ∨ l.countP st = 2) :
    ∀ (n : ℕ) (D : Diag E (α × Bool)) (Ω : List (E × Bool)) (tok : E × Bool → ℕ), live D.φ = n →
      TD D finv tok Fc → Cyc D.φ D.o Ω → st (D.lab D.o) →
      ∃ (sides : List (Side α)) (P₁ P₂ : List (α × Bool)) (sEnd : α × Bool)
        (out₁ out₂ : List (FreeGroup α × List (α × Bool) × ℕ)),
        (D.o :: Ω).map D.lab = D.lab D.o :: (P₁ ++ sEnd :: P₂) ∧ st sEnd ∧
        SChain (finv (D.lab D.o)) sides sEnd ∧
        (∀ q ∈ sides, Fc q.2.2.2.2 (q.1 :: (q.2.1 ++ q.2.2.1 :: q.2.2.2.1)) ∧ q.2.1.countP st = 0 ∧
          q.2.2.2.1.countP st = 0) ∧
        FreeGroup.mk (sideB sides ++ P₁) = cval out₁ ∧ FreeGroup.mk (P₂ ++ sideA sides) = cval out₂ ∧
        TokOK D tok Fc (out₁ ++ out₂) ∧ (sides.map fun q => q.2.2.2.2).Nodup ∧
        (∀ q ∈ sides, ∃ y, Inner D D.o y ∧ tok y = q.2.2.2.2) ∧
        ∀ q ∈ sides, ∀ e ∈ out₁ ++ out₂, q.2.2.2.2 ≠ e.2.2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D Ω tok hn hD hc hst0
    set e := D.o
    by_cases hro : D.φ.SameCycle e (rev e)
    · -- the corridor is empty: cut at the edge itself
      have hrm : rev e ∈ Ω := by
        rcases List.mem_cons.1 ((hc.sameCycle_iff).1 hro) with h | h
        · exact absurd h (rev_ne e)
        · exact h
      obtain ⟨X₁, X₂, rfl⟩ := List.append_of_mem hrm
      obtain ⟨out₁, out₂, h1, h2, hok⟩ := split_pieces_tok hD hc (Perm.SameCycle.refl _ _)
      refine ⟨[], X₁.map D.lab, X₂.map D.lab, D.lab (rev e), out₁, out₂, by simp,
        by rw [hD.lab, hst]; exact hst0, ?_, by simp,
        by simpa [sideB] using h1, by simpa [sideA] using h2, hok, by simp, by simp, by simp⟩
      show D.lab (rev e) = finv (D.lab e)
      exact hD.lab e
    · obtain ⟨Y, hY⟩ := exists_cyc D.φ (rev e)
      have heg : ¬ ghost D.φ e := fun h => hro ((h.sameCycle_iff).2 (Or.inr rfl))
      have hFg : ¬ ghost D.φ (rev e) := fun h => heg ((ghost_iff_rev e).2 h)
      have hFin : Inner D D.o (rev e) := ⟨hFg, hro, hro⟩
      have hFface := hD.tk.face (rev e) Y hY hFin
      have hcount : ((rev e :: Y).map D.lab).countP st = 2 := by
        rcases hF2 _ _ hFface with h | h
        · exfalso
          have : 0 < ((rev e :: Y).map D.lab).countP st :=
            List.countP_pos_iff.2 ⟨D.lab (rev e), by simp, by rw [hD.lab, hst]; exact hst0⟩
          omega
        · exact h
      have hcY : (Y.map D.lab).countP st = 1 := by
        simp only [List.map_cons, List.countP_cons, hD.lab, hst, hst0, if_true] at hcount; omega
      obtain ⟨Ya, e₁, Yb, rfl, he₁, hYa, hYb⟩ := split_one_st D.lab Y hcY
      obtain ⟨φ', he', hg, hlive, hmerge, hnew⟩ :=
        outer_merge_tok hD hc hY (Perm.SameCycle.refl _ _) hro hFg
      have he₁m : e₁ ∈ Ω ++ (Ya ++ e₁ :: Yb) := by simp
      obtain ⟨hD', hin'⟩ := hnew e₁ he₁m
      -- the new outer face, read from `e₁`
      obtain ⟨z₀, Z₀, hz₀⟩ : ∃ z Z, Ω ++ (Ya ++ e₁ :: Yb) = z :: Z := by
        cases h : Ω ++ (Ya ++ e₁ :: Yb) with
        | nil => simp at h
        | cons z Z => exact ⟨z, Z, rfl⟩
      have hM := hmerge z₀ Z₀ hz₀
      have hc' : Cyc φ' e₁ (Yb ++ (Ω ++ Ya)) := by
        have := hM.of_append' (U := Ω ++ Ya) (y := e₁) (W := Yb) (by rw [← hz₀]; simp)
        simpa using this
      obtain ⟨sides', P₁', P₂', sEnd, out₁, out₂, hread, hsEnd, hchain, hsides, hv₁, hv₂, hok, hnd, hwit,
        hdis⟩ :=
        ih (live φ') (by omega) ⟨φ', D.lab, e₁⟩ (Yb ++ (Ω ++ Ya)) tok rfl hD' hc' he₁
      -- locate the far end on the old boundary
      have hread' : Yb.map D.lab ++ Ω.map D.lab ++ Ya.map D.lab = P₁' ++ sEnd :: P₂' := by
        simp only [List.map_cons, List.map_append, List.cons.injEq] at hread
        rw [List.append_assoc]; exact hread.2
      obtain ⟨X₁, X₂, hΩ, hP₁, hP₂⟩ := locate_st hsEnd _ _ _ _ _ hYb hYa hread'
      set q : Side α := (D.lab (rev e), Ya.map D.lab, D.lab e₁, Yb.map D.lab, tok (rev e))
      refine ⟨q :: sides', X₁, X₂, sEnd, out₁, out₂, ?_, hsEnd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.map_cons, hΩ]
      · exact ⟨hD.lab e, hchain⟩
      · intro q' hq'
        rcases List.mem_cons.1 hq' with rfl | hq'
        · refine ⟨?_, hYa, hYb⟩
          simpa [List.map_append] using hFface
        · exact hsides q' hq'
      · rw [sideB_cons, List.append_assoc, ← hP₁]; exact hv₁
      · rw [sideA_cons, ← List.append_assoc, ← hP₂]; exact hv₂
      · refine ⟨hok.1, fun x hx => ?_⟩
        obtain ⟨hf, y, hy, hyt⟩ := hok.2 x hx
        exact ⟨hf, y, (hin' y hy).1, hyt⟩
      · refine List.nodup_cons.2 ⟨fun hm => ?_, hnd⟩
        obtain ⟨q', hq', hqt⟩ := List.mem_map.1 hm
        obtain ⟨y, hy, hyt⟩ := hwit q' hq'
        obtain ⟨hyo, hyF⟩ := hin' y hy
        exact hyF (hD.tk.inj (rev e) y hFin hyo (by rw [hyt, hqt]))
      · intro q' hq'
        rcases List.mem_cons.1 hq' with rfl | hq'
        · exact ⟨rev e, hFin, rfl⟩
        · obtain ⟨y, hy, hyt⟩ := hwit q' hq'
          exact ⟨y, (hin' y hy).1, hyt⟩
      · intro q' hq' x hx
        rcases List.mem_cons.1 hq' with rfl | hq'
        · intro htk
          obtain ⟨-, y, hy, hyt⟩ := hok.2 x hx
          obtain ⟨hyo, hyF⟩ := hin' y hy
          exact hyF (hD.tk.inj (rev e) y hFin hyo (by rw [hyt]; exact htk))
        · exact hdis q' hq' x hx

end SmallCancel.Diagram
