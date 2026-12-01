import QuiverMutation.SmallCancel.Corridor.Cut
import QuiverMutation.SmallCancel.Corridor.Destroy

/-!
# The corridor walk, returning the final diagram (corridor layer, part 9)

`docs/collatz/BAND-BLUEPRINT.md`, §8. `walk_corridor`: the merge phase of `cut_corridor`. All corridor faces are
merged into the outer face; the result is a diagram whose outer face reads `σ (sideB ++ P₁) σ' (P₂ ++ sideA)`, with
both darts of the last corridor edge on the outer face. Its inner faces are the old inner faces other than the
corridor faces.
-/

namespace SmallCancel.Diagram

open Equiv

variable {E : Type*} [Fintype E] [DecidableEq E] {α : Type*} [DecidableEq α]

theorem walk_corridor {Fc : ℕ → List (α × Bool) → Prop} (st : α × Bool → Bool)
    (hst : ∀ a, st (finv a) = st a) (hF2 : ∀ i l, Fc i l → l.countP st = 0 ∨ l.countP st = 2) :
    ∀ (n : ℕ) (D : Diag E (α × Bool)) (Ω : List (E × Bool)) (tok : E × Bool → ℕ), live D.φ = n →
      TD D finv tok Fc → Cyc D.φ D.o Ω → st (D.lab D.o) →
      ∃ (sides : List (Side α)) (Df : Diag E (α × Bool)) (X₁ X₂ : List (E × Bool)) (P₁ P₂ : List (α × Bool)),
        Df.lab = D.lab ∧ TD Df finv tok Fc ∧ Cyc Df.φ Df.o (X₁ ++ rev Df.o :: X₂) ∧
        X₁.map D.lab = sideB sides ++ P₁ ∧ X₂.map D.lab = P₂ ++ sideA sides ∧
        (D.o :: Ω).map D.lab = D.lab D.o :: (P₁ ++ D.lab (rev Df.o) :: P₂) ∧ st (D.lab (rev Df.o)) ∧
        SChain (finv (D.lab D.o)) sides (D.lab (rev Df.o)) ∧
        (∀ q ∈ sides, Fc q.2.2.2.2 (q.1 :: (q.2.1 ++ q.2.2.1 :: q.2.2.2.1)) ∧ q.2.1.countP st = 0 ∧
          q.2.2.2.1.countP st = 0) ∧
        (sides.map fun q => q.2.2.2.2).Nodup ∧ (∀ q ∈ sides, ∃ y, Inner D D.o y ∧ tok y = q.2.2.2.2) ∧
        ∀ y, Inner Df Df.o y → Inner D D.o y ∧ ∀ q ∈ sides, tok y ≠ q.2.2.2.2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D Ω tok hn hD hc hst0
    set e := D.o
    by_cases hro : D.φ.SameCycle e (rev e)
    · have hrm : rev e ∈ Ω := by
        rcases List.mem_cons.1 ((hc.sameCycle_iff).1 hro) with h | h
        · exact absurd h (rev_ne e)
        · exact h
      obtain ⟨X₁, X₂, rfl⟩ := List.append_of_mem hrm
      refine ⟨[], D, X₁, X₂, X₁.map D.lab, X₂.map D.lab, rfl, hD, hc, by simp [sideB], by simp [sideA],
        by simp [e], by rw [hD.lab, hst]; exact hst0, hD.lab e, by simp, by simp, by simp, fun y hy => ⟨hy, by simp⟩⟩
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
      obtain ⟨z₀, Z₀, hz₀⟩ : ∃ z Z, Ω ++ (Ya ++ e₁ :: Yb) = z :: Z := by
        cases h : Ω ++ (Ya ++ e₁ :: Yb) with
        | nil => simp at h
        | cons z Z => exact ⟨z, Z, rfl⟩
      have hM := hmerge z₀ Z₀ hz₀
      have hc' : Cyc φ' e₁ (Yb ++ (Ω ++ Ya)) := by
        have := hM.of_append' (U := Ω ++ Ya) (y := e₁) (W := Yb) (by rw [← hz₀]; simp)
        simpa using this
      obtain ⟨sides', Df, X₁, X₂, P₁', P₂', hlab, hDf, hcf, hX₁, hX₂, hread, hsEnd, hchain, hsides, hnd, hwit,
        hinner⟩ := ih (live φ') (by omega) ⟨φ', D.lab, e₁⟩ (Yb ++ (Ω ++ Ya)) tok rfl hD' hc' he₁
      have hread' : Yb.map D.lab ++ Ω.map D.lab ++ Ya.map D.lab = P₁' ++ D.lab (rev Df.o) :: P₂' := by
        simp only [List.map_cons, List.map_append, List.cons.injEq] at hread
        rw [List.append_assoc]; exact hread.2
      dsimp only at hsEnd hread hchain
      obtain ⟨X₁', X₂', hΩ, hP₁, hP₂⟩ := locate_st hsEnd _ _ _ _ _ hYb hYa hread'
      set q : Side α := (D.lab (rev e), Ya.map D.lab, D.lab e₁, Yb.map D.lab, tok (rev e))
      refine ⟨q :: sides', Df, X₁, X₂, X₁', X₂', hlab, hDf, hcf, ?_, ?_, ?_, hsEnd, ⟨hD.lab e, hchain⟩, ?_, ?_,
        ?_, ?_⟩
      · rw [hX₁, sideB_cons, List.append_assoc, ← hP₁]
      · rw [hX₂, sideA_cons, ← List.append_assoc, ← hP₂]
      · rw [List.map_cons, hΩ]
      · intro q' hq'
        rcases List.mem_cons.1 hq' with rfl | hq'
        · refine ⟨?_, hYa, hYb⟩
          simpa [List.map_append] using hFface
        · exact hsides q' hq'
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
      · intro y hy
        obtain ⟨hy1, hy2⟩ := hinner y hy
        obtain ⟨hyo, hyF⟩ := hin' y hy1
        refine ⟨hyo, fun q' hq' htk => ?_⟩
        rcases List.mem_cons.1 hq' with rfl | hq'
        · exact hyF (hD.tk.inj (rev e) y hFin hyo htk.symm)
        · exact hy2 q' hq' htk

/-! ### Regluing along a corridor -/

theorem cval_cons (e : FreeGroup α × List (α × Bool) × ℕ) (o : List (FreeGroup α × List (α × Bool) × ℕ)) :
    cval (e :: o) = e.1 * (FreeGroup.mk e.2.1)⁻¹ * e.1⁻¹ * cval o := by
  simp [cval]

theorem mk_finv_single (x : α × Bool) : FreeGroup.mk [finv x] = (FreeGroup.mk [x])⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [FreeGroup.mul_mk]; exact mk_pair x)

/-- **Regluing**: the word read around a corridor is a product of the corridor relators and conjugates of the two
pieces, for any arcs `P₁`, `P₂`. -/
theorem reglue : ∀ (sides : List (Side α)) (x sEnd : α × Bool), SChain (finv x) sides sEnd →
    ∃ (C : List (FreeGroup α × List (α × Bool) × ℕ)) (g₁ g₂ : FreeGroup α),
      C.map (fun e => e.2.2) = sides.map (fun q => q.2.2.2.2) ∧
      (∀ e ∈ C, ∃ q ∈ sides, e.2.1 = q.1 :: (q.2.1 ++ q.2.2.1 :: q.2.2.2.1) ∧ e.2.2 = q.2.2.2.2) ∧
      ∀ P₁ P₂ : List (α × Bool), FreeGroup.mk (x :: (P₁ ++ sEnd :: P₂)) =
        cval C * (g₁ * FreeGroup.mk (sideB sides ++ P₁) * g₁⁻¹) *
          (g₂ * FreeGroup.mk (P₂ ++ sideA sides) * g₂⁻¹)
  | [], x, sEnd, h => by
    simp only [SChain] at h
    subst h
    refine ⟨[], FreeGroup.mk [x], 1, rfl, by simp, fun P₁ P₂ => ?_⟩
    simp only [sideB, sideA, List.reverse_nil, List.map_nil, List.flatten_nil, List.nil_append,
      List.append_nil, cval, List.prod_nil, one_mul, inv_one, mul_one]
    rw [show x :: (P₁ ++ finv x :: P₂) = [x] ++ P₁ ++ [finv x] ++ P₂ by simp, ← FreeGroup.mul_mk,
      ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mk_finv_single]
  | q :: l, x, sEnd, h => by
    obtain ⟨hq, hl⟩ := h
    obtain ⟨C', g₁', g₂', hCt, hCf, hC⟩ := reglue l q.2.2.1 sEnd hl
    refine ⟨(FreeGroup.mk [x], q.1 :: (q.2.1 ++ q.2.2.1 :: q.2.2.2.1), q.2.2.2.2) ::
        C'.map (fun e => (FreeGroup.mk q.2.1 * e.1, e.2.1, e.2.2)),
      FreeGroup.mk q.2.1 * g₁', FreeGroup.mk q.2.1 * g₂', ?_, ?_, fun P₁ P₂ => ?_⟩
    · simp [List.map_map, Function.comp_def, hCt]
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨q, List.mem_cons_self, rfl, rfl⟩
      · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
        obtain ⟨q', hq', h1, h2⟩ := hCf e' he'
        exact ⟨q', List.mem_cons_of_mem _ hq', h1, h2⟩
    · have e1 := hC (q.2.2.2.1 ++ P₁) (P₂ ++ q.2.1)
      rw [cval_cons, cval_conj]
      rw [sideB_cons, sideA_cons, hq]
      have hmid : FreeGroup.mk (x :: (P₁ ++ sEnd :: P₂)) =
          FreeGroup.mk [x] * (FreeGroup.mk (finv x :: (q.2.1 ++ q.2.2.1 :: q.2.2.2.1)))⁻¹ * (FreeGroup.mk [x])⁻¹ *
            (FreeGroup.mk q.2.1 * FreeGroup.mk (q.2.2.1 :: (q.2.2.2.1 ++ P₁ ++ sEnd :: (P₂ ++ q.2.1))) * (FreeGroup.mk q.2.1)⁻¹) := by
        rw [show x :: (P₁ ++ sEnd :: P₂) = [x] ++ P₁ ++ [sEnd] ++ P₂ by simp,
          show finv x :: (q.2.1 ++ q.2.2.1 :: q.2.2.2.1) = [finv x] ++ q.2.1 ++ [q.2.2.1] ++ q.2.2.2.1 by simp,
          show q.2.2.1 :: (q.2.2.2.1 ++ P₁ ++ sEnd :: (P₂ ++ q.2.1)) = [q.2.2.1] ++ q.2.2.2.1 ++ P₁ ++ [sEnd] ++ P₂ ++ q.2.1 by simp]
        simp only [← FreeGroup.mul_mk, mk_finv_single]
        group
      rw [hmid, show q.2.2.2.1 ++ P₁ ++ sEnd :: (P₂ ++ q.2.1) = (q.2.2.2.1 ++ P₁) ++ sEnd :: (P₂ ++ q.2.1) by simp, e1]
      simp only [List.append_assoc]
      group

/-! ### The piece diagram after the final cut -/

theorem isChain_congr_mem {D : Type*} {R S : D → D → Prop} :
    ∀ (l : List D), (∀ a ∈ l, ∀ b, R a b → S a b) → l.IsChain R → l.IsChain S
  | [], _, _ => List.IsChain.nil
  | [a], _, _ => List.IsChain.singleton a
  | a :: b :: l, h, hc => by
    rw [List.isChain_cons_cons] at hc ⊢
    exact ⟨h a List.mem_cons_self b hc.1,
      isChain_congr_mem (b :: l) (fun x hx => h x (List.mem_cons_of_mem _ hx)) hc.2⟩

theorem Cyc.of_agree {π π' : Perm (E × Bool)} {y : E × Bool} {C : List (E × Bool)} (h : Cyc π y C)
    (hag : ∀ w ∈ y :: C, π' w = π w) : Cyc π' y C := by
  refine ⟨h.nodup, isChain_congr_mem _ (fun a ha b hab => ?_) h.2⟩
  have ha' : a ∈ y :: C := by
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton] at ha ⊢
    tauto
  rw [hag a ha']; exact hab

/-- The token invariant for a new diagram whose inner faces are old inner faces. -/
theorem tokinv_of {D : Diag E (α × Bool)} {tok : E × Bool → ℕ} {Fc : ℕ → List (α × Bool) → Prop}
    (hD : TD D finv tok Fc) {φ' : Perm (E × Bool)} (he' : Euler φ') {o' : E × Bool}
    (h1 : ∀ y, ¬ ghost φ' y → ¬ φ'.SameCycle o' y →
      (∀ C₀, Cyc D.φ y C₀ → Cyc φ' y C₀) ∧ Inner D D.o y) :
    TD ⟨φ', D.lab, o'⟩ finv tok Fc ∧ ∀ y, Inner ⟨φ', D.lab, o'⟩ o' y → Inner D D.o y := by
  refine ⟨⟨he', hD.lab, ⟨fun z w hz hzw => ?_, fun z C hz hin => ?_, fun z z' hz hz' hzz => ?_⟩⟩,
    fun y hy => (h1 y hy.1 hy.2.1).2⟩
  · obtain ⟨C₀, h0⟩ := exists_cyc D.φ z
    obtain ⟨hk, hin⟩ := h1 z hz.1 hz.2.1
    exact hD.tk.const z w hin ((h0.sameCycle_iff).2 (((hk C₀ h0).sameCycle_iff).1 hzw))
  · obtain ⟨C₀, h0⟩ := exists_cyc D.φ z
    obtain ⟨hk, hin'⟩ := h1 z hin.1 hin.2.1
    rw [hz.unique (hk C₀ h0)]
    exact hD.tk.face z C₀ h0 hin'
  · obtain ⟨C₀, h0⟩ := exists_cyc D.φ z
    obtain ⟨hk, hin⟩ := h1 z hz.1 hz.2.1
    obtain ⟨-, hin'⟩ := h1 z' hz'.1 hz'.2.1
    exact ((hk C₀ h0).sameCycle_iff).2 ((h0.sameCycle_iff).1 (hD.tk.inj z z' hin hin' hzz))

/-- **The final cut, keeping the first piece as a diagram.** -/
theorem final_split {Fc : ℕ → List (α × Bool) → Prop} {D : Diag E (α × Bool)} {tok : E × Bool → ℕ}
    (hD : TD D finv tok Fc) {X₁ X₂ : List (E × Bool)} (hc : Cyc D.φ D.o (X₁ ++ rev D.o :: X₂))
    (hX₁ : X₁ ≠ []) :
    ∃ (D₁ : Diag E (α × Bool)) (Ω₁ : List (E × Bool)) (out₂ : List (FreeGroup α × List (α × Bool) × ℕ)),
      D₁.lab = D.lab ∧ TD D₁ finv tok Fc ∧ Cyc D₁.φ D₁.o Ω₁ ∧ D₁.o :: Ω₁ = X₁ ∧
      FreeGroup.mk (X₂.map D.lab) = cval out₂ ∧ TokOK D tok Fc out₂ ∧
      ∀ y, Inner D₁ D₁.o y → Inner D D.o y ∧ ∀ e ∈ out₂, tok y ≠ e.2.2 := by
  set e := D.o
  have hmem : ∀ y, D.φ.SameCycle D.o y ↔ y ∈ e :: (X₁ ++ rev e :: X₂) := fun y =>
    ⟨fun h => (hc.sameCycle_iff).1 h, fun h => (hc.sameCycle_iff).2 h⟩
  obtain ⟨x₁, B₁, rfl⟩ : ∃ x B, X₁ = x :: B := by
    cases X₁ with
    | nil => exact absurd rfl hX₁
    | cons x B => exact ⟨x, B, rfl⟩
  by_cases hX₂ : X₂ = []
  · subst hX₂
    obtain ⟨φ', he', hg, hkeep, -, hcontr⟩ := removeEdge_spec e hD.euler
    have hcx := hcontr (x₁ :: B₁) [] hc x₁ B₁ (by simp)
    obtain ⟨hT, hin⟩ := tokinv_of (o' := x₁) hD he' (fun y hyg hyn => by
      have hout : ¬ D.φ.SameCycle D.o y := by
        intro hy
        rw [hmem] at hy
        have hy' : y = e ∨ y ∈ x₁ :: B₁ ∨ y = rev e := by
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy ⊢; tauto
        rcases hy' with rfl | h | rfl
        · exact hyg hg
        · exact hyn ((hcx.sameCycle_iff).2 h)
        · exact hyg hg.rev_ghost
      have hk : ∀ C₀, Cyc D.φ y C₀ → Cyc φ' y C₀ := fun C₀ h0 =>
        hkeep y C₀ h0 (fun h => hout ((hmem e).2 List.mem_cons_self |>.trans ((h0.sameCycle_iff).2 h).symm))
          (fun h => hout (((hmem (rev e)).2 (by simp)).trans ((h0.sameCycle_iff).2 h).symm))
      refine ⟨hk, fun hgy => hyg ?_, hout, hout⟩
      exact (hk _ hgy.cyc).ghost)
    exact ⟨⟨φ', D.lab, x₁⟩, B₁, [], rfl, hT, hcx, rfl, rfl, by simp [TokOK],
      fun y hy => ⟨hin y hy, by simp⟩⟩
  · obtain ⟨x₂, B₂, rfl⟩ : ∃ x B, X₂ = x :: B := by
      cases X₂ with
      | nil => exact absurd rfl hX₂
      | cons x B => exact ⟨x, B, rfl⟩
    obtain ⟨φ', he', hg, hc₁, hc₂, hkeep, -, hdisc⟩ := split_spec hD.euler hc
    have hk : ∀ y C, Cyc D.φ y C → ¬ D.φ.SameCycle D.o y → Cyc φ' y C := by
      intro y C hy hno
      refine hkeep y C hy (fun h => hno ?_)
      exact ((hmem e).2 List.mem_cons_self).trans ((hy.sameCycle_iff).2 h).symm
    -- the second piece as a derivation
    have hsplit4 : ∀ y, D.φ.SameCycle D.o y → y = e ∨ y ∈ x₁ :: B₁ ∨ y = rev e ∨ y ∈ x₂ :: B₂ := by
      intro y hy
      rw [hmem] at hy
      simp only [List.mem_cons, List.mem_append] at hy ⊢; tauto
    obtain ⟨hT₂, hin₂⟩ := comptok_of hD hk (z := x₂) (fun y hyg hyc hyn hy => by
      rcases hsplit4 y hy with rfl | h | rfl | h
      · exact hyg hg
      · exact hdisc ((compSetoid φ' rev).trans (compSetoid_of_sameCycle ((hc₁.sameCycle_iff).2 h))
          ((compSetoid φ' rev).symm hyc))
      · exact hyg hg.rev_ghost
      · exact hyn ((hc₂.sameCycle_iff).2 h))
    obtain ⟨out₂, hv₂, hn₂, hp₂⟩ := converse_tok _ φ' D.lab x₂ B₂ tok rfl he' hD.lab hc₂ hT₂
    -- destroy the second component
    set S : E × Bool → Prop := fun w => compSetoid φ' rev x₂ w
    have hS : ∀ w, S w ↔ S (φ' w) := fun w =>
      ⟨fun h => (compSetoid φ' rev).trans h (Relation.EqvGen.rel _ _ (Or.inl rfl)),
        fun h => (compSetoid φ' rev).trans h ((compSetoid φ' rev).symm (Relation.EqvGen.rel _ _ (Or.inl rfl)))⟩
    have hSr : ∀ w, S w ↔ S (rev w) := fun w =>
      ⟨fun h => (compSetoid φ' rev).trans h (compSetoid_rho w),
        fun h => (compSetoid φ' rev).trans h ((compSetoid φ' rev).symm (compSetoid_rho w))⟩
    classical
    obtain ⟨φ'', he'', hgS, hout''⟩ := destroy_set _ φ' S rfl hS hSr he'
    have hagree : ∀ y, ¬ S y → ∀ C, Cyc φ' y C → Cyc φ'' y C := by
      intro y hy C hC
      refine hC.of_agree fun w hw => hout'' w fun hw' => hy ?_
      exact (compSetoid φ' rev).trans hw' ((compSetoid φ' rev).symm
        (compSetoid_of_sameCycle ((hC.sameCycle_iff).2 hw)))
    have hc₁' : Cyc φ'' x₁ B₁ := hagree x₁ (fun h => hdisc ((compSetoid φ' rev).symm h)) B₁ hc₁
    have hS1 : ∀ y, ¬ ghost φ'' y → ¬ S y := fun y hyg hy => hyg (hgS y hy)
    obtain ⟨hT, hin⟩ := tokinv_of (o' := x₁) hD he'' (fun y hyg hyn => by
      have hyS := hS1 y hyg
      have hyg' : ¬ ghost φ' y := fun hg' => hyg ((hagree y hyS _ hg'.cyc).ghost)
      have hout : ¬ D.φ.SameCycle D.o y := by
        intro hy
        rcases hsplit4 y hy with rfl | h | rfl | h
        · exact hyg' hg
        · exact hyn ((hc₁'.sameCycle_iff).2 h)
        · exact hyg' hg.rev_ghost
        · exact hyS (compSetoid_of_sameCycle ((hc₂.sameCycle_iff).2 h))
      have hkk : ∀ C₀, Cyc D.φ y C₀ → Cyc φ'' y C₀ := fun C₀ h0 => hagree y hyS C₀ (hk y C₀ h0 hout)
      refine ⟨hkk, fun hgy => hyg ?_, hout, hout⟩
      exact (hkk _ hgy.cyc).ghost)
    refine ⟨⟨φ'', D.lab, x₁⟩, B₁, out₂, rfl, hT, hc₁', rfl, hv₂, ⟨hn₂, fun q hq => ?_⟩, fun y hy => ?_⟩
    · obtain ⟨hf, z, hzg, hzc, hzn, hzt⟩ := hp₂ q hq
      exact ⟨hf, z, hin₂ z hzg hzc hzn, hzt⟩
    · refine ⟨hin y hy, fun q hq htk => ?_⟩
      obtain ⟨-, z, hzg, hzc, hzn, hzt⟩ := hp₂ q hq
      have hyin := hin y hy
      have hzin := hin₂ z hzg hzc hzn
      have hsc := hD.tk.inj y z hyin hzin (by rw [htk, hzt])
      obtain ⟨C₀, h0⟩ := exists_cyc D.φ y
      have hsc' : φ'.SameCycle y z := ((hk y C₀ h0 hyin.2.1).sameCycle_iff).2 ((h0.sameCycle_iff).1 hsc)
      exact hS1 y hy.1 ((compSetoid φ' rev).trans hzc ((compSetoid φ' rev).symm (compSetoid_of_sameCycle hsc')))

end SmallCancel.Diagram
