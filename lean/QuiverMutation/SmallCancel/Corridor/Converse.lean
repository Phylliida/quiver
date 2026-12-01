import QuiverMutation.SmallCancel.Corridor.FoldTok
import QuiverMutation.SmallCancel.Diagram.Remove

/-!
# The converse van Kampen lemma with tokens (corridor layer, part 6)

`docs/collatz/BAND-BLUEPRINT.md`, §8.

* `tree_trivial`: in a planar map, a face closed under `rev` (a tree component) reads `1` in the free group
  (spurs are contracted; a bridge with both arcs nonempty is deleted, which disconnects by `split_spec`).
* `converse_tok`: the reading of a face `Z` is a product of conjugates of the inverses of the readings of the other
  faces of its component, one factor per face, with distinct tokens.
-/

namespace SmallCancel.Diagram

open Equiv

variable {E : Type*} [Fintype E] [DecidableEq E] {α : Type*} [DecidableEq α]

theorem mk_cons_finv (x : α × Bool) (l : List (α × Bool)) :
    FreeGroup.mk (x :: finv x :: l) = FreeGroup.mk l := by
  rw [show x :: finv x :: l = [x, finv x] ++ l from rfl, ← FreeGroup.mul_mk, mk_pair, one_mul]

/-- **A face closed under `rev` reads `1`.** -/
theorem tree_trivial : ∀ (n : ℕ) (φ : Perm (E × Bool)) (lab : E × Bool → α × Bool) (z : E × Bool)
    (ZL : List (E × Bool)), ZL.length = n → Euler φ → (∀ d, lab (rev d) = finv (lab d)) → Cyc φ z ZL →
    (∀ w ∈ z :: ZL, rev w ∈ z :: ZL) → FreeGroup.mk ((z :: ZL).map lab) = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro φ lab z ZL hn he hlab hZ hcl
    have hnd := hZ.nodup
    have hrz : rev z ∈ ZL := by
      rcases List.mem_cons.1 (hcl z List.mem_cons_self) with h | h
      · exact absurd h (rev_ne z)
      · exact h
    obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hrz
    have hcl' : ∀ w ∈ A₁ ++ A₂, rev w ∈ A₁ ++ A₂ := by
      intro w hw
      have h1 := hcl w (by simp only [List.mem_cons, List.mem_append] at hw ⊢; tauto)
      have hw1 : w ≠ z := by
        intro e; subst e; rw [List.nodup_cons] at hnd; exact hnd.1 (by
          simp only [List.mem_append] at hw ⊢; tauto)
      have hw2 : w ≠ rev z := by
        intro e; subst e
        have := (List.nodup_cons.1 hnd).2
        rw [List.nodup_middle, List.nodup_cons] at this
        exact this.1 hw
      have h2 : rev w ≠ z := fun e => hw2 (by rw [← e, rev_rev])
      have h3 : rev w ≠ rev z := fun e => hw1 (by rw [← rev_rev w, e, rev_rev])
      simp only [List.mem_cons, List.mem_append] at h1 ⊢
      rcases h1 with h | h | h | h
      · exact absurd h h2
      · exact Or.inl h
      · exact absurd h h3
      · exact Or.inr h
    obtain ⟨φ', he', -, -, -, hcontr⟩ := removeEdge_spec z he
    have hrd : lab (rev z) = finv (lab z) := hlab z
    by_cases h1 : A₁ = []
    · subst h1
      cases hA2 : A₂ with
      | nil => simp [hrd, mk_pair]
      | cons x X =>
        have hc' := hcontr [] A₂ hZ x X (by simp [hA2])
        have := ih X.length (by simp [hA2] at hn; omega) φ' lab x X rfl he' hlab hc' (by
          intro w hw; have := hcl' w (by simpa [hA2] using hw); simpa [hA2] using this)
        simp only [List.nil_append, List.map_cons, hA2] at this ⊢
        rw [hrd, mk_cons_finv]; exact this
    · by_cases h2 : A₂ = []
      · subst h2
        obtain ⟨x, X, hA1⟩ : ∃ x X, A₁ = x :: X := by
          cases A₁ with
          | nil => exact absurd rfl h1
          | cons x X => exact ⟨x, X, rfl⟩
        have hc' := hcontr A₁ [] hZ x X (by simp [hA1])
        have := ih X.length (by simp [hA1] at hn; omega) φ' lab x X rfl he' hlab hc' (by
          intro w hw; have := hcl' w (by simpa [hA1] using hw); simpa [hA1] using this)
        rw [← hA1] at this
        simp only [List.append_nil, List.map_cons, List.map_append, List.map_nil]
        rw [show lab z :: (A₁.map lab ++ [lab (rev z)]) = [lab z] ++ A₁.map lab ++ [lab (rev z)] by simp,
          ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, this, mul_one, hrd, FreeGroup.mul_mk]
        simp [mk_pair]
      · obtain ⟨h₁, B₁, rfl⟩ : ∃ h₁ B₁, A₁ = h₁ :: B₁ := by
          cases A₁ with
          | nil => exact absurd rfl h1
          | cons x X => exact ⟨x, X, rfl⟩
        obtain ⟨h₂, B₂, rfl⟩ : ∃ h₂ B₂, A₂ = h₂ :: B₂ := by
          cases A₂ with
          | nil => exact absurd rfl h2
          | cons x X => exact ⟨x, X, rfl⟩
        obtain ⟨φ₂, he₂, -, hc₁, hc₂, -, -, hdisc⟩ := split_spec he hZ
        have hside : ∀ w ∈ h₁ :: B₁, rev w ∈ h₁ :: B₁ := by
          intro w hw
          rcases List.mem_append.1 (hcl' w (List.mem_append_left _ hw)) with h | h
          · exact h
          · exfalso; apply hdisc
            have a1 : compSetoid φ₂ rev h₁ w := compSetoid_of_sameCycle ((hc₁.sameCycle_iff).2 hw)
            have a2 : compSetoid φ₂ rev w (rev w) := compSetoid_rho w
            have a3 : compSetoid φ₂ rev (rev w) h₂ :=
              (compSetoid φ₂ rev).symm (compSetoid_of_sameCycle ((hc₂.sameCycle_iff).2 h))
            exact (compSetoid φ₂ rev).trans a1 ((compSetoid φ₂ rev).trans a2 a3)
        have hside2 : ∀ w ∈ h₂ :: B₂, rev w ∈ h₂ :: B₂ := by
          intro w hw
          rcases List.mem_append.1 (hcl' w (List.mem_append_right _ hw)) with h | h
          · exfalso; apply hdisc
            have a1 : compSetoid φ₂ rev h₂ w := compSetoid_of_sameCycle ((hc₂.sameCycle_iff).2 hw)
            have a2 : compSetoid φ₂ rev w (rev w) := compSetoid_rho w
            have a3 : compSetoid φ₂ rev (rev w) h₁ :=
              (compSetoid φ₂ rev).symm (compSetoid_of_sameCycle ((hc₁.sameCycle_iff).2 h))
            exact (compSetoid φ₂ rev).symm ((compSetoid φ₂ rev).trans a1 ((compSetoid φ₂ rev).trans a2 a3))
          · exact h
        have e1 := ih B₁.length (by simp at hn; omega) φ₂ lab h₁ B₁ rfl he₂ hlab hc₁ hside
        have e2 := ih B₂.length (by simp at hn; omega) φ₂ lab h₂ B₂ rfl he₂ hlab hc₂ hside2
        rw [show z :: (h₁ :: B₁ ++ rev z :: h₂ :: B₂) = [z] ++ (h₁ :: B₁) ++ [rev z] ++ (h₂ :: B₂) by simp,
          List.map_append, List.map_append, List.map_append, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
          ← FreeGroup.mul_mk, e1, e2, mul_one, mul_one, FreeGroup.mul_mk]
        simp [hrd, mk_pair]

/-! ### The converse van Kampen lemma -/

theorem Cyc.apply_eq {π π' : Perm (E × Bool)} {x : E × Bool} {C : List (E × Bool)} (h : Cyc π x C)
    (h' : Cyc π' x C) : π x = π' x := by
  cases C with
  | nil => rw [h.apply_self, h'.apply_self]
  | cons y C => rw [h.apply_head, h'.apply_head]

theorem compSetoid_le_of_step {φ φ' : Perm (E × Bool)} (h : ∀ x, compSetoid φ rev x (φ' x)) :
    compSetoid φ' rev ≤ compSetoid φ rev := by
  intro a b hab
  induction hab with
  | rel a b h' =>
    rcases h' with h' | h'
    · rw [← h']; exact h a
    · rw [← h']; exact compSetoid_rho a
  | refl => exact (compSetoid φ rev).refl _
  | symm _ _ _ ih => exact (compSetoid φ rev).symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact (compSetoid φ rev).trans ih1 ih2

variable {A : Type*}

/-- Tokens on the faces of the component of `z`, other than the face of `z`. -/
structure CompTok (φ : Perm (E × Bool)) (lab : E × Bool → A) (z : E × Bool) (tok : E × Bool → ℕ)
    (Fc : ℕ → List A → Prop) : Prop where
  face : ∀ y C, Cyc φ y C → ¬ ghost φ y → compSetoid φ rev z y → ¬ φ.SameCycle z y →
    (∀ w ∈ y :: C, tok w = tok y) ∧ Fc (tok y) ((y :: C).map lab)
  inj : ∀ y y', ¬ ghost φ y → compSetoid φ rev z y → ¬ φ.SameCycle z y → ¬ ghost φ y' →
    compSetoid φ rev z y' → ¬ φ.SameCycle z y' → tok y = tok y' → φ.SameCycle y y'

/-- The value of a list of conjugated inverse face readings. -/
def cval (out : List (FreeGroup α × List (α × Bool) × ℕ)) : FreeGroup α :=
  (out.map fun e => e.1 * (FreeGroup.mk e.2.1)⁻¹ * e.1⁻¹).prod

theorem cval_append (o₁ o₂ : List (FreeGroup α × List (α × Bool) × ℕ)) :
    cval (o₁ ++ o₂) = cval o₁ * cval o₂ := by simp [cval]

theorem cval_conj (g : FreeGroup α) (o : List (FreeGroup α × List (α × Bool) × ℕ)) :
    cval (o.map fun e => (g * e.1, e.2.1, e.2.2)) = g * cval o * g⁻¹ := by
  induction o with
  | nil => simp [cval]
  | cons e o ih =>
    simp only [List.map_cons, cval, List.prod_cons] at ih ⊢
    rw [ih]; group

/-- **The converse van Kampen lemma with tokens.** -/
theorem converse_tok {Fc : ℕ → List (α × Bool) → Prop} :
    ∀ (n : ℕ) (φ : Perm (E × Bool)) (lab : E × Bool → α × Bool) (z : E × Bool) (ZL : List (E × Bool))
      (tok : E × Bool → ℕ), live φ = n → Euler φ → (∀ d, lab (rev d) = finv (lab d)) → Cyc φ z ZL →
      CompTok φ lab z tok Fc →
      ∃ out : List (FreeGroup α × List (α × Bool) × ℕ),
        FreeGroup.mk ((z :: ZL).map lab) = cval out ∧ (out.map fun e => e.2.2).Nodup ∧
        ∀ e ∈ out, Fc e.2.2 e.2.1 ∧ ∃ y, ¬ ghost φ y ∧ compSetoid φ rev z y ∧ ¬ φ.SameCycle z y ∧
          tok y = e.2.2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro φ lab z ZL tok hn he hlab hZ hT
    -- a ghost reads `1`
    by_cases hzg : ghost φ z
    · refine ⟨[], ?_, by simp, by simp⟩
      rw [hZ.unique hzg.cyc]
      simp [cval, hlab, mk_pair]
    by_cases hopen : ∃ d ∈ z :: ZL, rev d ∉ z :: ZL
    · obtain ⟨d, hd, hrd⟩ := hopen
      obtain ⟨U, W, hUW⟩ := List.append_of_mem hd
      have hX : Cyc φ d (W ++ U) := hZ.of_append' hUW
      obtain ⟨Y, hY⟩ := exists_cyc φ (rev d)
      have hzd : φ.SameCycle z d := (hZ.sameCycle_iff).2 hd
      have hne : ¬ φ.SameCycle d (rev d) := fun h => hrd ((hZ.sameCycle_iff).1 (hzd.trans h))
      have hdg : ¬ ghost φ d := fun h => hzg ((ghost_comp (compSetoid_of_sameCycle hzd)).2 h)
      have hFg : ¬ ghost φ (rev d) := fun h => hdg ((ghost_iff_rev d).2 h)
      have hFc : compSetoid φ rev z (rev d) := (compSetoid φ rev).trans (compSetoid_of_sameCycle hzd)
        (compSetoid_rho d)
      have hFn : ¬ φ.SameCycle z (rev d) := fun h => hrd ((hZ.sameCycle_iff).1 h)
      obtain ⟨hFtok, hFface⟩ := hT.face (rev d) Y hY hFg hFc hFn
      obtain ⟨φ', he', hgd, hmerge, hkeep⟩ := deleteEdge_spec hX hY hne he
      -- the reading identity
      set x := lab d
      have hrot : FreeGroup.mk ((z :: ZL).map lab) =
          FreeGroup.mk (U.map lab) * (FreeGroup.mk [x] * FreeGroup.mk ((W ++ U).map lab)) *
            (FreeGroup.mk (U.map lab))⁻¹ := by
        rw [hUW, List.map_append, ← FreeGroup.mul_mk,
          show (d :: W).map lab = [x] ++ W.map lab by simp [x], ← FreeGroup.mul_mk, List.map_append,
          ← FreeGroup.mul_mk]
        group
      have hfx : FreeGroup.mk [finv x] = (FreeGroup.mk [x])⁻¹ :=
        eq_inv_of_mul_eq_one_right (by rw [FreeGroup.mul_mk]; exact mk_pair x)
      have hFr : (rev d :: Y).map lab = [finv x] ++ Y.map lab := by simp [hlab d, x]
      by_cases hXY : W ++ U ++ Y = []
      · simp only [List.append_eq_nil_iff] at hXY
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hXY
        refine ⟨[(1, (rev d :: []).map lab, tok (rev d))], ?_, by simp, ?_⟩
        · rw [hrot]
          have h1 : (FreeGroup.mk ([] : List (α × Bool))) = 1 := rfl
          simp only [cval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.append_nil,
            hlab d, h1, inv_inv, one_mul, mul_one, inv_one]
          show FreeGroup.mk [x] = (FreeGroup.mk [finv x])⁻¹
          rw [hfx, inv_inv]
        · intro e he
          simp only [List.mem_singleton] at he; subst he
          exact ⟨by simpa using hFface, rev d, hFg, hFc, hFn, rfl⟩
      obtain ⟨m, MM, hm⟩ : ∃ m MM, W ++ U ++ Y = m :: MM := by
        cases h : W ++ U ++ Y with
        | nil => exact absurd h hXY
        | cons m MM => exact ⟨m, MM, rfl⟩
      have hM := hmerge m MM hm
      -- the old faces through `Z ∪ F`
      have hZF : ∀ w, w ∈ d :: (W ++ U) ∨ w ∈ rev d :: Y → compSetoid φ rev z w := by
        intro w hw
        rcases hw with hw | hw
        · exact compSetoid_of_sameCycle (hzd.trans ((hX.sameCycle_iff).2 hw))
        · exact (compSetoid φ rev).trans hFc (compSetoid_of_sameCycle ((hY.sameCycle_iff).2 hw))
      have hmemM : ∀ w, w ∈ m :: MM ↔ w ∈ W ++ U ++ Y := fun w => by rw [hm]
      -- outside `Z ∪ F` the old cycles are kept
      have hout : ∀ y, y ∉ d :: (W ++ U) → y ∉ rev d :: Y → ∀ C₀, Cyc φ y C₀ → Cyc φ' y C₀ := by
        intro y h1 h2 C₀ h0
        refine hkeep y C₀ h0 fun w hw => ⟨fun h' => h1 ?_, fun h' => h2 ?_⟩
        · exact (hX.sameCycle_iff).1 (((hX.sameCycle_iff).2 h').trans ((h0.sameCycle_iff).2 hw).symm)
        · exact (hY.sameCycle_iff).1 (((hY.sameCycle_iff).2 h').trans ((h0.sameCycle_iff).2 hw).symm)
      have hle : compSetoid φ' rev ≤ compSetoid φ rev := by
        refine compSetoid_le_of_step fun w => ?_
        by_cases hw : w ∈ d :: (W ++ U) ∨ w ∈ rev d :: Y
        · have hw' : φ' w ∈ d :: (W ++ U) ∨ φ' w ∈ rev d :: Y := by
            have hcases : w = d ∨ w = rev d ∨ w ∈ m :: MM := by
              rw [hmemM]; simp only [List.mem_cons, List.mem_append] at hw ⊢; tauto
            rcases hcases with rfl | rfl | hwM
            · right; rw [hgd.1]; exact List.mem_cons_self
            · left; rw [hgd.2]; exact List.mem_cons_self
            · have := (hmemM _).1 (hM.closed w hwM)
              simp only [List.mem_cons, List.mem_append] at this ⊢; tauto
          exact (compSetoid φ rev).trans ((compSetoid φ rev).symm (hZF w hw)) (hZF _ hw')
        · push_neg at hw
          obtain ⟨C₀, h0⟩ := exists_cyc φ w
          rw [← (h0.apply_eq (hout w hw.1 hw.2 C₀ h0))]
          exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      have hmz : compSetoid φ rev z m := hZF m (by
        have := (hmemM m).1 List.mem_cons_self
        simp only [List.mem_cons, List.mem_append] at this ⊢; tauto)
      -- a face of the new diagram away from `m` is an old face
      have hold : ∀ y C, Cyc φ' y C → ¬ ghost φ' y → compSetoid φ' rev m y → ¬ φ'.SameCycle m y →
          Cyc φ y C ∧ ¬ ghost φ y ∧ compSetoid φ rev z y ∧ ¬ φ.SameCycle z y := by
        intro y C hy hyg hym hyn
        have h1 : y ∉ d :: (W ++ U) := by
          intro h'
          rcases List.mem_cons.1 h' with rfl | h'
          · exact hyg hgd
          · exact hyn ((hM.sameCycle_iff).2 ((hmemM y).2 (List.mem_append_left _ h')))
        have h2 : y ∉ rev d :: Y := by
          intro h'
          rcases List.mem_cons.1 h' with rfl | h'
          · exact hyg hgd.rev_ghost
          · exact hyn ((hM.sameCycle_iff).2 ((hmemM y).2 (List.mem_append_right _ h')))
        obtain ⟨C₀, h0⟩ := exists_cyc φ y
        have hC : C = C₀ := hy.unique (hout y h1 h2 C₀ h0)
        subst hC
        refine ⟨h0, fun hg => hyg ?_, (compSetoid φ rev).trans hmz (hle hym), fun h' => h1 ?_⟩
        · have hc0 := h0.unique hg.cyc; subst hc0
          exact (hout y h1 h2 _ hg.cyc).ghost
        · exact List.mem_cons_of_mem _ ((hX.sameCycle_iff).1 (hzd.symm.trans h') |> fun h'' => by
            rcases List.mem_cons.1 h'' with e | e
            · exact absurd (e ▸ List.mem_cons_self) h1
            · exact e)
      have hT' : CompTok φ' lab m tok Fc := by
        refine ⟨fun y C hy hyg hym hyn => ?_, fun y y' hyg hym hyn hyg' hym' hyn' htok => ?_⟩
        · obtain ⟨h0, h0g, h0c, h0n⟩ := hold y C hy hyg hym hyn
          exact hT.face y C h0 h0g h0c h0n
        · obtain ⟨C, hC⟩ := exists_cyc φ' y
          obtain ⟨C', hC'⟩ := exists_cyc φ' y'
          obtain ⟨h0, h0g, h0c, h0n⟩ := hold y C hC hyg hym hyn
          obtain ⟨h0', h0g', h0c', h0n'⟩ := hold y' C' hC' hyg' hym' hyn'
          have := hT.inj y y' h0g h0c h0n h0g' h0c' h0n' htok
          exact (hC.sameCycle_iff).2 ((h0.sameCycle_iff).1 this)
      have hghost : ∀ w, ghost φ w → ghost φ' w := by
        intro w hw
        have h1 : w ∉ d :: (W ++ U) := fun h' => hdg ((ghost_comp (compSetoid_of_sameCycle
          ((hX.sameCycle_iff).2 h'))).2 hw)
        have h2 : w ∉ rev d :: Y := fun h' => hFg ((ghost_comp (compSetoid_of_sameCycle
          ((hY.sameCycle_iff).2 h'))).2 hw)
        exact (hout w h1 h2 _ hw.cyc).ghost
      have hlive := live_add_two hghost hgd hdg
      obtain ⟨out', hval', hnd', hprop'⟩ := ih (live φ') (by omega) φ' lab m MM tok rfl he' hlab hM hT'
      set g := FreeGroup.mk (U.map lab) * FreeGroup.mk [x]
      refine ⟨out'.map (fun e => (g * e.1, e.2.1, e.2.2)) ++ [(g, (rev d :: Y).map lab, tok (rev d))],
        ?_, ?_, ?_⟩
      · rw [cval_append, cval_conj, ← hval', hrot, ← hm]
        simp only [cval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rw [show lab (rev d) :: Y.map lab = [finv x] ++ Y.map lab by rw [hlab d]; rfl]
        simp only [g, List.map_append, ← FreeGroup.mul_mk, hfx]
        group
      · rw [List.map_append, List.nodup_append]
        refine ⟨by simpa [List.map_map, Function.comp_def] using hnd', by simp, ?_⟩
        intro i hi j hj hij
        obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.1 hi
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 he₁
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
        subst hj
        obtain ⟨-, y, hyg, hyc, hyn, hyt⟩ := hprop' e he
        obtain ⟨C, hC⟩ := exists_cyc φ' y
        obtain ⟨h0, h0g, h0c, h0n⟩ := hold y C hC hyg hyc hyn
        have := hT.inj y (rev d) h0g h0c h0n hFg hFc hFn (by rw [hyt]; simpa using hij)
        have h2 : y ∈ rev d :: Y := (hY.sameCycle_iff).1 this.symm
        rcases List.mem_cons.1 h2 with rfl | h2
        · exact hyg hgd.rev_ghost
        · exact hyn ((hM.sameCycle_iff).2 ((hmemM y).2 (List.mem_append_right _ h2)))
      · intro e he
        rcases List.mem_append.1 he with he | he
        · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
          obtain ⟨hf, y, hyg, hyc, hyn, hyt⟩ := hprop' e' he'
          obtain ⟨C, hC⟩ := exists_cyc φ' y
          obtain ⟨-, h0g, h0c, h0n⟩ := hold y C hC hyg hyc hyn
          exact ⟨hf, y, h0g, h0c, h0n, hyt⟩
        · simp only [List.mem_singleton] at he; subst he
          exact ⟨hFface, rev d, hFg, hFc, hFn, rfl⟩
    · push_neg at hopen
      refine ⟨[], ?_, by simp, by simp⟩
      rw [tree_trivial _ φ lab z ZL rfl he hlab hZ hopen]; rfl

end SmallCancel.Diagram
