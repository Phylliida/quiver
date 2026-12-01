import QuiverMutation.SmallCancel.FreeProd.Moves

/-!
# The weak Greendlinger statement over `C₂ * C₂ * C₂ * K` (free products, part 6)

`docs/small-cancellation/DESIGN-DIAGRAMS.md`, §8. **`no_valid`**: there is no valid diagram (by induction on the
number of live darts: each of the reductions of `Moves.lean` applies, or the diagram is `FinalFP` and the Euler
count fails). **`embed_K`**: hence no nontrivial element of `K` lies in the normal closure of the relators.
-/

namespace SmallCancel.FP

open SmallCancel SmallCancel.Diagram Monoid Equiv

set_option linter.unusedSectionVars false

variable {K : Type} [Group K] {E : Type*} [Fintype E] [DecidableEq E]
variable {W : ℕ} {h : Fin W → List (Fin 3)} {g : Fin W → K}

theorem no_valid {n L : ℕ} (hW : WinHyp h n L) (hred : ∀ j, (h j).IsChain (· ≠ ·))
    (hg1 : ∀ j, g j ≠ 1) : ∀ (N : ℕ) (D : Diag E (Lbl K)), live D.φ = N → Valid h g D → False := by
  have hn : ∀ j, 0 < (h j).length := fun j => hW.len j ▸ hW.pos
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro D hN hV
    have step : ∀ D' : Diag E (Lbl K), Valid h g D' → live D'.φ < live D.φ → False :=
      fun D' hV' hl => ih _ (hN ▸ hl) D' rfl hV'
    have hV0 := hV
    obtain ⟨hI, Ω, hΩ, k, hk, hval⟩ := hV
    have hlab : ∀ w, D.lab (rev w) = Lbl.inv (D.lab w) := hI.2.1
    -- (1) a letter `t` on the outer face
    by_cases ht : ∃ i, Lbl.t i ∈ (D.o :: Ω).map D.lab
    · obtain ⟨D', h1, h2⟩ := move_outer_t hg1 hV0 hΩ hk hval ht
      exact step D' h1 h2
    have hOK : ∀ d, D.φ.SameCycle D.o d → (D.lab d).sym = none := by
      intro d hd
      cases hc : D.lab d with
      | k y => rfl
      | t i => exact absurd ⟨i, hc ▸ List.mem_map_of_mem ((hΩ.sameCycle_iff).1 hd)⟩ ht
    -- (2) a trivial face
    by_cases htriv : ∃ z C, Cyc D.φ z C ∧ ¬ ghost D.φ z ∧ ¬ D.φ.SameCycle D.o z ∧
        ¬ RelGood h g ((z :: C).map D.lab)
    · obtain ⟨z, C, hz, hzg, hzo, hnr⟩ := htriv
      have hKF : KFace ((z :: C).map D.lab) := (hI.2.2 z C hz hzg hzo hzo).resolve_left hnr
      by_cases ht' : ∃ i, Lbl.t i ∈ (z :: C).map D.lab
      · obtain ⟨D', h1, h2⟩ := move_inner_t hV0 hz hzg hzo hKF.2 ht'
        exact step D' h1 h2
      have hZK : ∀ w ∈ z :: C, (D.lab w).sym = none := by
        intro w hw
        cases hc : D.lab w with
        | k y => rfl
        | t i => exact absurd ⟨i, hc ▸ List.mem_map_of_mem hw⟩ ht'
      by_cases hopen : ∃ d ∈ z :: C, rev d ∉ z :: C
      · obtain ⟨d, hd, hrd⟩ := hopen
        obtain ⟨X, hX⟩ := exists_cyc D.φ d
        obtain ⟨Y, hY⟩ := exists_cyc D.φ (rev d)
        have hzd : D.φ.SameCycle z d := (hz.sameCycle_iff).2 hd
        have hne : ¬ D.φ.SameCycle d (rev d) := fun hs => hrd ((hz.sameCycle_iff).1 (hzd.trans hs))
        have hod : ¬ D.φ.SameCycle D.o d := fun hs => hzo (hs.trans hzd.symm)
        have hld : ¬ ghost D.φ d := fun h' => hzg ((ghost_comp (compSetoid_of_sameCycle hzd)).2 h')
        have hrot : (d :: X).IsRotated (z :: C) := hz.isRotated_of_mem hd hX
        have hKd : KFace ((d :: X).map D.lab) := hKF.rotated (hrot.map _).symm
        have hXK : ∀ w ∈ d :: X, (D.lab w).sym = none := fun w hw =>
          hZK w ((hz.sameCycle_iff).1 (hzd.trans ((hX.sameCycle_iff).2 hw)))
        by_cases hoo : D.φ.SameCycle D.o (rev d)
        · obtain ⟨D', h1, h2⟩ := move_absorb_outer hV0 hOK hX hY hne hod hoo hld hKd.2
          exact step D' h1 h2
        · have hrdg : ¬ ghost D.φ (rev d) := fun h' => hld ((ghost_iff_rev d).2 h')
          have hgY := hI.2.2 (rev d) Y hY hrdg hoo hoo
          have hvX : val (X.map D.lab) = (lev (D.lab d))⁻¹ := by
            have := hKd.2; rw [List.map_cons, val_cons] at this
            rw [← one_mul (val (X.map D.lab)), ← inv_mul_cancel (lev (D.lab d)), mul_assoc, this, mul_one]
          refine (move_merge_inner hV0 hX hY hne hod hoo hld fun hne' => ?_).elim
            fun D' hD' => step D' hD'.1 hD'.2
          rcases hgY with hR | hT
          · left
            obtain ⟨y, hy⟩ : ∃ y, D.lab d = Lbl.k y := by
              cases hc : D.lab d with
              | k y => exact ⟨y, rfl⟩
              | t i => have := hXK d List.mem_cons_self; rw [hc] at this; simp at this
            have hXK' : ∀ a ∈ X.map D.lab, a.sym = none := by
              intro a ha; obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
              exact hXK w (List.mem_cons_of_mem _ hw)
            have hkX : kval (X.map D.lab) = y⁻¹ := by
              have h1 := val_allK_eq hXK'
              rw [hvX, hy] at h1
              apply ofK_injective
              rw [← h1]; simp [lev, map_inv]
            have := relGood_replace hn (Q := [D.lab (rev d)]) (Q' := X.map D.lab) (S := Y.map D.lab)
              (by simpa using hR) (by simp) (by simp [hlab, hy]) hXK' (by rw [hkX, hlab, hy]; simp [kval])
            simpa using this
          · right
            refine ⟨by simpa using hne', ?_⟩
            have hvY : val (Y.map D.lab) = lev (D.lab d) := by
              have := hT.2; rw [List.map_cons, val_cons, hlab, lev_inv] at this
              rw [← one_mul (val (Y.map D.lab)), ← mul_inv_cancel (lev (D.lab d)), mul_assoc,
                this, mul_one]
            rw [List.map_append, val_append, hvX, hvY, inv_mul_cancel]
      · push_neg at hopen
        obtain ⟨D', h1, h2⟩ := destroy_closed _ D z C rfl (inv_exempt hI z) hz hzg hopen hzo
          ⟨Ω, hΩ, k, hk, hval⟩
        exact step D' h1 h2
    have hrel : ∀ z C, Cyc D.φ z C → ¬ ghost D.φ z → ¬ D.φ.SameCycle D.o z →
        RelGood h g ((z :: C).map D.lab) := by
      intro z C hz hzg hzo; by_contra hc; exact htriv ⟨z, C, hz, hzg, hzo, hc⟩
    -- (3) a leaf
    by_cases hleaf : ∃ d, ¬ ghost D.φ d ∧ (D.φ * rev : Perm (E × Bool)) d = d
    · obtain ⟨d, hd, hσ⟩ := hleaf
      obtain ⟨D', h1, h2⟩ := move_leaf hn hred hg1 ⟨hI, Ω, hΩ, k, hk, hval⟩ hOK hrel hd hσ
      exact step D' h1 h2
    -- (4) a vertex of degree two inside a `K`-run
    by_cases hkk : ∃ d₁, ¬ ghost D.φ d₁ ∧ ¬ D.φ.SameCycle D.o d₁ ∧ (D.lab d₁).sym = none ∧
        (D.lab (D.φ d₁)).sym = none ∧ deg D.φ (rev d₁) = 2
    · obtain ⟨d₁, h1, h2, h3, h4, h5⟩ := hkk
      obtain ⟨D', h6, h7⟩ := move_kk hn hg1 ⟨hI, Ω, hΩ, k, hk, hval⟩ hOK hrel h1 h2 h3 h4 h5
      exact step D' h6 h7
    -- (5) a cancelling pair along a `t`-edge
    by_cases hcan : ∃ e X Y, (D.lab e).sym ≠ none ∧ Cyc D.φ e X ∧ Cyc D.φ (rev e) Y ∧
        ¬ D.φ.SameCycle e (rev e) ∧ ¬ D.φ.SameCycle D.o e ∧ ¬ D.φ.SameCycle D.o (rev e) ∧
        ¬ ghost D.φ e ∧ val ((X ++ Y).map D.lab) = 1
    · obtain ⟨e, X, Y, -, hX, hY, hne, hoe, hoe', hle, hv⟩ := hcan
      obtain ⟨D', h1, h2⟩ := move_merge_inner ⟨hI, Ω, hΩ, k, hk, hval⟩ hX hY hne hoe hoe' hle
        fun hne' => Or.inr ⟨by simpa using hne', hv⟩
      exact step D' h1 h2
    -- (6) a minimal diagram: the Euler count fails
    have hF : FinalFP h g D := by
      refine ⟨hI, hrel, hOK, fun d hd hσ => hleaf ⟨d, hd, hσ⟩, ?_, ?_⟩
      · intro d hd hdo h1 h2 h3; exact hkk ⟨d, hd, hdo, h1, h2, h3⟩
      · intro e X Y h1 h2 h3 h4 h5 h6 h7 h8; exact hcan ⟨e, X, Y, h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hog : ¬ ghost D.φ D.o := by
      intro hgo
      have hc := hΩ.unique hgo.cyc
      subst hc
      apply hk
      apply ofK_injective
      rw [← hval, map_one, List.map_cons, List.map_singleton, val_cons, hlab]
      simp [val, evW, lev_inv]
    exact count_false D.φ D.o hI.1 hog hF.leaf fun d hd hdo => corners_seven_FP hW hg1 hF hd hdo

end SmallCancel.FP

namespace SmallCancel.FP

open SmallCancel SmallCancel.Diagram Monoid

variable {K : Type} [Group K] {W : ℕ} {h : Fin W → List (Fin 3)} {g : Fin W → K}

theorem inv_mono {E : Type*} [Fintype E] [DecidableEq E] {A : Type*} {inv : A → A}
    {G₁ G₂ : List A → Prop} (hG : ∀ l, G₁ l → G₂ l) {D : Diag E A} {m : E × Bool}
    (hI : Inv inv G₁ D m) : Inv inv G₂ D m :=
  ⟨hI.1, hI.2.1, fun z C a b c d => hG _ (hI.2.2 z C a b c d)⟩

/-- **SC-Embed (weak form)**: no nontrivial element of `K` lies in the normal closure of the relator
readings. -/
theorem embed_K {n L : ℕ} (hW : WinHyp h n L) (hred : ∀ j, (h j).IsChain (· ≠ ·)) (hg1 : ∀ j, g j ≠ 1)
    {k : K} (hk : ofK k ∈ Subgroup.normalClosure (val '' {l | RelGood h g l})) : k = 1 := by
  by_contra hk1
  obtain ⟨N, D, Ω, hI, hc, hev⟩ := vanKampen lev lev_inv val_surj Lbl.inv_inv
    (R := {l | RelGood h g l}) (fun r hr => RelGood.rinv hr)
    (fun r hr j => RelGood.rotated ⟨j, rfl⟩ hr) (fun r hr => RelGood.ne_nil hg1 hr) (Lbl.k k) hk
  exact no_valid hW hred hg1 _ D rfl ⟨inv_mono (fun l hl => Or.inl hl) hI, Ω, hc, k, hk1, hev⟩

/-- The relator `relW (h j) (g j)` of `Window.lean` is the reading `word (h j) true [(g j)⁻¹]`. -/
theorem val_word_relW (hw : List (Fin 3)) (y : K) :
    val (word hw true [y⁻¹]) = prodW (relW hw y) := by
  simp only [word, if_true, relW, val_append, prodW_append]
  congr 1
  · induction hw with
    | nil => rfl
    | cons i hw ih =>
      rw [List.map_cons, val_cons, List.map_cons, prodW_cons, ih]; rfl

/-- **SC-Embed** for the identifying relators `t_{h j} · (g j)⁻¹`: the factor `K` embeds. -/
theorem embed_K_relW {n L : ℕ} (hW : WinHyp h n L) (hred : ∀ j, (h j).IsChain (· ≠ ·))
    (hg1 : ∀ j, g j ≠ 1) {k : K}
    (hk : ofK k ∈ Subgroup.normalClosure (Set.range fun j => prodW (relW (h j) (g j)))) : k = 1 := by
  refine embed_K hW hred hg1 (Subgroup.normalClosure_mono ?_ hk)
  rintro _ ⟨j, rfl⟩
  refine ⟨word (h j) true [(g j)⁻¹], ⟨j, true, [(g j)⁻¹], by simp, List.IsRotated.refl _⟩, ?_⟩
  rw [val_word_relW]

end SmallCancel.FP
