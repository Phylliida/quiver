import QuiverMutation.SmallCancel.Diagram.Labeled

/-!
# Removing a cancelling pair (diagram layer, part 5)

`docs/small-cancellation/DESIGN-DIAGRAMS.md`, §3 and §6. If the faces `a :: X` and `rev a :: Y` on the two sides of
the edge of `a` are different inner faces with mutually inverse readings (`Y ↦ (X ↦)⁻¹`), deleting the edge
merges them into one face reading `c ++ c⁻¹`, which is then folded shut. The result has fewer live darts and
the same outer face reading (`cancel_reduce`).
-/

namespace SmallCancel.Diagram

open Equiv

set_option linter.unusedSectionVars false

variable {E : Type*} [Fintype E] [DecidableEq E] {A : Type*} {inv : A → A} {Good : List A → Prop}

/-- The formal inverse of a word. -/
def rinv (inv : A → A) (l : List A) : List A := (l.map inv).reverse

@[simp] theorem rinv_nil : rinv inv [] = [] := rfl

theorem rinv_append (l l' : List A) : rinv inv (l ++ l') = rinv inv l' ++ rinv inv l := by
  simp [rinv]

theorem rinv_concat (l : List A) (x : A) : rinv inv (l ++ [x]) = inv x :: rinv inv l := by
  simp [rinv]

theorem length_rinv (l : List A) : (rinv inv l).length = l.length := by simp [rinv]

open Classical in
theorem live_add_two {φ φ' : Perm (E × Bool)} {d : E × Bool} (hg : ∀ w, ghost φ w → ghost φ' w)
    (hd' : ghost φ' d) (hd : ¬ ghost φ d) : live φ' + 2 ≤ live φ := by
  have hsub : (Finset.univ.filter fun w => ¬ ghost φ' w) ⊆
      ((Finset.univ.filter fun w => ¬ ghost φ w).erase d).erase (rev d) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e => hw (e ▸ hd'.rev_ghost), fun e => hw (e ▸ hd'), fun h => hw (hg w h)⟩
  have hc := Finset.card_le_card hsub
  have hm1 : d ∈ Finset.univ.filter fun w => ¬ ghost φ w := by simpa using hd
  have hm2 : rev d ∈ (Finset.univ.filter fun w => ¬ ghost φ w).erase d := by
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨rev_ne d, fun h => hd (by simpa using h.rev_ghost)⟩
  rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1] at hc
  unfold live
  have : 2 ≤ (Finset.univ.filter fun w => ¬ ghost φ w).card := by
    have := Finset.card_le_card (s := {d, rev d}) (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h
      · rw [h]; exact hm1
      · rw [h]; exact Finset.mem_of_mem_erase hm2)
    rwa [Finset.card_pair (Ne.symm (rev_ne d))] at this
  omega

/-! ### Deleting the common edge -/

theorem deleteEdge_inv {D : Diag E A} (hI : Inv inv Good D D.o) {a : E × Bool} {X Y : List (E × Bool)}
    (hX : Cyc D.φ a X) (hY : Cyc D.φ (rev a) Y) (hne : ¬ D.φ.SameCycle a (rev a))
    (hoa : ¬ D.φ.SameCycle D.o a) (hoa' : ¬ D.φ.SameCycle D.o (rev a)) (hla : ¬ ghost D.φ a) :
    ∃ φ₁, live φ₁ + 2 ≤ live D.φ ∧ (∀ z Z, X ++ Y = z :: Z → Cyc φ₁ z Z) ∧
      (∀ Ω, Cyc D.φ D.o Ω → Cyc φ₁ D.o Ω) ∧
      Inv inv Good ⟨φ₁, D.lab, D.o⟩ (((X ++ Y).head?).getD D.o) := by
  obtain ⟨φ₁, he₁, hg₁, hmerge, hkeep⟩ := deleteEdge_spec hX hY hne hI.1
  have hdisj : ∀ z C, Cyc D.φ z C → z ∉ a :: X → z ∉ rev a :: Y →
      ∀ w ∈ z :: C, w ∉ a :: X ∧ w ∉ rev a :: Y := by
    intro z C hz h1 h2 w hw
    have hzw : D.φ.SameCycle z w := (hz.sameCycle_iff).2 hw
    refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩
    · exact (hX.sameCycle_iff).1 (((hX.sameCycle_iff).2 h).trans hzw.symm)
    · exact (hY.sameCycle_iff).1 (((hY.sameCycle_iff).2 h).trans hzw.symm)
  have hoX : D.o ∉ a :: X := fun h => hoa ((hX.sameCycle_iff).2 h).symm
  have hoY : D.o ∉ rev a :: Y := fun h => hoa' ((hY.sameCycle_iff).2 h).symm
  have houter : ∀ Ω, Cyc D.φ D.o Ω → Cyc φ₁ D.o Ω := fun Ω hΩ =>
    hkeep D.o Ω hΩ (hdisj D.o Ω hΩ hoX hoY)
  have hghost : ∀ w, ghost D.φ w → ghost φ₁ w := by
    intro w hw
    have hwX : w ∉ a :: X := fun h =>
      hla ((ghost_comp (compSetoid_of_sameCycle ((hX.sameCycle_iff).2 h))).2 hw)
    have hwY : w ∉ rev a :: Y := fun h => hla ((ghost_iff_rev a).2
      ((ghost_comp (compSetoid_of_sameCycle ((hY.sameCycle_iff).2 h))).2 hw))
    exact (hkeep w [rev w] hw.cyc (hdisj w [rev w] hw.cyc hwX hwY)).ghost
  refine ⟨φ₁, live_add_two hghost hg₁ hla, hmerge, houter, he₁, hI.2.1, ?_⟩
  intro z C hz hzg hzo hzm
  simp only at hz hzg hzo hzm ⊢
  by_cases hzL : z ∈ X ++ Y
  · exfalso
    cases hL : X ++ Y with
    | nil => rw [hL] at hzL; simp at hzL
    | cons z' Z' =>
      rw [hL] at hzL hzm
      exact hzm (((hmerge z' Z' hL).sameCycle_iff).2 hzL)
  · have hza : z ≠ a := fun h => hzg (h ▸ hg₁)
    have hza' : z ≠ rev a := fun h => hzg (h ▸ hg₁.rev_ghost)
    have h1 : z ∉ a :: X := by
      simp only [List.mem_cons, not_or]; exact ⟨hza, fun h => hzL (List.mem_append_left _ h)⟩
    have h2 : z ∉ rev a :: Y := by
      simp only [List.mem_cons, not_or]; exact ⟨hza', fun h => hzL (List.mem_append_right _ h)⟩
    obtain ⟨C₀, h0⟩ := exists_cyc D.φ z
    have hd0 := hdisj z C₀ h0 h1 h2
    have hC : C = C₀ := hz.unique (hkeep z C₀ h0 hd0)
    rw [hC]
    refine hI.2.2 z C₀ h0 (fun hgz => hzg ?_) (fun hoz => hzo ?_) (fun hoz => hzo ?_)
    · exact (hkeep z [rev z] hgz.cyc (hdisj z [rev z] hgz.cyc h1 h2)).ghost
    · obtain ⟨Ω, hΩ⟩ := exists_cyc D.φ D.o
      exact ((houter Ω hΩ).sameCycle_iff).2 ((hΩ.sameCycle_iff).1 hoz)
    · obtain ⟨Ω, hΩ⟩ := exists_cyc D.φ D.o
      exact ((houter Ω hΩ).sameCycle_iff).2 ((hΩ.sameCycle_iff).1 hoz)

/-! ### Folding the merged face shut -/

theorem sub_not_mem_rest {d₁ d₂ o : E × Bool} {R : List (E × Bool)} (hnd : (d₁ :: d₂ :: R).Nodup)
    (ho : o ∉ d₁ :: d₂ :: R) : sub d₂ d₁ o ∉ R.map (sub d₂ d₁) := by
  intro h
  obtain ⟨w, hw, hsw⟩ := List.mem_map.1 h
  have hd1R : d₁ ∉ R := fun h' => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2 h'
  by_cases hw2 : w = rev d₂
  · by_cases ho2 : o = rev d₂
    · exact ho (by rw [ho2, ← hw2]; simp [hw])
    · rw [hw2, sub_of_ne ho2] at hsw
      simp only [sub, if_true] at hsw
      exact ho (by rw [← hsw]; simp)
  · rw [sub_of_ne hw2] at hsw
    by_cases ho2 : o = rev d₂
    · rw [ho2] at hsw; simp only [sub, if_true] at hsw
      exact hd1R (hsw ▸ hw)
    · rw [sub_of_ne ho2] at hsw
      exact ho (by rw [← hsw]; simp [hw])

theorem inv_of_ghost_exempt {D : Diag E A} {m : E × Bool} (hI : Inv inv Good D m) (hm : ghost D.φ m) :
    Inv inv Good D D.o := by
  refine ⟨hI.1, hI.2.1, fun z C hz hzg hzo _ => hI.2.2 z C hz hzg hzo fun hmz => hzg ?_⟩
  exact (ghost_comp (compSetoid_of_sameCycle hmz)).1 hm

theorem fold_shut (hinv : ∀ a, inv (inv a) = a) : ∀ (n : ℕ) (D : Diag E A) (m : E × Bool)
    (P Q : List (E × Bool)) (z : E × Bool) (Z : List (E × Bool)),
    P.length = n → P ≠ [] → Inv inv Good D m → Cyc D.φ z Z → z :: Z = P ++ Q →
    Q.map D.lab = rinv inv (P.map D.lab) → D.φ.SameCycle m z → ¬ D.φ.SameCycle D.o z →
    ¬ ghost D.φ z →
    ∃ D' : Diag E A, D'.lab = D.lab ∧ Inv inv Good D' D'.o ∧ live D'.φ < live D.φ ∧
      ∀ Ω, Cyc D.φ D.o Ω → ∃ Ω', Cyc D'.φ D'.o Ω' ∧ Ω'.map D.lab = Ω.map D.lab := by
  intro n
  induction n with
  | zero => intro D m P Q z Z hn hP; exact absurd (List.length_eq_zero_iff.1 hn) hP
  | succ n ih =>
    intro D m P Q z Z hn hP hI hZ hzZ hQ hmz hoz hgz
    obtain ⟨P₀, d₁, rfl⟩ : ∃ P₀ d₁, P = P₀ ++ [d₁] := by
      rcases List.eq_nil_or_concat P with h | ⟨L, b, h⟩
      · exact absurd h hP
      · exact ⟨L, b, by rw [h, List.concat_eq_append]⟩
    rw [List.map_append, List.map_singleton, rinv_concat] at hQ
    obtain ⟨d₂, Q₂, rfl⟩ : ∃ d₂ Q₂, Q = d₂ :: Q₂ := by
      cases Q with
      | nil => simp at hQ
      | cons d₂ Q₂ => exact ⟨d₂, Q₂, rfl⟩
    simp only [List.map_cons, List.cons.injEq] at hQ
    obtain ⟨hlab, hQ₂⟩ := hQ
    have hlen : P₀.length = n := by simpa using hn
    -- the face, read from `d₁`
    have hM : Cyc D.φ d₁ (d₂ :: (Q₂ ++ P₀)) := by
      cases P₀ with
      | nil =>
        simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hzZ
        obtain ⟨rfl, rfl⟩ := hzZ
        simpa using hZ
      | cons p P₁ =>
        simp only [List.cons_append, List.cons.injEq] at hzZ
        obtain ⟨rfl, rfl⟩ := hzZ
        have := Cyc.rotate (A := P₁) (y := d₁) (B := d₂ :: Q₂) (by simpa using hZ)
        simpa using this
    have hzd : D.φ.SameCycle z d₁ := (hZ.sameCycle_iff).2 (by rw [hzZ]; simp)
    have hl : ¬ ghost D.φ d₁ := fun h => hgz ((ghost_comp (compSetoid_of_sameCycle hzd)).2 h)
    obtain ⟨φ', hlive, hrest, hold, hI'⟩ :=
      fold_inner hinv hI hM (hmz.trans hzd) (fun h => hoz (h.trans hzd.symm)) hl hlab
    have hoM : D.o ∉ d₁ :: d₂ :: (Q₂ ++ P₀) := fun h => hoz (((hM.sameCycle_iff).2 h).symm.trans hzd.symm)
    have houter : ∀ Ω, Cyc D.φ D.o Ω → Cyc φ' (sub d₂ d₁ D.o) (Ω.map (sub d₂ d₁)) ∧
        (Ω.map (sub d₂ d₁)).map D.lab = Ω.map D.lab := fun Ω hΩ =>
      ⟨hold D.o Ω hΩ (not_mem_of_cyc hM hΩ hoM), map_lab_map fun w _ => lab_sub hinv hI hlab w⟩
    cases P₀ with
    | nil =>
      have hQ₂0 : Q₂ = [] := by
        have := congrArg List.length hQ₂; simpa [length_rinv] using this
      subst hQ₂0
      refine ⟨⟨φ', D.lab, sub d₂ d₁ D.o⟩, rfl, by simpa using hI', by simp only; omega, ?_⟩
      intro Ω hΩ
      exact ⟨_, (houter Ω hΩ).1, (houter Ω hΩ).2⟩
    | cons p P₁ =>
      -- the remaining face, read from `sub p`
      have hR : Cyc φ' (sub d₂ d₁ p) ((P₁ ++ Q₂).map (sub d₂ d₁)) := by
        cases Q₂ with
        | nil => simpa using hrest p P₁ rfl
        | cons q Q₃ =>
          have h := hrest q (Q₃ ++ p :: P₁) rfl
          rw [List.map_append, List.map_cons] at h
          have := h.rotate
          simpa using this
      set D' : Diag E A := ⟨φ', D.lab, sub d₂ d₁ D.o⟩ with hD'
      set m' := ((Q₂ ++ p :: P₁).head?.map (sub d₂ d₁)).getD (sub d₂ d₁ D.o) with hm'
      have hm'p : φ'.SameCycle m' (sub d₂ d₁ p) := by
        cases Q₂ with
        | nil => exact Perm.SameCycle.refl _ _
        | cons q Q₃ =>
          have h := hrest q (Q₃ ++ p :: P₁) rfl
          exact (h.sameCycle_iff).2 (by simp)
      have hop : ¬ φ'.SameCycle (sub d₂ d₁ D.o) (sub d₂ d₁ p) := by
        intro h
        have hmem := (hR.sameCycle_iff).1 h.symm
        apply sub_not_mem_rest hM.nodup hoM
        have : sub d₂ d₁ p :: (P₁ ++ Q₂).map (sub d₂ d₁) ⊆ (Q₂ ++ p :: P₁).map (sub d₂ d₁) := by
          intro x hx; simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append] at hx ⊢
          tauto
        exact this hmem
      by_cases hgp : ghost φ' (sub d₂ d₁ p)
      · refine ⟨D', rfl, ?_, by simp only [hD']; omega, ?_⟩
        · refine inv_of_ghost_exempt (m := m') hI' ?_
          exact (ghost_comp (compSetoid_of_sameCycle hm'p)).2 hgp
        · intro Ω hΩ; exact ⟨_, (houter Ω hΩ).1, (houter Ω hΩ).2⟩
      · obtain ⟨D'', hlab'', hI'', hlive'', hout''⟩ := ih D' m' ((p :: P₁).map (sub d₂ d₁))
          (Q₂.map (sub d₂ d₁)) (sub d₂ d₁ p) ((P₁ ++ Q₂).map (sub d₂ d₁)) (by simpa using hlen)
          (by simp) hI' hR (by simp) (by
            rw [map_lab_map fun w _ => lab_sub hinv hI hlab w,
              map_lab_map fun w _ => lab_sub hinv hI hlab w]
            exact hQ₂) hm'p hop hgp
        refine ⟨D'', hlab'', hI'', by simp only [hD'] at hlive''; omega, ?_⟩
        intro Ω hΩ
        obtain ⟨Ω', h1, h2⟩ := hout'' _ (houter Ω hΩ).1
        exact ⟨Ω', h1, by rw [h2]; exact (houter Ω hΩ).2⟩

/-- **Removing a cancelling pair**: fewer live darts, same outer face reading. -/
theorem cancel_reduce (hinv : ∀ a, inv (inv a) = a) {D : Diag E A} (hI : Inv inv Good D D.o)
    {a : E × Bool} {X Y : List (E × Bool)} (hX : Cyc D.φ a X) (hY : Cyc D.φ (rev a) Y)
    (hne : ¬ D.φ.SameCycle a (rev a)) (hoa : ¬ D.φ.SameCycle D.o a) (hoa' : ¬ D.φ.SameCycle D.o (rev a))
    (hla : ¬ ghost D.φ a) (hc : Y.map D.lab = rinv inv (X.map D.lab)) (hXne : X ≠ []) :
    ∃ D' : Diag E A, D'.lab = D.lab ∧ Inv inv Good D' D'.o ∧ live D'.φ < live D.φ ∧
      ∀ Ω, Cyc D.φ D.o Ω → ∃ Ω', Cyc D'.φ D'.o Ω' ∧ Ω'.map D.lab = Ω.map D.lab := by
  obtain ⟨φ₁, hlive, hmerge, houter, hI₁⟩ := deleteEdge_inv hI hX hY hne hoa hoa' hla
  obtain ⟨x, X', rfl⟩ : ∃ x X', X = x :: X' := by
    cases X with
    | nil => exact absurd rfl hXne
    | cons x X' => exact ⟨x, X', rfl⟩
  have hc1 : Cyc φ₁ x (X' ++ Y) := hmerge x (X' ++ Y) (by simp)
  have hox : ¬ φ₁.SameCycle D.o x := by
    intro h
    obtain ⟨Ω, hΩ⟩ := exists_cyc D.φ D.o
    have hmem := ((houter Ω hΩ).sameCycle_iff).1 h
    exact hoa (((hΩ.sameCycle_iff).2 hmem).trans ((hX.sameCycle_iff).2 (by simp)).symm)
  set D₁ : Diag E A := ⟨φ₁, D.lab, D.o⟩
  by_cases hgx : ghost φ₁ x
  · refine ⟨D₁, rfl, inv_of_ghost_exempt (m := x) (by simpa using hI₁) hgx, by simp only [D₁]; omega, ?_⟩
    intro Ω hΩ; exact ⟨Ω, houter Ω hΩ, rfl⟩
  · obtain ⟨D', hlab', hI', hlive', hout'⟩ := fold_shut hinv _ D₁ x (x :: X') Y x (X' ++ Y) rfl
      (by simp) (by simpa using hI₁) hc1 (by simp) hc (Perm.SameCycle.refl _ _) hox hgx
    refine ⟨D', hlab', hI', by simp only [D₁] at hlive'; omega, ?_⟩
    intro Ω hΩ
    exact hout' Ω (houter Ω hΩ)

end SmallCancel.Diagram
