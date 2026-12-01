import QuiverMutation.SmallCancel.Diagram.Reduce

/-!
# van Kampen's lemma, direction (⟹) (diagram layer, part 8)

`docs/small-cancellation/DESIGN-DIAGRAMS.md`, §3 and §6. Every element `w` of the normal closure of `R` is the
boundary label of a diagram. Construction on the dart type `Fin N × Bool`: start with one ghost edge as the outer
face (boundary `y y⁻¹`), then insert a lollipop `c ρ c⁻¹` at the outer face for each factor of
`w = ∏ c ρ c⁻¹` (pendant edges for `c` and for all but one letter of `ρ`, then one edge closing the loop).

* `attach_diag`: hang a fresh edge into a corner of the outer face;
* `connect_diag`: split the outer face by a swap, creating a `Good` inner face;
* `insert_path`, `insert_loop`, `lollipop`, `bouquet`, **`vanKampen`**.
-/

namespace SmallCancel.Diagram

open Equiv

set_option linter.unusedSectionVars false

variable {E : Type*} [Fintype E] [DecidableEq E] {A : Type*} {inv : A → A} {Good : List A → Prop}

/-- Unused edges: ghosts, outside the outer face. -/
def Fresh (D : Diag E A) (fr : List E) : Prop :=
  fr.Nodup ∧ ∀ e ∈ fr, ghost D.φ (e, true) ∧ ¬ D.φ.SameCycle D.o (e, true)

theorem rev_true (e : E) : rev (e, true) = (e, false) := rfl

/-- The labels after attaching the edge `e` with label `x`. -/
def labUpd (lab : E × Bool → A) (inv : A → A) (e : E) (x : A) (d : E × Bool) : A :=
  if d.1 = e then (if d.2 then x else inv x) else lab d

theorem labUpd_of_ne {lab : E × Bool → A} {e : E} {x : A} {d : E × Bool} (h : d.1 ≠ e) :
    labUpd lab inv e x d = lab d := if_neg h

/-- Attach a fresh edge with label `x` at the corner before `c` of the outer face. -/
theorem attach_diag (hinv : ∀ a, inv (inv a) = a) {D : Diag E A} (hI : Inv inv Good D D.o) {e : E}
    {fr : List E} (hfr : Fresh D (e :: fr)) {c : E × Bool} {C : List (E × Bool)} (hc : Cyc D.φ c C)
    (hoc : D.φ.SameCycle D.o c) (x : A) :
    ∃ D' : Diag E A, D'.o = D.o ∧ Inv inv Good D' D'.o ∧ Fresh D' fr ∧
      Cyc D'.φ c (C ++ [(e, true), (e, false)]) ∧
      (c :: (C ++ [(e, true), (e, false)])).map D'.lab = (c :: C).map D.lab ++ [x, inv x] ∧
      (∀ d, d.1 ≠ e → D'.lab d = D.lab d) ∧ D'.lab (e, true) = x := by
  obtain ⟨hnd, hfr⟩ := hfr
  obtain ⟨hg, hgo⟩ := hfr e List.mem_cons_self
  set g : E × Bool := (e, true)
  have hcg : c ≠ g := fun h => hgo (h ▸ hoc)
  have hcg' : c ≠ rev g := by
    intro h
    apply hgo
    exact hoc.trans (h ▸ (hg.sameCycle_iff).2 (Or.inr rfl)).symm
  obtain ⟨he', hmerge, hkeep⟩ := attach_spec hg hcg hcg' hI.1
  set φ' := swap c g * D.φ
  have hm := hmerge C hc
  -- darts of the outer face are not darts of `e`
  have hCe : ∀ w ∈ c :: C, w.1 ≠ e := by
    intro w hw hwe
    have hw' : w = g ∨ w = rev g := by
      obtain ⟨w1, w2⟩ := w
      simp only at hwe; subst hwe
      cases w2
      · right; rfl
      · left; rfl
    have hsc : D.φ.SameCycle D.o w := hoc.trans ((hc.sameCycle_iff).2 hw)
    rcases hw' with rfl | rfl
    · exact hgo hsc
    · exact hgo (hsc.trans ((hg.sameCycle_iff).2 (Or.inr rfl)).symm)
  have hoφ' : ∀ w ∈ c :: (C ++ [g, rev g]), φ'.SameCycle D.o w := by
    have hoc' : φ'.SameCycle D.o c := by
      have : D.o ∈ c :: C := (hc.sameCycle_iff).1 hoc.symm
      exact (((hm.sameCycle_iff).2 (by
        simp only [List.mem_cons, List.mem_append] at this ⊢; tauto))).symm
    intro w hw
    exact hoc'.trans ((hm.sameCycle_iff).2 hw)
  set lab' := labUpd D.lab inv e x
  refine ⟨⟨φ', lab', D.o⟩, rfl, ⟨he', ?_, ?_⟩, ⟨(List.nodup_cons.1 hnd).2, ?_⟩, hm, ?_,
    fun d hd => labUpd_of_ne hd, by show labUpd D.lab inv e x (e, true) = x; simp [labUpd]⟩
  · -- labels
    rintro ⟨d1, d2⟩
    simp only [lab', labUpd, rev_apply]
    by_cases h : d1 = e
    · subst h; cases d2 <;> simp [hinv]
    · simp only [h, if_false]; exact hI.2.1 (d1, d2)
  · -- faces
    intro z C' hz hzg hzo
    simp only at hz hzg hzo ⊢
    intro _
    have hnot : ∀ w ∈ c :: (C ++ [g, rev g]), w ∉ z :: C' := by
      intro w hw hwz
      exact hzo ((hoφ' w hw).trans ((hz.sameCycle_iff).2 hwz).symm)
    have hz0 : Cyc D.φ z C' := by
      have := hz.of_not_mem (x := c) (y := g) (fun h => hnot c List.mem_cons_self h)
        (fun h => hnot g (by simp) h)
      rwa [swap_mul_self_mul] at this
    have hng : ¬ ghost D.φ z := by
      intro hgz
      apply hzg
      have hzz : Cyc D.φ z [rev z] := hgz.cyc
      have hcz : c ∉ z :: [rev z] := fun h => hnot c List.mem_cons_self (by
        rw [hz0.unique hzz]; exact h)
      have hgz' : g ∉ z :: [rev z] := fun h => hnot g (by simp) (by rw [hz0.unique hzz]; exact h)
      exact (hkeep z [rev z] hzz hcz hgz').ghost
    have hno : ¬ D.φ.SameCycle D.o z := by
      intro h
      have : z ∈ c :: C := (hc.sameCycle_iff).1 (hoc.symm.trans h)
      exact hnot z (by simp only [List.mem_cons, List.mem_append] at this ⊢; tauto) List.mem_cons_self
    have := hI.2.2 z C' hz0 hng hno hno
    have hlab : ∀ w ∈ z :: C', lab' w = D.lab w := by
      intro w hw
      refine labUpd_of_ne fun hwe => ?_
      have hw' : w = g ∨ w = rev g := by
        obtain ⟨w1, w2⟩ := w
        simp only at hwe; subst hwe
        cases w2
        · right; rfl
        · left; rfl
      rcases hw' with rfl | rfl
      · exact hnot g (by simp) hw
      · exact hnot (rev g) (by simp) hw
    rw [List.map_congr_left hlab]
    exact this
  · -- fresh edges
    intro e' he'
    obtain ⟨hg', hgo'⟩ := hfr e' (List.mem_cons_of_mem _ he')
    have hee : e' ≠ e := fun h => (List.nodup_cons.1 hnd).1 (h ▸ he')
    have hface : ∀ w ∈ (e', true) :: [rev (e', true)], w ∉ c :: (C ++ [g, rev g]) := by
      intro w hw hwm
      have hw1 : w.1 = e' := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> rfl
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hwm
      rcases hwm with h | h | h | h
      · exact hgo' (hoc.trans (by
          rw [h] at hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with hw | hw
          · rw [hw]
          · rw [hw]; exact ((hg'.sameCycle_iff).2 (Or.inr rfl)).symm))
      · have hsc : D.φ.SameCycle D.o w := hoc.trans ((hc.sameCycle_iff).2 (List.mem_cons_of_mem _ h))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact hgo' hsc
        · exact hgo' (hsc.trans ((hg'.sameCycle_iff).2 (Or.inr rfl)).symm)
      · exact hee (by rw [← hw1, h])
      · exact hee (by rw [← hw1, h]; rfl)
    have hc' := hkeep _ _ hg'.cyc (fun h => hface c h List.mem_cons_self) (fun h => hface g h (by simp))
    refine ⟨hc'.ghost, fun h => ?_⟩
    exact hface (e', true) List.mem_cons_self (by
      have := (hm.sameCycle_iff).1 (((hoφ' c List.mem_cons_self).symm).trans h)
      exact this)
  · -- the new outer reading
    simp only [List.map_cons, List.map_append, List.map_nil]
    rw [show lab' c = D.lab c from labUpd_of_ne (hCe c List.mem_cons_self),
      List.map_congr_left fun w hw => labUpd_of_ne (lab := D.lab) (inv := inv) (x := x)
        (hCe w (List.mem_cons_of_mem _ hw))]
    simp [lab', labUpd, g, rev_apply]

/-- Split the outer face `x :: X ++ y :: Y` (the outer dart in `y :: Y`); the new face `x :: X` must be good. -/
theorem connect_diag (hGood : ∀ l l', l.IsRotated l' → Good l → Good l') {D : Diag E A}
    (hI : Inv inv Good D D.o) {fr : List E} (hfr : Fresh D fr) {x y : E × Bool} {X Y : List (E × Bool)}
    (hc : Cyc D.φ x (X ++ y :: Y)) (hoy : D.o ∈ y :: Y) (hg : Good ((x :: X).map D.lab)) :
    ∃ D' : Diag E A, D'.o = D.o ∧ D'.lab = D.lab ∧ Inv inv Good D' D'.o ∧ Fresh D' fr ∧
      Cyc D'.φ y Y := by
  have hsp := hc.split
  have hnd := hc.nodup
  have hxy : x ≠ y := by
    intro h; rw [← List.cons_append, List.nodup_append] at hnd
    exact hnd.2.2 _ List.mem_cons_self _ List.mem_cons_self h
  set φ' := swap x y * D.φ
  have he' := euler_swap_split hxy ((hc.sameCycle_iff).2 (by simp)) hI.1
  have hox : D.φ.SameCycle D.o x := ((hc.sameCycle_iff).2 (by
    simp only [List.mem_cons, List.mem_append] at hoy ⊢; tauto)).symm
  have hoy' : φ'.SameCycle y D.o := (hsp.2.sameCycle_iff).2 hoy
  -- faces avoiding the old outer face are unchanged
  have hkeep : ∀ z C, Cyc D.φ z C → ¬ D.φ.SameCycle D.o z → Cyc φ' z C := by
    intro z C hz hoz
    refine hz.of_not_mem (fun h => hoz ?_) (fun h => hoz ?_)
    · exact hox.trans ((hz.sameCycle_iff).2 h).symm
    · exact hox.trans (((hc.sameCycle_iff).2 (by simp)).trans ((hz.sameCycle_iff).2 h).symm)
  refine ⟨⟨φ', D.lab, D.o⟩, rfl, rfl, ⟨he', hI.2.1, ?_⟩, ⟨hfr.1, fun e he => ?_⟩, hsp.2⟩
  · intro z C hz hzg hzo _
    simp only at hz hzg hzo ⊢
    by_cases hzx : z ∈ x :: X
    · exact hGood _ _ ((hsp.1.isRotated_of_mem hzx hz).map D.lab).symm hg
    · have hzy : z ∉ y :: Y := fun h => hzo (hoy'.symm.trans ((hsp.2.sameCycle_iff).2 h))
      have hoz : ¬ D.φ.SameCycle D.o z := by
        intro h
        have := (hc.sameCycle_iff).1 (hox.symm.trans h)
        simp only [List.mem_cons, List.mem_append] at this hzx hzy
        tauto
      obtain ⟨C₀, h0⟩ := exists_cyc D.φ z
      have hC : C = C₀ := hz.unique (hkeep z C₀ h0 hoz)
      rw [hC]
      refine hI.2.2 z C₀ h0 (fun hgz => hzg ?_) hoz hoz
      have := hkeep z [rev z] hgz.cyc hoz
      exact this.ghost
  · obtain ⟨hg', hgo'⟩ := hfr.2 e he
    refine ⟨(hkeep _ _ hg'.cyc hgo').ghost, fun h => hgo' ?_⟩
    have hmem := (hsp.2.sameCycle_iff).1 (hoy'.trans h)
    exact hox.trans ((hc.sameCycle_iff).2 (by
      simp only [List.mem_cons, List.mem_append] at hmem ⊢; tauto))

theorem Fresh.length_pos {D : Diag E A} {fr : List E} {n : ℕ} (h : n + 1 ≤ fr.length) :
    ∃ e fr', fr = e :: fr' := by
  cases fr with
  | nil => simp at h
  | cons e fr' => exact ⟨e, fr', rfl⟩

/-- Darts of the outer face are not darts of a fresh edge. -/
theorem Fresh.not_mem {D : Diag E A} {e : E} {fr : List E} (hfr : Fresh D (e :: fr)) {w : E × Bool}
    (hw : D.φ.SameCycle D.o w) : w.1 ≠ e := by
  intro hwe
  obtain ⟨hg, hgo⟩ := hfr.2 e List.mem_cons_self
  obtain ⟨w1, w2⟩ := w
  simp only at hwe; subst hwe
  cases w2
  · exact hgo (hw.trans ((hg.sameCycle_iff).2 (Or.inr rfl)).symm)
  · exact hgo hw

/-- Insert a path of pendant edges with labels `p` at the corner before `b`: the outer face becomes
`b :: Ω ++ hs ++ (hs.reverse.map rev)`. -/
theorem insert_path (hinv : ∀ a, inv (inv a) = a) : ∀ (p : List A) (D : Diag E A) (fr : List E)
    (b : E × Bool) (Ω : List (E × Bool)), Inv inv Good D D.o → Fresh D fr → Cyc D.φ b Ω →
    D.φ.SameCycle D.o b → p.length ≤ fr.length →
    ∃ (D' : Diag E A) (fr' : List E) (hs : List (E × Bool)), D'.o = D.o ∧ Inv inv Good D' D'.o ∧
      Fresh D' fr' ∧ fr'.length + p.length = fr.length ∧
      Cyc D'.φ b (Ω ++ hs ++ hs.reverse.map rev) ∧ hs.map D'.lab = p ∧
      (b :: Ω).map D'.lab = (b :: Ω).map D.lab := by
  intro p
  induction p using List.reverseRecOn with
  | nil =>
    intro D fr b Ω hI hfr hc _ _
    exact ⟨D, fr, [], rfl, hI, hfr, by simp, by simpa using hc, rfl, rfl⟩
  | append_singleton p x ih =>
    intro D fr b Ω hI hfr hc hob hlen
    obtain ⟨D₁, fr₁, hs, ho₁, hI₁, hfr₁, hlen₁, hc₁, hhs, hΩ⟩ :=
      ih D fr b Ω hI hfr hc hob (by simp at hlen; omega)
    obtain ⟨e, fr₂, rfl⟩ : ∃ e fr₂, fr₁ = e :: fr₂ := by
      cases fr₁ with
      | nil => simp at hlen hlen₁; omega
      | cons e fr₂ => exact ⟨e, fr₂, rfl⟩
    have hob₁ : D₁.φ.SameCycle D₁.o b := by
      rw [ho₁]
      have hoΩ : D.o ∈ b :: Ω := (hc.sameCycle_iff).1 hob.symm
      exact ((hc₁.sameCycle_iff).2 (by
        simp only [List.mem_cons, List.mem_append] at hoΩ ⊢; tauto)).symm
    -- darts of the outer face of `D₁` are not darts of `e`
    have hface : ∀ w ∈ b :: (Ω ++ hs ++ hs.reverse.map rev), w.1 ≠ e := fun w hw =>
      hfr₁.not_mem (hob₁.trans ((hc₁.sameCycle_iff).2 hw))
    have hΩ₁ : ∀ D₂ : Diag E A, (∀ d, d.1 ≠ e → D₂.lab d = D₁.lab d) →
        (b :: Ω).map D₂.lab = (b :: Ω).map D.lab := fun D₂ hlab =>
      (List.map_congr_left fun w hw => hlab w (hface w (by
        simp only [List.mem_cons, List.mem_append] at hw ⊢; tauto))).trans hΩ
    rcases List.eq_nil_or_concat hs with hnil | ⟨hs₀, h, hsh⟩
    · -- attach at `b`
      subst hnil
      have hc₁' : Cyc D₁.φ b Ω := by simpa using hc₁
      obtain ⟨D₂, ho₂, hI₂, hfr₂, hc₂, -, hlab, hlabe⟩ := attach_diag hinv hI₁ hfr₁ hc₁' hob₁ x
      have hp : p = [] := by simpa using hhs.symm
      refine ⟨D₂, fr₂, [(e, true)], ho₂.trans ho₁, hI₂, hfr₂, by simp at hlen₁ ⊢; omega, ?_, ?_,
        hΩ₁ D₂ hlab⟩
      · simpa [rev_true] using hc₂
      · simp [hp, hlabe]
    · -- attach at the tip `rev h`
      rw [List.concat_eq_append] at hsh
      subst hsh
      have hc₁' : Cyc D₁.φ (rev h) (hs₀.reverse.map rev ++ b :: (Ω ++ (hs₀ ++ [h]))) := by
        have := Cyc.rotate (A := Ω ++ (hs₀ ++ [h])) (y := rev h) (B := hs₀.reverse.map rev)
          (by simpa using hc₁)
        exact this
      have hot : D₁.φ.SameCycle D₁.o (rev h) := hob₁.trans ((hc₁.sameCycle_iff).2 (by simp))
      obtain ⟨D₂, ho₂, hI₂, hfr₂, hc₂, -, hlab, hlabe⟩ := attach_diag hinv hI₁ hfr₁ hc₁' hot x
      refine ⟨D₂, fr₂, hs₀ ++ [h] ++ [(e, true)], ho₂.trans ho₁, hI₂, hfr₂,
        by simp at hlen₁ ⊢; omega, ?_, ?_, hΩ₁ D₂ hlab⟩
      · have := Cyc.rotate (A := hs₀.reverse.map rev) (y := b)
          (B := Ω ++ (hs₀ ++ [h]) ++ [(e, true), (e, false)]) (by simpa using hc₂)
        simpa [rev_true] using this
      · have hh : ∀ w ∈ hs₀ ++ [h], w.1 ≠ e := fun w hw => hface w (by simp at hw ⊢; tauto)
        rw [List.map_append, List.map_congr_left fun w hw => hlab w (hh w hw), hhs]
        simp [hlabe]

/-- Attach a fresh edge at the tip of a path. -/
theorem attach_tip (hinv : ∀ a, inv (inv a) = a) {D : Diag E A} (hI : Inv inv Good D D.o) {e : E}
    {fr : List E} (hfr : Fresh D (e :: fr)) {b : E × Bool} {Ω hs : List (E × Bool)}
    (hc : Cyc D.φ b (Ω ++ hs ++ hs.reverse.map rev)) (hob : D.φ.SameCycle D.o b) (x : A) :
    ∃ D' : Diag E A, D'.o = D.o ∧ Inv inv Good D' D'.o ∧ Fresh D' fr ∧
      Cyc D'.φ (e, false) (hs.reverse.map rev ++ b :: (Ω ++ hs ++ [(e, true)])) ∧
      (∀ d, d.1 ≠ e → D'.lab d = D.lab d) ∧ D'.lab (e, true) = x := by
  rcases List.eq_nil_or_concat hs with hnil | ⟨hs₀, h, hsh⟩
  · subst hnil
    have hc' : Cyc D.φ b Ω := by simpa using hc
    obtain ⟨D₂, ho₂, hI₂, hfr₂, hc₂, -, hlab, hlabe⟩ := attach_diag hinv hI hfr hc' hob x
    refine ⟨D₂, ho₂, hI₂, hfr₂, ?_, hlab, hlabe⟩
    have := Cyc.rotate (A := Ω ++ [(e, true)]) (y := (e, false)) (B := []) (by simpa using hc₂)
    simpa using this
  · rw [List.concat_eq_append] at hsh
    subst hsh
    have hc' : Cyc D.φ (rev h) (hs₀.reverse.map rev ++ b :: (Ω ++ (hs₀ ++ [h]))) := by
      have := Cyc.rotate (A := Ω ++ (hs₀ ++ [h])) (y := rev h) (B := hs₀.reverse.map rev)
        (by simpa using hc)
      exact this
    have hot : D.φ.SameCycle D.o (rev h) := hob.trans ((hc.sameCycle_iff).2 (by simp))
    obtain ⟨D₂, ho₂, hI₂, hfr₂, hc₂, -, hlab, hlabe⟩ := attach_diag hinv hI hfr hc' hot x
    refine ⟨D₂, ho₂, hI₂, hfr₂, ?_, hlab, hlabe⟩
    have := Cyc.rotate (A := hs₀.reverse.map rev ++ b :: (Ω ++ (hs₀ ++ [h])) ++ [(e, true)])
      (y := (e, false)) (B := []) (by simpa using hc₂)
    simpa using this

theorem map_rev_lab {D : Diag E A} (hlab : ∀ d, D.lab (rev d) = inv (D.lab d)) (hs : List (E × Bool)) :
    (hs.reverse.map rev).map D.lab = rinv inv (hs.map D.lab) := by
  simp [rinv, List.map_reverse, Function.comp_def, hlab]

/-- Insert a loop reading `ρ` (inner face `ρ⁻¹`) at the corner before `b`. -/
theorem insert_loop (hinv : ∀ a, inv (inv a) = a) (hGood : ∀ l l', l.IsRotated l' → Good l → Good l')
    {ρ : List A} (hρ : ρ ≠ []) (hg : Good (rinv inv ρ)) {D : Diag E A} {fr : List E} {b : E × Bool}
    {Ω : List (E × Bool)} (hI : Inv inv Good D D.o) (hfr : Fresh D fr) (hc : Cyc D.φ b Ω)
    (hob : D.φ.SameCycle D.o b) (hlen : ρ.length ≤ fr.length) :
    ∃ (D' : Diag E A) (fr' : List E) (b' : E × Bool) (Ω' : List (E × Bool)), D'.o = D.o ∧
      Inv inv Good D' D'.o ∧ Fresh D' fr' ∧ fr'.length + ρ.length = fr.length ∧ Cyc D'.φ b' Ω' ∧
      D'.φ.SameCycle D'.o b' ∧ (b' :: Ω').map D'.lab = ρ ++ (b :: Ω).map D.lab := by
  obtain ⟨p, x, rfl⟩ : ∃ p x, ρ = p ++ [x] := by
    rcases List.eq_nil_or_concat ρ with h | ⟨L, y, h⟩
    · exact absurd h hρ
    · exact ⟨L, y, by rw [h, List.concat_eq_append]⟩
  obtain ⟨D₁, fr₁, hs, ho₁, hI₁, hfr₁, hlen₁, hc₁, hhs, hΩ⟩ :=
    insert_path hinv p D fr b Ω hI hfr hc hob (by simp at hlen; omega)
  obtain ⟨e, fr₂, rfl⟩ : ∃ e fr₂, fr₁ = e :: fr₂ := by
    cases fr₁ with
    | nil => simp at hlen hlen₁; omega
    | cons e fr₂ => exact ⟨e, fr₂, rfl⟩
  have hoΩ : D.o ∈ b :: Ω := (hc.sameCycle_iff).1 hob.symm
  have hob₁ : D₁.φ.SameCycle D₁.o b := by
    rw [ho₁]
    exact ((hc₁.sameCycle_iff).2 (by
      simp only [List.mem_cons, List.mem_append] at hoΩ ⊢; tauto)).symm
  have hface : ∀ w ∈ b :: (Ω ++ hs ++ hs.reverse.map rev), w.1 ≠ e := fun w hw =>
    hfr₁.not_mem (hob₁.trans ((hc₁.sameCycle_iff).2 hw))
  obtain ⟨D₂, ho₂, hI₂, hfr₂, hc₂, hlab, hlabe⟩ := attach_tip hinv hI₁ hfr₁ hc₁ hob₁ x
  have hoy : D₂.o ∈ b :: (Ω ++ hs ++ [(e, true)]) := by
    rw [ho₂, ho₁]; simp only [List.mem_cons, List.mem_append] at hoΩ ⊢; tauto
  have hhs₂ : hs.map D₂.lab = p := by
    rw [List.map_congr_left fun w hw => hlab w (hface w (by simp [hw]))]; exact hhs
  have hgood : Good (((e, false) :: hs.reverse.map rev).map D₂.lab) := by
    rw [List.map_cons, map_rev_lab hI₂.2.1, hhs₂,
      show D₂.lab (e, false) = inv x by rw [← rev_true, hI₂.2.1, hlabe]]
    simpa [rinv] using hg
  obtain ⟨D₃, ho₃, hlab₃, hI₃, hfr₃, hc₃⟩ := connect_diag hGood hI₂ hfr₂ hc₂ hoy hgood
  -- read the outer face from the first new dart
  obtain ⟨h₁, rest, hh⟩ : ∃ h₁ rest, hs ++ [(e, true)] = h₁ :: rest := by
    cases hs with
    | nil => exact ⟨(e, true), [], rfl⟩
    | cons h₁ rest => exact ⟨h₁, rest ++ [(e, true)], rfl⟩
  have hc₄ : Cyc D₃.φ h₁ (rest ++ b :: Ω) := by
    have := Cyc.rotate (A := Ω) (y := h₁) (B := rest) (by
      rw [show Ω ++ h₁ :: rest = Ω ++ hs ++ [(e, true)] by rw [List.append_assoc, hh]]; exact hc₃)
    exact this
  refine ⟨D₃, fr₂, h₁, rest ++ b :: Ω, ho₃.trans (ho₂.trans ho₁), hI₃, hfr₃,
    by simp at hlen₁ ⊢; omega, hc₄, ?_, ?_⟩
  · rw [ho₃]
    have hy := (hc₃.sameCycle_iff).2 hoy
    exact hy.symm.trans ((hc₃.sameCycle_iff).2 (by
      have : h₁ ∈ hs ++ [(e, true)] := by rw [hh]; exact List.mem_cons_self
      simp only [List.mem_cons, List.mem_append] at this ⊢; tauto))
  · have e1 : h₁ :: (rest ++ b :: Ω) = (hs ++ [(e, true)]) ++ b :: Ω := by rw [hh]; simp
    rw [e1, List.map_append, List.map_append, hlab₃, hhs₂, List.map_singleton, hlabe,
      ← hΩ, List.map_congr_left fun w hw => hlab w (hface w (by
        simp only [List.mem_cons, List.mem_append] at hw ⊢; tauto))]

/-- Insert a lollipop `c ρ c⁻¹` at the corner before `b`. -/
theorem lollipop (hinv : ∀ a, inv (inv a) = a) (hGood : ∀ l l', l.IsRotated l' → Good l → Good l')
    {ρ : List A} (hρ : ρ ≠ []) (hg : Good (rinv inv ρ)) : ∀ (c : List A) (D : Diag E A) (fr : List E)
    (b : E × Bool) (Ω : List (E × Bool)), Inv inv Good D D.o → Fresh D fr → Cyc D.φ b Ω →
    D.φ.SameCycle D.o b → c.length + ρ.length ≤ fr.length →
    ∃ (D' : Diag E A) (fr' : List E) (b' : E × Bool) (Ω' : List (E × Bool)), D'.o = D.o ∧
      Inv inv Good D' D'.o ∧ Fresh D' fr' ∧ fr'.length + (c.length + ρ.length) = fr.length ∧
      Cyc D'.φ b' Ω' ∧ D'.φ.SameCycle D'.o b' ∧
      (b' :: Ω').map D'.lab = c ++ ρ ++ rinv inv c ++ (b :: Ω).map D.lab := by
  intro c
  induction c with
  | nil =>
    intro D fr b Ω hI hfr hc hob hlen
    obtain ⟨D', fr', b', Ω', ho, hI', hfr', hlen', hc', hob', hmap⟩ :=
      insert_loop hinv hGood hρ hg hI hfr hc hob (by simpa using hlen)
    exact ⟨D', fr', b', Ω', ho, hI', hfr', by simpa using hlen', hc', hob', by simpa using hmap⟩
  | cons x c' ih =>
    intro D fr b Ω hI hfr hc hob hlen
    obtain ⟨e, fr₁, rfl⟩ : ∃ e fr₁, fr = e :: fr₁ := by
      cases fr with
      | nil => simp at hlen
      | cons e fr₁ => exact ⟨e, fr₁, rfl⟩
    have hoΩ : D.o ∈ b :: Ω := (hc.sameCycle_iff).1 hob.symm
    have hface : ∀ w ∈ b :: Ω, w.1 ≠ e := fun w hw => hfr.not_mem (hob.trans ((hc.sameCycle_iff).2 hw))
    obtain ⟨D₁, ho₁, hI₁, hfr₁, hc₁, -, hlab, hlabe⟩ := attach_diag hinv hI hfr hc hob x
    have hc₁' : Cyc D₁.φ (e, false) (b :: (Ω ++ [(e, true)])) := by
      have := Cyc.rotate (A := Ω ++ [(e, true)]) (y := (e, false)) (B := []) (by simpa using hc₁)
      simpa using this
    have hob₁ : D₁.φ.SameCycle D₁.o (e, false) := by
      rw [ho₁]; exact ((hc₁'.sameCycle_iff).2 (by
        simp only [List.mem_cons, List.mem_append] at hoΩ ⊢; tauto)).symm
    obtain ⟨D₂, fr₂, b₂, Ω₂, ho₂, hI₂, hfr₂, hlen₂, hc₂, hob₂, hmap⟩ :=
      ih D₁ fr₁ (e, false) (b :: (Ω ++ [(e, true)])) hI₁ hfr₁ hc₁' hob₁ (by simp at hlen ⊢; omega)
    have hl₁ : ((e, false) :: b :: (Ω ++ [(e, true)])).map D₁.lab =
        inv x :: ((b :: Ω).map D.lab ++ [x]) := by
      have h1 : D₁.lab (e, false) = inv x := by rw [← rev_true, hI₁.2.1, hlabe]
      simp only [List.map_cons, List.map_append, List.map_nil, h1, hlabe]
      rw [hlab b (hface b List.mem_cons_self),
        List.map_congr_left fun w hw => hlab w (hface w (List.mem_cons_of_mem _ hw))]
      simp
    rw [hl₁] at hmap
    rcases List.eq_nil_or_concat Ω₂ with hnil | ⟨L, y, hL⟩
    · subst hnil
      have := congrArg List.length hmap
      simp at this; omega
    · rw [List.concat_eq_append] at hL
      subst hL
      have hc₃ : Cyc D₂.φ y (b₂ :: L) := by
        have := Cyc.rotate (A := L) (y := y) (B := []) (by simpa using hc₂)
        simpa using this
      have heq : (b₂ :: L).map D₂.lab ++ [D₂.lab y] =
          (c' ++ ρ ++ rinv inv c' ++ inv x :: (b :: Ω).map D.lab) ++ [x] := by
        rw [← List.cons_append, List.map_append, List.map_singleton] at hmap
        rw [hmap]; simp
      have hsplit := List.append_inj' heq rfl
      refine ⟨D₂, fr₂, y, b₂ :: L, ho₂.trans ho₁, hI₂, hfr₂, by simp at hlen₂ ⊢; omega, hc₃, ?_, ?_⟩
      · exact hob₂.trans ((hc₂.sameCycle_iff).2 (by simp))
      · rw [List.map_cons, hsplit.1]
        have hy : D₂.lab y = x := by simpa using hsplit.2
        rw [hy]
        simp [rinv]

/-- The size of a list of lollipops. -/
def lolSize (L : List (List A × List A)) : ℕ := (L.map fun q => q.1.length + q.2.length).sum

/-- The boundary word of a bouquet of lollipops. -/
def lolWord (inv : A → A) (L : List (List A × List A)) : List A :=
  (L.map fun q => q.1 ++ q.2 ++ rinv inv q.1).flatten

theorem bouquet (hinv : ∀ a, inv (inv a) = a) (hGood : ∀ l l', l.IsRotated l' → Good l → Good l') :
    ∀ (L : List (List A × List A)), (∀ q ∈ L, q.2 ≠ [] ∧ Good (rinv inv q.2)) →
    ∀ (D : Diag E A) (fr : List E) (b : E × Bool) (Ω : List (E × Bool)), Inv inv Good D D.o →
    Fresh D fr → Cyc D.φ b Ω → D.φ.SameCycle D.o b → lolSize L ≤ fr.length →
    ∃ (D' : Diag E A) (fr' : List E) (b' : E × Bool) (Ω' : List (E × Bool)), D'.o = D.o ∧
      Inv inv Good D' D'.o ∧ Fresh D' fr' ∧ fr'.length + lolSize L = fr.length ∧
      Cyc D'.φ b' Ω' ∧ D'.φ.SameCycle D'.o b' ∧
      (b' :: Ω').map D'.lab = lolWord inv L ++ (b :: Ω).map D.lab := by
  intro L
  induction L with
  | nil =>
    intro _ D fr b Ω hI hfr hc hob _
    exact ⟨D, fr, b, Ω, rfl, hI, hfr, by simp [lolSize], hc, hob, by simp [lolWord]⟩
  | cons q L ih =>
    intro hL D fr b Ω hI hfr hc hob hlen
    obtain ⟨D₁, fr₁, b₁, Ω₁, ho₁, hI₁, hfr₁, hlen₁, hc₁, hob₁, hmap₁⟩ :=
      ih (fun q' hq' => hL q' (List.mem_cons_of_mem _ hq')) D fr b Ω hI hfr hc hob
        (by simp [lolSize] at hlen ⊢; omega)
    obtain ⟨hq1, hq2⟩ := hL q List.mem_cons_self
    obtain ⟨D₂, fr₂, b₂, Ω₂, ho₂, hI₂, hfr₂, hlen₂, hc₂, hob₂, hmap₂⟩ :=
      lollipop hinv hGood hq1 hq2 q.1 D₁ fr₁ b₁ Ω₁ hI₁ hfr₁ hc₁ hob₁
        (by simp [lolSize] at hlen hlen₁ ⊢; omega)
    refine ⟨D₂, fr₂, b₂, Ω₂, ho₂.trans ho₁, hI₂, hfr₂, by simp [lolSize] at hlen₁ hlen₂ ⊢; omega,
      hc₂, hob₂, ?_⟩
    rw [hmap₂, hmap₁]
    simp [lolWord]

/-! ### The initial diagram and the theorem -/

/-- One ghost edge, labeled `y₀`, as the outer face. -/
def initDiag (inv : A → A) (K : ℕ) (y₀ : A) : Diag (Fin (K + 1)) A :=
  ⟨rev, fun d => if d.2 then y₀ else inv y₀, (0, true)⟩

theorem initDiag_inv (hinv : ∀ a, inv (inv a) = a) (K : ℕ) (y₀ : A) :
    Inv inv Good (initDiag inv K y₀) (initDiag inv K y₀).o := by
  refine ⟨euler_rev, ?_, fun z C _ hzg => absurd (ghost_rev z) hzg⟩
  rintro ⟨d1, d2⟩
  cases d2 <;> simp [initDiag, rev_apply, hinv]

theorem initDiag_fresh (K : ℕ) (y₀ : A) :
    Fresh (initDiag inv K y₀) ((List.finRange K).map Fin.succ) := by
  refine ⟨(List.nodup_finRange K).map (Fin.succ_injective K), fun e he => ⟨ghost_rev _, ?_⟩⟩
  intro h
  change Perm.SameCycle rev ((0 : Fin (K + 1)), true) (e, true) at h
  rw [(ghost_rev _).sameCycle_iff] at h
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  simp only [initDiag, Prod.mk.injEq, rev_apply] at h
  rcases h with h | h <;> exact Fin.succ_ne_zero i h.1

theorem inv_change_o {D : Diag E A} (hI : Inv inv Good D D.o) {b : E × Bool} (hob : D.φ.SameCycle D.o b) :
    Inv inv Good ⟨D.φ, D.lab, b⟩ b :=
  ⟨hI.1, hI.2.1, fun z C hz hzg hzo _ => hI.2.2 z C hz hzg (fun h => hzo (hob.symm.trans h))
    (fun h => hzo (hob.symm.trans h))⟩

section Group

variable {G : Type*} [Group G] (ev : A → G)

/-- Evaluation of a word. -/
def evW (l : List A) : G := (l.map ev).prod

theorem evW_append (l l' : List A) : evW ev (l ++ l') = evW ev l * evW ev l' := by simp [evW]

theorem evW_rinv (hev : ∀ a, ev (inv a) = (ev a)⁻¹) (l : List A) : evW ev (rinv inv l) = (evW ev l)⁻¹ := by
  induction l with
  | nil => simp [evW, rinv]
  | cons a l ih =>
    rw [show rinv inv (a :: l) = rinv inv l ++ [inv a] by simp [rinv], evW_append, ih]
    simp [evW, hev]

theorem exists_list_of_mem_normalClosure (hev : ∀ a, ev (inv a) = (ev a)⁻¹)
    (hsurj : ∀ g : G, ∃ c, evW ev c = g) {R : Set (List A)} (hR : ∀ r ∈ R, rinv inv r ∈ R) {w : G}
    (hw : w ∈ Subgroup.normalClosure (evW ev '' R)) :
    ∃ L : List (List A × List A), (∀ q ∈ L, q.2 ∈ R) ∧
      (L.map fun q => evW ev (q.1 ++ q.2 ++ rinv inv q.1)).prod = w := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, ⟨r, hr, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    obtain ⟨g, rfl⟩ := isConj_iff.1 hconj
    obtain ⟨c, rfl⟩ := hsurj g
    refine ⟨[(c, r)], by simpa using hr, ?_⟩
    simp [evW_append, evW_rinv ev hev, mul_assoc]
  | one => exact ⟨[], by simp, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨L₁, h₁, rfl⟩ := hx
    obtain ⟨L₂, h₂, rfl⟩ := hy
    exact ⟨L₁ ++ L₂, fun q hq => (List.mem_append.1 hq).elim (h₁ q) (h₂ q), by simp⟩
  | inv x _ hx =>
    obtain ⟨L, h, rfl⟩ := hx
    refine ⟨(L.map fun q => (q.1, rinv inv q.2)).reverse, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_reverse, List.mem_map] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      exact hR _ (h q' hq')
    · rw [List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map]
      congr 2
      refine List.map_congr_left fun q _ => ?_
      simp only [Function.comp_apply, evW_append, evW_rinv ev hev]
      group

/-- **van Kampen's lemma (⟹)**: every element of the normal closure is the boundary label of a diagram. -/
theorem vanKampen (hev : ∀ a, ev (inv a) = (ev a)⁻¹) (hsurj : ∀ g : G, ∃ c, evW ev c = g)
    (hinv : ∀ a, inv (inv a) = a) {R : Set (List A)} (hRinv : ∀ r ∈ R, rinv inv r ∈ R)
    (hRrot : ∀ r ∈ R, ∀ k, r.rotate k ∈ R) (hRne : ∀ r ∈ R, r ≠ []) (y₀ : A) {w : G}
    (hw : w ∈ Subgroup.normalClosure (evW ev '' R)) :
    ∃ (K : ℕ) (D : Diag (Fin (K + 1)) A) (Ω : List (Fin (K + 1) × Bool)),
      Inv inv (· ∈ R) D D.o ∧ Cyc D.φ D.o Ω ∧ evW ev ((D.o :: Ω).map D.lab) = w := by
  obtain ⟨L, hL, rfl⟩ := exists_list_of_mem_normalClosure ev hev hsurj hRinv hw
  have hGood : ∀ l l', l.IsRotated l' → l ∈ R → l' ∈ R := by
    rintro l l' ⟨n, rfl⟩ hl; exact hRrot l hl n
  set K := lolSize L
  set D₀ := initDiag inv K y₀
  have hc₀ : Cyc D₀.φ D₀.o [rev D₀.o] := (ghost_rev _).cyc
  obtain ⟨D, fr, b, Ω, -, hI, -, -, hc, hob, hmap⟩ :=
    bouquet hinv hGood L (fun q hq => ⟨hRne _ (hL q hq), hRinv _ (hL q hq)⟩) D₀ _ D₀.o [rev D₀.o]
      (initDiag_inv hinv K y₀) (initDiag_fresh K y₀) hc₀ (Perm.SameCycle.refl _ _) (by simp [K])
  refine ⟨K, ⟨D.φ, D.lab, b⟩, Ω, inv_change_o hI hob, hc, ?_⟩
  simp only
  rw [hmap, evW_append]
  have h0 : evW ev ((D₀.o :: [rev D₀.o]).map D₀.lab) = 1 := by
    simp [evW, D₀, initDiag, rev_apply, hev]
  rw [h0, mul_one, lolWord, evW]
  simp only [List.map_flatten, List.prod_flatten, List.map_map]
  rfl

end Group

end SmallCancel.Diagram
