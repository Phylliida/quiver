import QuiverMutation.Surfaces2.HoleRemove

/-!
# Location independence and lifting for `insC` (SURF2, engine E3')

* `insC_locIndep`: openings at two darts ending at the same puncture are related by flips (iterated
  `flip_insC_rot` around the puncture);
* `liftH`: flip sequences of `K` lift to `insC K a`;
* `insC_lift`: `FlipIso K1 K2 φ` lifts to the openings, when `K2` has a single puncture.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal Gluing

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

/-! ### Punctures -/

lemma EndPunct.rot {K : Gluing D} {w : D} (hw : K.α w ≠ w) (hP : K.EndPunct w) : K.EndPunct (K.α (K.σ w)) := by
  intro x hx
  rw [K.α2, ← K.vtx_αw_σw w hw] at hx
  exact hP x hx

lemma EndPunct.σ_glued {K : Gluing D} {w : D} (hw : K.α w ≠ w) (hP : K.EndPunct w) : K.α (K.σ w) ≠ K.σ w :=
  hP _ (K.vtx_αw_σw w hw).symm

lemma EndPunct.flip {K : Gluing D} {v e : D} (hP : K.EndPunct v) (h1 : e ≠ v) (h2 : e ≠ K.α v) :
    (K.flip e).EndPunct v := by
  by_cases hf : K.Flippable e
  · intro x hx hxb
    have hxb' : K.α x = x := hxb
    have hxe : x ≠ e := fun h => hf.1 (h ▸ hxb')
    have hxe' : x ≠ K.α e := fun h => by
      have : K.α (K.α e) = K.α e := h ▸ hxb'
      rw [K.α2] at this; exact hf.1 this.symm
    have hve : K.α v ≠ e := fun h => h2 h.symm
    have hve' : K.α v ≠ K.α e := fun h => h1 (K.α_injective h).symm
    have := (flip_vtx_eq_iff hf x (K.α v)).mp hx
    rw [K.flipLabel_of_ne hxe hxe', K.flipLabel_of_ne hve hve'] at this
    exact hP x this hxb'
  · rw [flip_of_not hf]; exact hP

lemma EndPunct.flipSeq_of {K : Gluing D} {v e : D} (hP : K.EndPunct v) (h1 : e ≠ v) (h2 : e ≠ K.α v) :
    (K.flip e).EndPunct v := hP.flip h1 h2

lemma EndPunct.iso {D2 : Type*} [Fintype D2] [DecidableEq D2] {K1 : Gluing D} {K2 : Gluing D2}
    (ψ : Iso K1 K2) {w : D} (hP : K1.EndPunct w) : K2.EndPunct (ψ.toEquiv w) := by
  intro x hx hxb
  obtain ⟨y, rfl⟩ := ψ.toEquiv.surjective x
  rw [← ψ.map_α, ← ψ.vtx_eq_iff] at hx
  apply hP y hx
  apply ψ.toEquiv.injective
  rw [ψ.map_α]; exact hxb

/-- In a gluing with exactly one puncture, any two punctures coincide. -/
lemma punct_unique (H : Gluing D) (h : H.numV = H.bdryCount + 1) {x y : D}
    (hx : ∀ z, (⟦z⟧ : H.Vtx) = ⟦x⟧ → H.α z ≠ z) (hy : ∀ z, (⟦z⟧ : H.Vtx) = ⟦y⟧ → H.α z ≠ z) :
    (⟦x⟧ : H.Vtx) = ⟦y⟧ := by
  classical
  by_contra hxy
  let f : H.Bdry ⊕ Fin 2 → H.Vtx := Sum.elim (fun b => ⟦b.1⟧) (fun i => if i = 0 then ⟦x⟧ else ⟦y⟧)
  have hinj : Function.Injective f := by
    rintro (a | i) (b | j) hab
    · exact congrArg Sum.inl (Subtype.ext (H.eq_of_bdry_of_vtx a.2 b.2 hab))
    · exfalso
      fin_cases j
      · exact hx a.1 hab a.2
      · exact hy a.1 hab a.2
    · exfalso
      fin_cases i
      · exact hx b.1 hab.symm b.2
      · exact hy b.1 hab.symm b.2
    · fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hab hxy
      · exact absurd hab.symm hxy
      · rfl
  have := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  unfold numV bdryCount at h
  omega

/-! ### Location independence around a puncture -/

lemma flipSeq_single' (H : Gluing D) (a : D) : H.flipSeq [a] = H.flip a := by
  rw [show [a] = [] ++ [a] from rfl, flipSeq_append, flipSeq_nil]

/-- One rotation step as a `FlipIso`. -/
lemma insC_move (K : Gluing D) (w : D) (hw : K.α w ≠ w) (hP : K.EndPunct w) :
    FlipIso (K.insC w hw) (K.insC (K.α (K.σ w)) (by rw [K.α2]; exact Ne.symm (hP.σ_glued hw)))
      (bdryIdInsC K K rfl w _ hw _) := by
  have hσw := hP.σ_glued hw
  refine ⟨[Sum.inr 1], [], Iso.ofEq (flipSeq_single' _ _) (flipSeq_nil _).symm
    (K.flip_insC_rot w hw hσw _), fun b => ?_⟩
  show K.rotC w b.1 = b.1
  rcases (insC_bdry_iff K w hw b.1).mp b.2 with h | ⟨d, hd, hdd⟩
  · rw [h]; exact K.rotC_inr0 w
  · rw [hd]
    exact K.rotC_of w (fun h => hσw (h ▸ hdd)) (fun h => hw (h ▸ hdd))

lemma bdryIdInsC_trans (K : Gluing D) (a b c : D) (ha : K.α a ≠ a) (hb : K.α b ≠ b) (hc : K.α c ≠ c) (x) :
    ((bdryIdInsC K K rfl a b ha hb).trans (bdryIdInsC K K rfl b c hb hc) x).1 =
      (bdryIdInsC K K rfl a c ha hc x).1 := rfl

lemma σ_rot_iterate (K : Gluing D) (w : D) (k : ℕ) :
    K.σ ((fun v => K.α (K.σ v))^[k] w) = (K.ρPerm ^ k) (K.σ w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ρPerm_pow_succ, ← ih, ρPerm_apply]

/-- **Location independence**: openings at two darts ending at the same puncture are flip-related. -/
theorem insC_locIndep (K : Gluing D) (w : D) (hw : K.α w ≠ w) (hP : K.EndPunct w) (w' : D)
    (hw' : K.α w' ≠ w') (hsame : (⟦K.α w'⟧ : K.Vtx) = ⟦K.α w⟧) :
    FlipIso (K.insC w hw) (K.insC w' hw') (bdryIdInsC K K rfl w w' hw hw') := by
  classical
  let r : D → D := fun v => K.α (K.σ v)
  -- all iterates are glued, end at the puncture, and are flip-related
  have key : ∀ k, ∃ (hk : K.α (r^[k] w) ≠ r^[k] w), K.EndPunct (r^[k] w) ∧
      FlipIso (K.insC w hw) (K.insC (r^[k] w) hk) (bdryIdInsC K K rfl w _ hw hk) := by
    intro k
    induction k with
    | zero => exact ⟨hw, hP, FlipIso.ofEq rfl _ (fun _ => rfl)⟩
    | succ k ih =>
      obtain ⟨hk, hPk, hF⟩ := ih
      have hσ := hPk.σ_glued hk
      have hk' : K.α (r^[k+1] w) ≠ r^[k+1] w := by
        rw [Function.iterate_succ_apply']
        show K.α (K.α (K.σ (r^[k] w))) ≠ K.α (K.σ (r^[k] w))
        rw [K.α2]; exact Ne.symm hσ
      refine ⟨hk', ?_, ?_⟩
      · have := hPk.rot hk
        rwa [Function.iterate_succ_apply']
      · have hm := K.insC_move (r^[k] w) hk hPk
        have e : r^[k+1] w = K.α (K.σ (r^[k] w)) := Function.iterate_succ_apply' _ _ _
        have hF2 : FlipIso (K.insC w hw) (K.insC (K.α (K.σ (r^[k] w))) (e ▸ hk'))
            (bdryIdInsC K K rfl w _ hw _) := (hF.trans hm).congr (fun _ => rfl)
        have : ∀ (v : D) (hv : K.α v ≠ v), v = r^[k+1] w →
            FlipIso (K.insC w hw) (K.insC v hv) (bdryIdInsC K K rfl w _ hw hv) →
            FlipIso (K.insC w hw) (K.insC (r^[k+1] w) hk') (bdryIdInsC K K rfl w _ hw hk') := by
          rintro v hv rfl h; exact h
        exact this _ _ e.symm hF2
  -- the target is an iterate
  have hsc : (K.ρPerm).SameCycle (K.σ w) (K.σ w') := by
    have h1 : (⟦K.σ w⟧ : K.Vtx) = ⟦K.σ w'⟧ := by
      rw [← K.vtx_αw_σw w hw, ← K.vtx_αw_σw w' hw', hsame]
    have gen : ∀ a b, EqvGen K.RotStep a b → (K.ρPerm).SameCycle a b := by
      intro a b hrel
      induction hrel with
      | rel a b hab => obtain ⟨-, rfl⟩ := hab; exact ⟨1, by simp [ρPerm_apply]⟩
      | refl => exact Equiv.Perm.SameCycle.refl _ _
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
    exact gen _ _ (Quotient.exact h1)
  obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
  rw [← σ_rot_iterate] at hk
  have hkw : r^[k] w = w' := K.σ_injective hk
  obtain ⟨hk', -, hF⟩ := key k
  revert hw'
  rw [← hkw]
  intro hw'
  exact hF

/-! ### Lifting flip sequences -/

/-- **One-sided lift** of a flip sequence of `K` through an opening at a puncture. -/
theorem liftH : ∀ (es : List D) (K : Gluing D) (a : D) (ha : K.α a ≠ a), K.EndPunct a →
    ∃ (a' : D) (ha' : K.α a' ≠ a'), (K.flipSeq es).EndPunct a' ∧
      FlipIso (K.insC a ha) ((K.flipSeq es).insC a' ha') (bdryIdInsC K (K.flipSeq es) rfl a a' ha ha')
  | [], K, a, ha, hP => by
    refine ⟨a, ha, by rw [flipSeq_nil]; exact hP, FlipIso.ofEq (Gluing.ext' ?_ rfl) _ (fun _ => rfl)⟩
    funext x
    rcases x with d | i
    · show Sum.inl (K.σ d) = Sum.inl ((K.flipSeq []).σ d)
      rw [flipSeq_nil]
    · rfl
  | e :: es, K, a, ha, hP => by
    have step : ∃ (a'' : D) (ha'' : K.α a'' ≠ a''), (K.flip e).EndPunct a'' ∧
        FlipIso (K.insC a ha) ((K.flip e).insC a'' ha'') (bdryIdInsC K (K.flip e) rfl a a'' ha ha'') := by
      by_cases hea : e = a ∨ e = K.α a
      · by_cases hf : K.Flippable e
        · -- move the opening to the next dart around the puncture first
          have hfa : ¬ K.Fold a := by
            rcases hea with h | h
            · rw [← h]; exact hf.2
            · intro hfold; apply hf.2
              rw [h]
              rcases hfold with h' | h'
              · right; rw [K.α2, h', K.σ3]
              · left; rw [K.α2, h', K.σ3]
          have hσ := hP.σ_glued ha
          set a' := K.α (K.σ a) with ha'def
          have ha' : K.α a' ≠ a' := by rw [ha'def, K.α2]; exact Ne.symm hσ
          have h1 : e ≠ a' := by
            rcases hea with h | h
            · rw [h]; intro h'; apply hfa; left; exact (congrArg K.α h').trans (K.α2 _)
            · rw [h]; intro h'; exact K.σne a (K.α_injective h').symm
          have h2 : e ≠ K.α a' := by
            rw [ha'def, K.α2]
            rcases hea with h | h
            · rw [h]; exact fun h' => K.σne a h'.symm
            · rw [h]; intro h'; apply hfa; left; exact h'
          have hP' : K.EndPunct a' := hP.rot ha
          have hmove := K.insC_move a ha hP
          have hflip : FlipIso (K.insC a' ha') ((K.flip e).insC a' ha')
              (bdryIdInsC K (K.flip e) rfl a' a' ha' ha') :=
            ⟨[Sum.inl e], [], Iso.ofEq (by rw [flipSeq_single', insC_flip_inl K a' ha' h1 h2])
              (flipSeq_nil _).symm (Iso.refl _), fun _ => rfl⟩
          exact ⟨a', ha', hP'.flip h1 h2, (hmove.trans hflip).congr (fun _ => rfl)⟩
        · refine ⟨a, ha, by rw [flip_of_not hf]; exact hP, FlipIso.ofEq ?_ _ (fun _ => rfl)⟩
          refine Gluing.ext' ?_ rfl
          funext x
          rcases x with d | i
          · show Sum.inl (K.σ d) = Sum.inl ((K.flip e).σ d)
            rw [flip_of_not hf]
          · rfl
      · push_neg at hea
        refine ⟨a, ha, hP.flip hea.1 hea.2, ⟨[Sum.inl e], [], Iso.ofEq (by rw [flipSeq_single',
          insC_flip_inl K a ha hea.1 hea.2]) (flipSeq_nil _).symm (Iso.refl _), fun _ => rfl⟩⟩
    obtain ⟨a'', ha'', hP'', h1⟩ := step
    obtain ⟨a', ha', hP', h2⟩ := liftH es (K.flip e) a'' ha'' hP''
    exact ⟨a', ha', hP', (h1.trans h2).congr (fun _ => rfl)⟩

/-! ### Boundary of an opening -/

/-- Boundary segments of an opening: those of `K` and the new one. -/
def insCBdry (K : Gluing D) (w : D) (hw : K.α w ≠ w) : (K.insC w hw).Bdry ≃ Option K.Bdry where
  toFun := fun x => match x with
    | ⟨Sum.inl d, h⟩ => some ⟨d, (insC_inl_bdry_iff K w hw d).mp h⟩
    | ⟨Sum.inr _, _⟩ => none
  invFun := fun o => match o with
    | none => ⟨Sum.inr 0, by simp⟩
    | some b => ⟨Sum.inl b.1, (insC_inl_bdry_iff K w hw b.1).mpr b.2⟩
  left_inv := by
    rintro ⟨d | i, h⟩
    · rfl
    · fin_cases i
      · rfl
      · simp at h
      · simp at h
  right_inv := by
    rintro (_ | b)
    · rfl
    · rfl

lemma insCBdry_symm_none (K : Gluing D) (w : D) (hw : K.α w ≠ w) :
    ((insCBdry K w hw).symm none).1 = Sum.inr 0 := rfl

lemma insCBdry_symm_some (K : Gluing D) (w : D) (hw : K.α w ≠ w) (b : K.Bdry) :
    ((insCBdry K w hw).symm (some b)).1 = Sum.inl b.1 := rfl

lemma insCBdry_cases (K : Gluing D) (w : D) (hw : K.α w ≠ w) (x : (K.insC w hw).Bdry) :
    (x.1 = Sum.inr 0 ∧ insCBdry K w hw x = none) ∨
      ∃ b : K.Bdry, x.1 = Sum.inl b.1 ∧ insCBdry K w hw x = some b := by
  rcases x with ⟨d | i, h⟩
  · exact Or.inr ⟨⟨d, (insC_inl_bdry_iff K w hw d).mp h⟩, rfl, rfl⟩
  · fin_cases i
    · exact Or.inl ⟨rfl, rfl⟩
    · simp at h
    · simp at h

/-- The boundary correspondence of two openings induced by one of the closed surfaces. -/
def liftBdry {D2 : Type*} [Fintype D2] [DecidableEq D2] {K1 : Gluing D} {K2 : Gluing D2} (w1 : D)
    (hw1 : K1.α w1 ≠ w1) (w2 : D2) (hw2 : K2.α w2 ≠ w2) (φ : K1.Bdry ≃ K2.Bdry) :
    (K1.insC w1 hw1).Bdry ≃ (K2.insC w2 hw2).Bdry :=
  (insCBdry K1 w1 hw1).trans ((Equiv.optionCongr φ).trans (insCBdry K2 w2 hw2).symm)

end Gluing

/-- **Lifting flip-connectivity through openings** at punctures, when the second surface has a single
puncture. -/
theorem insC_lift {D1 D2 : Type*} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]
    {K1 : Gluing D1} {K2 : Gluing D2} (hu2 : K2.numV = K2.bdryCount + 1)
    {φ : K1.Bdry ≃ K2.Bdry} (h : FlipIso K1 K2 φ) (w1 : D1) (hw1 : K1.α w1 ≠ w1) (hP1 : K1.EndPunct w1)
    (w2 : D2) (hw2 : K2.α w2 ≠ w2) (hP2 : K2.EndPunct w2) :
    FlipIso (K1.insC w1 hw1) (K2.insC w2 hw2) (liftBdry w1 hw1 w2 hw2 φ) := by
  obtain ⟨es1, es2, ψ, hψ⟩ := h
  obtain ⟨a1, ha1, hPa1, A1⟩ := liftH es1 K1 w1 hw1 hP1
  obtain ⟨a2, ha2, hPa2, A2⟩ := liftH es2 K2 w2 hw2 hP2
  have B := FlipIso.ofIso (ψ.insCIso a1 ha1)
  have hψa : (K2.flipSeq es2).α (ψ.toEquiv a1) ≠ ψ.toEquiv a1 := by
    rw [← ψ.map_α]; exact fun h => ha1 (ψ.toEquiv.injective h)
  have hPψ : (K2.flipSeq es2).EndPunct (ψ.toEquiv a1) := hPa1.iso ψ
  have hu2' : (K2.flipSeq es2).numV = (K2.flipSeq es2).bdryCount + 1 := by
    rw [numV_flipSeq]; exact hu2
  have hsame := (K2.flipSeq es2).punct_unique hu2' (x := (K2.flipSeq es2).α a2)
    (y := (K2.flipSeq es2).α (ψ.toEquiv a1)) hPa2 hPψ
  have C := (K2.flipSeq es2).insC_locIndep (ψ.toEquiv a1) hψa hPψ a2 ha2 hsame
  refine (A1.trans (B.trans (C.trans A2.symm))).congr (fun x => ?_)
  simp only [Equiv.trans_apply]
  rcases insCBdry_cases K1 w1 hw1 x with ⟨hx, hx'⟩ | ⟨b, hx, hx'⟩
  · show (liftBdry w1 hw1 w2 hw2 φ x).1 = (ψ.insCIso a1 ha1).toEquiv x.1
    rw [hx, Iso.insCIso_inr]
    unfold liftBdry
    rw [Equiv.trans_apply, Equiv.trans_apply, hx']
    rfl
  · show (liftBdry w1 hw1 w2 hw2 φ x).1 = (ψ.insCIso a1 ha1).toEquiv x.1
    rw [hx, Iso.insCIso_inl]
    unfold liftBdry
    rw [Equiv.trans_apply, Equiv.trans_apply, hx']
    show Sum.inl (φ b).1 = Sum.inl (ψ.toEquiv b.1)
    rw [hψ b]

end QuiverMutation.Surfaces
