import QuiverMutation.Surfaces.EarStep

/-!
# Flips and isomorphisms; `FlipIso` is an equivalence relation (SURF, milestone M5)

* `Iso.flipIso`, `Iso.flipSeqIso`: isomorphisms transport flips.
* `exists_undo`: every flip sequence can be undone, up to an isomorphism fixing all boundary segments.
* `FlipIso.symm`, `FlipIso.trans`.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal

namespace Gluing

variable {D1 D2 D3 : Type*} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]
  [Fintype D3] [DecidableEq D3]

namespace Iso

variable {H1 : Gluing D1} {H2 : Gluing D2} (ψ : Iso H1 H2)

lemma flippable_iff (e : D1) : H1.Flippable e ↔ H2.Flippable (ψ.toEquiv e) := by
  unfold Flippable Fold
  simp only [← ψ.map_α, ← ψ.map_σ, ψ.toEquiv.injective.ne_iff, ψ.toEquiv.injective.eq_iff]

lemma flipσ_map (e x : D1) : ψ.toEquiv (H1.flipσ e x) = H2.flipσ (ψ.toEquiv e) (ψ.toEquiv x) := by
  unfold flipσ
  simp only [← ψ.map_α, ← ψ.map_σ, ψ.toEquiv.injective.eq_iff, apply_ite ψ.toEquiv]

/-- Isomorphisms transport flips. -/
def flipIso (e : D1) : Iso (H1.flip e) (H2.flip (ψ.toEquiv e)) where
  toEquiv := ψ.toEquiv
  map_σ := by
    intro x
    by_cases h : H1.Flippable e
    · rw [flipCore_σ h, flipCore_σ ((ψ.flippable_iff e).mp h), ψ.flipσ_map]
    · rw [flip_of_not h, flip_of_not (fun h' => h ((ψ.flippable_iff e).mpr h')), ψ.map_σ]
  map_α := ψ.map_α

end Iso

/-- Isomorphisms transport flip sequences. -/
def Iso.flipSeqIso : ∀ {H1 : Gluing D1} {H2 : Gluing D2} (ψ : Iso H1 H2) (es : List D1),
    Iso (H1.flipSeq es) (H2.flipSeq (es.map ψ.toEquiv))
  | H1, H2, ψ, [] => Iso.ofEq (flipSeq_nil H1) (flipSeq_nil H2).symm ψ
  | H1, H2, ψ, e :: es => Iso.ofEq (flipSeq_cons H1 e es) (flipSeq_cons H2 _ _).symm
      (Iso.flipSeqIso (ψ.flipIso e) es)

lemma Iso.flipSeqIso_toEquiv : ∀ {H1 : Gluing D1} {H2 : Gluing D2} (ψ : Iso H1 H2) (es : List D1),
    (ψ.flipSeqIso es).toEquiv = ψ.toEquiv
  | _, _, _, [] => rfl
  | _, _, ψ, e :: es => Iso.flipSeqIso_toEquiv (ψ.flipIso e) es

/-- Every flip sequence can be undone, up to an isomorphism fixing all boundary segments. -/
theorem exists_undo (H : Gluing D1) (es : List D1) :
    ∃ (es' : List D1) (χ : Iso (H.flipSeq (es ++ es')) H), ∀ b, H.α b = b → χ.toEquiv b = b := by
  induction es using List.reverseRecOn generalizing H with
  | nil => exact ⟨[], Iso.ofEq (flipSeq_nil H) rfl (Iso.refl H), fun _ _ => rfl⟩
  | append_singleton es e ih =>
    -- undo `e` first
    obtain ⟨u, χ0, hχ0⟩ := ih H
    have key : ∃ (χ1 : Iso ((H.flipSeq es).flip e |>.flip e) (H.flipSeq es)),
        ∀ b, H.α b = b → χ1.toEquiv b = b := by
      by_cases hf : (H.flipSeq es).Flippable e
      · refine ⟨flip_flip_iso hf, fun b hb => ?_⟩
        show Equiv.swap e (H.α e) b = b
        have h1 : b ≠ e := fun h => hf.1 (by rw [← h]; exact hb)
        have h2 : b ≠ H.α e := fun h => hf.1 (by
          show H.α e = e
          have := hb; rw [h, H.α2] at this; exact this.symm)
        exact Equiv.swap_apply_of_ne_of_ne h1 h2
      · have e1 : (H.flipSeq es).flip e = H.flipSeq es := flip_of_not hf
        refine ⟨Iso.ofEq (by rw [e1, e1]) rfl (Iso.refl _), fun _ _ => rfl⟩
    obtain ⟨χ1, hχ1⟩ := key
    -- transport the undo sequence of `es` through `χ1⁻¹`
    let θ := χ1.symm.flipSeqIso u
    refine ⟨[e] ++ u.map χ1.symm.toEquiv, ?_, ?_⟩
    · have heq : H.flipSeq (es ++ [e] ++ ([e] ++ u.map χ1.symm.toEquiv)) =
          (((H.flipSeq es).flip e).flip e).flipSeq (u.map χ1.symm.toEquiv) := by
        rw [flipSeq_append_list, flipSeq_append, flipSeq_append_list]
        rfl
      exact (Iso.ofEq heq rfl θ.symm).trans
        ((Iso.ofEq (flipSeq_append_list H es u).symm rfl (Iso.refl _)).trans χ0)
    · intro b hb
      show χ0.toEquiv (θ.symm.toEquiv b) = b
      have hθ : θ.toEquiv = χ1.symm.toEquiv := χ1.symm.flipSeqIso_toEquiv u
      have : θ.symm.toEquiv b = b := by
        show θ.toEquiv.symm b = b
        rw [hθ]
        show χ1.toEquiv b = b
        exact hχ1 b hb
      rw [this]; exact hχ0 b hb

end Gluing

open Gluing

variable {D1 D2 D3 : Type*} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]
  [Fintype D3] [DecidableEq D3]

lemma FlipIso.symm {G1 : Gluing D1} {G2 : Gluing D2} {φ : G1.Bdry ≃ G2.Bdry} (h : FlipIso G1 G2 φ) :
    FlipIso G2 G1 φ.symm := by
  obtain ⟨es1, es2, ψ, hψ⟩ := h
  refine ⟨es2, es1, ψ.symm, fun b => ?_⟩
  show ψ.toEquiv.symm b.1 = (φ.symm b).1
  apply ψ.toEquiv.injective
  rw [Equiv.apply_symm_apply, hψ (φ.symm b), Equiv.apply_symm_apply]

lemma FlipIso.trans {G1 : Gluing D1} {G2 : Gluing D2} {G3 : Gluing D3} {φ : G1.Bdry ≃ G2.Bdry}
    {φ' : G2.Bdry ≃ G3.Bdry} (h : FlipIso G1 G2 φ) (h' : FlipIso G2 G3 φ') :
    FlipIso G1 G3 (φ.trans φ') := by
  obtain ⟨es1, es2, ψ, hψ⟩ := h
  obtain ⟨es2', es3, ψ', hψ'⟩ := h'
  obtain ⟨u2, χ, hχ⟩ := exists_undo G2 es2
  -- `G1.flipSeq (es1 ++ u2')` is isomorphic to `G2`
  let A := ψ.symm.flipSeqIso u2
  have hA : A.toEquiv = ψ.symm.toEquiv := ψ.symm.flipSeqIso_toEquiv u2
  let θ : Iso (G1.flipSeq (es1 ++ u2.map ψ.symm.toEquiv)) G2 :=
    (Iso.ofEq (flipSeq_append_list G1 es1 _) rfl A.symm).trans
      ((Iso.ofEq (flipSeq_append_list G2 es2 u2).symm rfl (Iso.refl _)).trans χ)
  have hθ : ∀ b : G1.Bdry, θ.toEquiv b.1 = (φ b).1 := by
    intro b
    show χ.toEquiv (A.toEquiv.symm b.1) = (φ b).1
    have : A.toEquiv.symm b.1 = ψ.toEquiv b.1 := by
      rw [hA]; rfl
    rw [this, hψ b]
    exact hχ _ (φ b).2
  let B := θ.symm.flipSeqIso es2'
  have hB : B.toEquiv = θ.symm.toEquiv := θ.symm.flipSeqIso_toEquiv es2'
  refine ⟨es1 ++ u2.map ψ.symm.toEquiv ++ es2'.map θ.symm.toEquiv, es3,
    (Iso.ofEq (flipSeq_append_list G1 _ _) rfl B.symm).trans ψ', fun b => ?_⟩
  show ψ'.toEquiv (B.toEquiv.symm b.1) = ((φ.trans φ') b).1
  have : B.toEquiv.symm b.1 = (φ b).1 := by
    rw [hB]
    show θ.toEquiv b.1 = _
    exact hθ b
  rw [this]
  exact hψ' (φ b)

end QuiverMutation.Surfaces
