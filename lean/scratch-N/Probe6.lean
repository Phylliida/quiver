import Mathlib

open HNNExtension

namespace WPProbe

variable {P : Type} [Group P]

/-- Theorem 8 step: in the HNN extension with A = B and φ = id, `t` commutes with `of g` iff `g ∈ A`. -/
theorem t_comm_iff (A : Subgroup P) (g : P) :
    (t : HNNExtension P A A (MulEquiv.refl A)) * of g = of g * t ↔ g ∈ A := by
  constructor
  · intro h
    by_contra hg
    let w : NormalWord.ReducedWord P A A :=
      ⟨g⁻¹, [(1, g), (-1, 1)], by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        intro hmem
        simp [HNNExtension.toSubgroup] at hmem
        exact absurd hmem hg⟩
    have hprod : NormalWord.ReducedWord.prod (MulEquiv.refl A) w = 1 := by
      simp only [NormalWord.ReducedWord.prod, w, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, Units.val_one, zpow_one, Units.val_neg, zpow_neg, map_one, mul_one, map_inv]
      rw [h]; group
    have := ReducedWord.toList_eq_nil_of_mem_of_range (MulEquiv.refl A) w (by rw [hprod]; exact one_mem _)
    simp [w] at this
  · intro hg
    have := t_mul_of (φ := MulEquiv.refl A) ⟨g, hg⟩
    simpa using this

structure HNNData (G : Type) [Group G] where
  H : Subgroup G
  K : Subgroup G
  φ : H ≃* K

structure Tower (G : Type) [Group G] where
  P : Type
  [grp : Group P]
  emb : G →* P
  inj : Function.Injective emb
  letters : List P

attribute [instance] Tower.grp

variable {G : Type} [Group G]

noncomputable def HNNData.transport (d : HNNData G) {Q : Type} [Group Q] (f : G →* Q) (hf : Function.Injective f) :
    d.H.map f ≃* d.K.map f :=
  (d.H.equivMapOfInjective f hf).symm.trans (d.φ.trans (d.K.equivMapOfInjective f hf))

noncomputable def Tower.ext (E : Tower G) (d : HNNData G) : Tower G where
  P := HNNExtension E.P (d.H.map E.emb) (d.K.map E.emb) (d.transport E.emb E.inj)
  emb := HNNExtension.of.comp E.emb
  inj := (HNNExtension.of_injective _).comp E.inj
  letters := HNNExtension.t :: E.letters.map HNNExtension.of

def Tower.base (G : Type) [Group G] : Tower G := ⟨G, MonoidHom.id G, Function.injective_id, []⟩

noncomputable def tower (G : Type) [Group G] : List (HNNData G) → Tower G
  | [] => Tower.base G
  | d :: ds => (tower G ds).ext d

theorem tower_letters_length (ds : List (HNNData G)) : (tower G ds).letters.length = ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [tower, Tower.ext, ih]

end WPProbe
