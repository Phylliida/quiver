import QuiverMutation.Surfaces2.CutType

/-!
# The cut step (SURF2, engine E4)

Two connected closed gluings with a single marked point and the same number of darts are cut along non-separating
arcs; the cut gluings (two one-segment boundary components each) are compared by the induction hypothesis with
the boundary correspondence `d1 ↦ d2`, `α d1 ↦ α d2`, and the result is reglued.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal Gluing

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

lemma closed_of_bdryCount (G : Gluing D) (h : G.bdryCount = 0) (x : D) : G.α x ≠ x := by
  intro hx
  unfold bdryCount at h
  exact (Fintype.card_eq_zero_iff.mp h).false ⟨x, hx⟩

lemma bdryCount_of_closed (G : Gluing D) (h : ∀ x, G.α x ≠ x) : G.bdryCount = 0 := by
  unfold bdryCount
  exact Fintype.card_eq_zero_iff.mpr ⟨fun b => h b.1 b.2⟩

end Gluing

variable {D1 D2 : Type*} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]

/-- The boundary correspondence of the two cuts. -/
def cutBdry {G1 : Gluing D1} {G2 : Gluing D2} (hcl1 : ∀ x, G1.α x ≠ x) (hcl2 : ∀ x, G2.α x ≠ x)
    (h1 : G1.numV = 1) (h2 : G2.numV = 1) (d1 : D1) (d2 : D2) :
    (G1.cutG d1).Bdry ≃ (G2.cutG d2).Bdry where
  toFun := fun b => if b.1 = d1 then ⟨d2, cutG_α_d G2 d2⟩ else ⟨G2.α d2, cutG_α_αd G2 d2⟩
  invFun := fun b => if b.1 = d2 then ⟨d1, cutG_α_d G1 d1⟩ else ⟨G1.α d1, cutG_α_αd G1 d1⟩
  left_inv := by
    intro b
    have hb := (cutG_bdry_iff hcl1 h1 d1 b.1).mp b.2
    have hne2 : G2.α d2 ≠ d2 := hcl2 d2
    by_cases h : b.1 = d1
    · simp only [h, if_true]; exact Subtype.ext h.symm
    · simp only [h, if_false, hne2]
      exact Subtype.ext (hb.resolve_left h).symm
  right_inv := by
    intro b
    have hb := (cutG_bdry_iff hcl2 h2 d2 b.1).mp b.2
    have hne1 : G1.α d1 ≠ d1 := hcl1 d1
    by_cases h : b.1 = d2
    · simp only [h, if_true]; exact Subtype.ext h.symm
    · simp only [h, if_false, hne1]
      exact Subtype.ext (hb.resolve_left h).symm

/-- **The cut step** for closed surfaces with one marked point. -/
theorem e4_step {P : ∀ {D : Type} [Fintype D] [DecidableEq D], Gluing D → Prop}
    (hPcut : ∀ {D : Type} [Fintype D] [DecidableEq D] {H : Gluing D} (d : D), P H → P (H.cutG d))
    {n : ℕ} (IH : ConnUpTo P n) {D1 D2 : Type} [Fintype D1] [DecidableEq D1] [Fintype D2]
    [DecidableEq D2] {G1 : Gluing D1} {G2 : Gluing D2} (hc1 : G1.Connected) (hc2 : G2.Connected)
    (T : SameType G1 G2) (hPG : P G1) (hcl1 : ∀ x, G1.α x ≠ x) (hV1 : G1.numV = 1) (x0 : D1)
    (hn : Fintype.card D1 + G1.gluedCount ≤ n + 2) : FlipIso G1 G2 T.bdry := by
  classical
  have hcl2 : ∀ x, G2.α x ≠ x :=
    G2.closed_of_bdryCount (by rw [← T.bdryCount_eq]; exact G1.bdryCount_of_closed hcl1)
  have hV2 : G2.numV = 1 := T.numV_eq ▸ hV1
  have hx0 : Nonempty D2 := by
    have : 0 < Fintype.card D2 := T.card_eq ▸ Fintype.card_pos_iff.mpr ⟨x0⟩
    exact Fintype.card_pos_iff.mp this
  obtain ⟨y0⟩ := hx0
  obtain ⟨d1, hcut1⟩ := G1.exists_connected_cut hc1 hcl1 x0
  obtain ⟨d2, hcut2⟩ := G2.exists_connected_cut hc2 hcl2 y0
  let φ := cutBdry hcl1 hcl2 hV1 hV2 d1 d2
  have hφcomm : ∀ b, φ ((G1.cutG d1).bsuccB b) = (G2.cutG d2).bsuccB (φ b) := by
    intro b
    have hb := (cutG_bdry_iff hcl1 hV1 d1 b.1).mp b.2
    have e1 : (G1.cutG d1).bsuccB b = b := by
      apply Subtype.ext
      show (G1.cutG d1).bsucc b.1 = b.1
      rcases hb with h | h <;> rw [h]
      · exact bsucc_cutG_d hcl1 hV1 d1
      · exact bsucc_cutG_αd hcl1 hV1 d1
    rw [e1]
    apply Subtype.ext
    show (φ b).1 = (G2.cutG d2).bsucc (φ b).1
    have hb2 := (cutG_bdry_iff hcl2 hV2 d2 (φ b).1).mp (φ b).2
    rcases hb2 with h | h <;> rw [h]
    · exact (bsucc_cutG_d hcl2 hV2 d2).symm
    · exact (bsucc_cutG_αd hcl2 hV2 d2).symm
  let ST : SameType (G1.cutG d1) (G2.cutG d2) :=
    { card_eq := T.card_eq
      numV_eq := by rw [numV_cutG hcl1 hV1 d1, numV_cutG hcl2 hV2 d2]
      bdry := φ
      bsucc_comm := hφcomm }
  have hg := G1.gluedCount_cutG d1 (hcl1 d1)
  obtain ⟨es1, es2, ψ, hψ⟩ := IH _ _ (G1.cutG d1) (G2.cutG d2) hcut1 hcut2 ST (hPcut d1 hPG) (by omega)
  obtain ⟨es1', h1'⟩ := G1.cutG_flipSeq d1 es1
  obtain ⟨es2', h2'⟩ := G2.cutG_flipSeq d2 es2
  let ψ' : Iso ((G1.flipSeq es1').cutG d1) ((G2.flipSeq es2').cutG d2) := Iso.ofEq h1'.symm h2' ψ
  have hd1 : ψ'.toEquiv d1 = d2 := by
    have := hψ ⟨d1, cutG_α_d G1 d1⟩
    show ψ.toEquiv d1 = d2
    rw [show ψ.toEquiv d1 = _ from this]
    show (φ ⟨d1, _⟩).1 = d2
    simp [φ, cutBdry]
  have hd2 : ψ'.toEquiv ((G1.flipSeq es1').α d1) = (G2.flipSeq es2').α d2 := by
    have := hψ ⟨G1.α d1, cutG_α_αd G1 d1⟩
    show ψ.toEquiv (G1.α d1) = G2.α d2
    rw [show ψ.toEquiv (G1.α d1) = _ from this]
    show (φ ⟨G1.α d1, _⟩).1 = G2.α d2
    simp [φ, cutBdry, hcl1 d1]
  exact ⟨es1', es2', ψ'.reglue hd1 hd2, fun b => absurd b.2 (hcl1 b.1)⟩

end QuiverMutation.Surfaces
