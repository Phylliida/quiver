import QuiverMutation.Surfaces.Bases

/-!
# Flip-connectivity for genus-0 surfaces with at most two boundary components (SURF, milestone M5)

`flip_connected_genus0` = [FST, Prop 3.8] modulo the mapping class group, for bordered surfaces of genus `0` with at
most two boundary components (disks and annuli with any number of punctures and marked points, spheres with
punctures): two triangulations of the same combinatorial surface type are related by flips and an isomorphism
extending the given boundary correspondence.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal Gluing

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

lemma bcomp_eq_bdryCount (G : Gluing D) (hcomp : ∀ b, G.α b = b → G.bsucc b = b) : G.bcomp = G.bdryCount := by
  classical
  unfold bcomp bdryCount
  have hid : ∀ b, G.bsuccB b = b := fun b => Subtype.ext (hcomp b.1 b.2)
  have key : ∀ a b, EqvGen (fun a c => c = G.bsuccB a) a b → a = b := by
    intro a b hab
    induction hab with
    | rel x y hxy => rw [hxy, hid]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  have hbij : Function.Bijective (fun b : G.Bdry => (⟦b⟧ : Quotient G.bcompSetoid)) :=
    ⟨fun a b h => key a b (Quotient.exact h), fun q => Quotient.inductionOn q (fun b => ⟨b, rfl⟩)⟩
  exact (Fintype.card_of_bijective hbij).symm

lemma bdryCount_le_numV (G : Gluing D) : G.bdryCount ≤ G.numV := by
  classical
  let f : G.Bdry → G.Vtx := fun b => ⟦b.1⟧
  exact Fintype.card_le_of_injective f (fun a b h => Subtype.ext (G.eq_of_bdry_of_vtx a.2 b.2 h))

lemma numV_pos (G : Gluing D) (d : D) : 1 ≤ G.numV :=
  Fintype.card_pos_iff.mpr ⟨⟦d⟧⟩

end Gluing

/-- The class of gluings of genus `0` with at most two boundary components, as a predicate for `ConnUpTo`. -/
def genus0Class : ∀ {D : Type} [Fintype D] [DecidableEq D], Gluing D → Prop := fun G => G.Genus0B

theorem connUpTo_genus0 : ∀ n, ConnUpTo genus0Class n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro D1 D2 _ _ _ _ G1 G2 hc1 hc2 T hP hmeas
  have hPflip : ∀ {D : Type} [Fintype D] [DecidableEq D] (G : Gluing D) (es : List D),
      genus0Class G → genus0Class (G.flipSeq es) := fun G es h => Genus0B.flipSeq h es
  have hPear : ∀ {D : Type} [Fintype D] [DecidableEq D] {H : Gluing D} {s : D} {T : Finset D}
      (hE : Gluing.IsEar H s T), genus0Class H → genus0Class (earRemove hE) := fun hE h => Genus0B.ear hE h
  have hPrem : ∀ {D : Type} [Fintype D] [DecidableEq D] {H : Gluing D} {q : D} (hP : Gluing.PData H q),
      genus0Class H → genus0Class (removeP hP) := fun hP h => Genus0B.remove hP h
  by_cases h3 : Fintype.card D1 ≤ 3
  · exact base_card3 T h3
  by_cases hb : ∃ b : G1.Bdry, G1.bsucc b.1 ≠ b.1
  · obtain ⟨b, hb⟩ := hb
    exact ear_step hPflip hPear (IH (Fintype.card D1 + G1.gluedCount - 5) (by omega)) hc1 hc2 T hP b hb
      (by omega) (by omega)
  push_neg at hb
  have hcomp : ∀ b, G1.α b = b → G1.bsucc b = b := fun b hb' => hb ⟨b, hb'⟩
  have hd : Nonempty D1 := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨d⟩ := hd
  have hV1 := G1.numV_pos d
  have hcV := G1.bdryCount_le_numV
  have hbc := G1.bcomp_eq_bdryCount hcomp
  obtain ⟨hg, hb2⟩ := hP
  -- arithmetic consequences of genus 0
  have hN : (Fintype.card D1 : ℤ) = 6 * G1.numV + 3 * G1.bdryCount - 12 := by
    unfold genus12 euler2 at hg
    rw [hbc] at hg hb2
    linarith
  rw [hbc] at hb2
  by_cases hE1 : (∃ p : D1, ∀ d, (⟦d⟧ : G1.Vtx) = ⟦p⟧ → G1.α d ≠ d) ∧ 2 ≤ G1.numV ∧ 9 ≤ Fintype.card D1
  · obtain ⟨⟨p, hp⟩, hV, h9⟩ := hE1
    exact e1_step hPflip hPrem (IH (Fintype.card D1 + G1.gluedCount - 12) (by omega)) hc1 hc2 T ⟨hg, by
      rw [hbc]; exact hb2⟩ hp hV hcomp h9 (by omega)
  · -- small cases
    by_cases hpunct : ∃ p : D1, ∀ d, (⟦d⟧ : G1.Vtx) = ⟦p⟧ → G1.α d ≠ d
    · obtain ⟨p, hp⟩ := hpunct
      have hlt := G1.bdryCount_lt_of_puncture hp
      have hV : 2 ≤ G1.numV ∨ G1.numV = 1 := by omega
      rcases hV with hV | hV
      · have h9 : Fintype.card D1 < 9 := by
          by_contra h; exact hE1 ⟨⟨p, hp⟩, hV, by omega⟩
        -- thrice-punctured sphere
        have hc0 : G1.bdryCount = 0 := by omega
        have hV3 : G1.numV = 3 := by omega
        exact base_S3 hc1 hc2 T (by omega) hc0 hV3
      · exfalso; omega
    · push_neg at hpunct
      have hle : G1.numV ≤ G1.bdryCount := by
        by_contra h; push_neg at h
        obtain ⟨p, hp⟩ := G1.exists_puncture_of_lt h
        obtain ⟨d', hd', hd''⟩ := hpunct p
        exact hp d' hd' hd''
      have hc2' : G1.bdryCount = 2 := by omega
      exact base_A11 hc1 hc2 T (by omega) hcomp hc2'

end QuiverMutation.Surfaces
