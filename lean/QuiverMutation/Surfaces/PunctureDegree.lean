import QuiverMutation.Surfaces.PunctureRemove

/-!
# Degree reduction at a puncture (SURF, milestone M5, engine E1)

`exists_flip_lower_puncture`: in a connected gluing with at least two marked points, a puncture with at least two
corners has a flip lowering its number of corners.  Iterating (`exists_enclosed`), some flip sequence encloses a
puncture in a self-folded triangle.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D] (G : Gluing D)

lemma eq_of_vtx_of_fixed {s : D} (hs : ∀ x, G.RotStep x s → x = s) (hs' : ∀ y, G.RotStep s y → y = s) {d : D}
    (hd : (⟦d⟧ : G.Vtx) = ⟦s⟧) : d = s := by
  have key : ∀ a b, EqvGen G.RotStep a b → (a = s ↔ b = s) := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      constructor
      · rintro rfl; exact hs' y hxy
      · rintro rfl; exact hs x hxy
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  exact (key _ _ (Quotient.exact hd)).mpr rfl

lemma vsize_le_one_of {s : D} (h : ∀ d, (⟦d⟧ : G.Vtx) = ⟦s⟧ → d = s) : G.vsize ⟦s⟧ ≤ 1 := by
  unfold vsize
  calc (Finset.univ.filter (fun d => (⟦d⟧ : G.Vtx) = ⟦s⟧)).card ≤ ({s} : Finset D).card := by
        apply Finset.card_le_card
        intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        simp [h d hd]
    _ = 1 := by simp

lemma vtx_alpha_eq {d : D} (hd : G.α d ≠ d) : (⟦G.α d⟧ : G.Vtx) = ⟦G.σ d⟧ := by
  rw [vtx_step G (show G.α (G.α d) ≠ G.α d by rw [G.α2]; exact fun h => hd h.symm), G.α2]

/-- **Degree reduction at a puncture.** -/
theorem exists_flip_lower_puncture (hG : G.Connected) {p : D}
    (hpunct : ∀ d, (⟦d⟧ : G.Vtx) = ⟦p⟧ → G.α d ≠ d) (h2 : 2 ≤ G.vsize ⟦p⟧) (hV : 2 ≤ G.numV) :
    ∃ e q, G.Flippable e ∧ q ≠ e ∧ q ≠ G.α e ∧ (⟦q⟧ : G.Vtx) = ⟦p⟧ ∧
      (G.flip e).vsize ⟦q⟧ < G.vsize ⟦p⟧ := by
  by_contra H
  push_neg at H
  have dec : ∀ e q, G.Flippable e → q ≠ e → q ≠ G.α e → (⟦q⟧ : G.Vtx) = ⟦p⟧ →
      (⟦e⟧ : G.Vtx) = ⟦p⟧ → (⟦G.α e⟧ : G.Vtx) = ⟦p⟧ → (⟦G.σ (G.σ e)⟧ : G.Vtx) ≠ ⟦p⟧ → False := by
    intro e q hf h1 h2' hq he hae hy1
    have hle := H e q hf h1 h2' hq
    have hf' := vsize_flip G hf q h1 h2'
    rw [hq, if_pos he, if_pos hae, if_neg hy1] at hf'
    split_ifs at hf' <;> omega
  -- flipping a loop `l` at `P` whose third corner is not at `P` lowers the degree
  have decLoop : ∀ l, G.Flippable l → (⟦l⟧ : G.Vtx) = ⟦p⟧ → (⟦G.σ l⟧ : G.Vtx) = ⟦p⟧ →
      (⟦G.σ (G.σ l)⟧ : G.Vtx) ≠ ⟦p⟧ → False := by
    intro l hfl hlP hσl hy1
    obtain ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := hfl.six_ne
    refine dec l (G.σ (G.α l)) hfl (Ne.symm h04) (Ne.symm h34) ?_ hlP ?_ hy1
    · rw [← vtx_step G hfl.1]; exact hlP
    · rw [G.vtx_alpha_eq hfl.1]; exact hσl
  have key : ∀ d, (⟦d⟧ : G.Vtx) = ⟦p⟧ → (⟦G.σ d⟧ : G.Vtx) = ⟦p⟧ := by
    intro d hdP
    by_contra hX
    have hd := hpunct d hdP
    have hαd : (⟦G.α d⟧ : G.Vtx) = ⟦G.σ d⟧ := G.vtx_alpha_eq hd
    by_cases hA1 : G.α d = G.σ (G.σ d)
    · -- the class of `d` is `{d}`
      have hfix1 : ∀ x, G.RotStep x d → x = d := by
        rintro x ⟨hx, hxd⟩
        have : G.α x = G.α d := by rw [hA1, hxd, G.σ3]
        exact G.α_injective this
      have hfix2 : ∀ y, G.RotStep d y → y = d := by
        rintro y ⟨-, rfl⟩; rw [hA1, G.σ3]
      have := G.vsize_le_one_of (fun x hx => G.eq_of_vtx_of_fixed hfix1 hfix2 hx)
      rw [hdP] at this; omega
    by_cases hA2 : G.α d = G.σ d
    · -- flip the loop `σ² d`
      have hlP : (⟦G.σ (G.σ d)⟧ : G.Vtx) = ⟦p⟧ := by rw [← hdP, vtx_step G hd, hA2]
      have hlg := hpunct _ hlP
      have hfl : G.Flippable (G.σ (G.σ d)) := by
        refine ⟨hlg, ?_⟩
        rintro (h | h)
        · rw [G.σ3] at h
          apply G.σ_ne_σσ d
          calc G.σ d = G.α d := hA2.symm
            _ = G.α (G.α (G.σ (G.σ d))) := by rw [h]
            _ = G.σ (G.σ d) := G.α2 _
        · have h' : G.α (G.σ (G.σ d)) = G.σ d := by rw [h, G.σ3]
          have : G.σ (G.σ d) = d := by
            calc G.σ (G.σ d) = G.α (G.α (G.σ (G.σ d))) := (G.α2 _).symm
              _ = G.α (G.σ d) := by rw [h']
              _ = d := by rw [← hA2, G.α2]
          exact G.σσ_ne d this
      exact decLoop _ hfl hlP (by rw [G.σ3]; exact hdP)
        (by rw [show G.σ (G.σ (G.σ (G.σ d))) = G.σ d by rw [G.σ3]]; exact hX)
    · have hfd : G.Flippable d := ⟨hd, fun h => h.elim hA2 hA1⟩
      obtain ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := hfd.six_ne
      by_cases hZ : (⟦G.σ (G.σ d)⟧ : G.Vtx) = ⟦p⟧
      · have hlg := hpunct _ hZ
        have hfl : G.Flippable (G.σ (G.σ d)) := by
          refine ⟨hlg, ?_⟩
          rintro (h | h)
          · rw [G.σ3] at h
            apply hA1
            calc G.α d = G.α (G.α (G.σ (G.σ d))) := by rw [h]
              _ = G.σ (G.σ d) := G.α2 _
          · have h1 : G.α (G.σ (G.σ d)) = G.σ d := by rw [h, G.σ3]
            have h' : G.α (G.σ d) = G.σ (G.σ d) := G.α_eq_comm.mp h1
            apply hX
            have hg : G.α (G.σ d) ≠ G.σ d := by rw [h']; exact fun e => G.σ_ne_σσ d e.symm
            rw [vtx_step G hg, h', G.σ3]; exact hdP
        exact decLoop _ hfl hZ (by rw [G.σ3]; exact hdP)
          (by rw [show G.σ (G.σ (G.σ (G.σ d))) = G.σ d by rw [G.σ3]]; exact hX)
      · -- flip `d`: no decrease forces `σ² (α d)` to lie at `P`
        have hq : (⟦G.σ (G.α d)⟧ : G.Vtx) = ⟦p⟧ := by rw [← vtx_step G hd]; exact hdP
        have hle := H d _ hfd (Ne.symm h04) (Ne.symm h34) hq
        have hf' := vsize_flip G hfd _ (Ne.symm h04) (Ne.symm h34)
        rw [hq, if_pos hdP, if_neg (by rw [hαd]; exact hX), if_neg hZ] at hf'
        have hb : (⟦G.σ (G.σ (G.α d))⟧ : G.Vtx) = ⟦p⟧ := by
          by_contra hb; rw [if_neg hb] at hf'; omega
        -- flip `m = σ (α d)`
        have hmg := hpunct _ hq
        have hfm : G.Flippable (G.σ (G.α d)) := by
          refine ⟨hmg, ?_⟩
          rintro (h | h)
          · have hy2 : G.α (G.σ (G.σ (G.α d))) = G.σ (G.α d) := G.α_eq_comm.mp h
            have hfix1 : ∀ x, G.RotStep x (G.σ (G.σ (G.α d))) → x = G.σ (G.σ (G.α d)) := by
              rintro x ⟨hx, hxd⟩
              have e1 : G.α x = G.σ (G.α d) := by
                calc G.α x = G.σ (G.σ (G.σ (G.α x))) := (G.σ3 _).symm
                  _ = G.σ (G.σ (G.σ (G.σ (G.α d)))) := by rw [← hxd]
                  _ = G.σ (G.α d) := G.σ3 _
              calc x = G.α (G.α x) := (G.α2 x).symm
                _ = G.α (G.σ (G.α d)) := by rw [e1]
                _ = G.σ (G.σ (G.α d)) := h
            have hfix2 : ∀ y, G.RotStep (G.σ (G.σ (G.α d))) y → y = G.σ (G.σ (G.α d)) := by
              rintro y ⟨-, rfl⟩; rw [hy2]
            have := G.vsize_le_one_of (fun x hx => G.eq_of_vtx_of_fixed hfix1 hfix2 hx)
            rw [hb] at this; omega
          · rw [G.σ3] at h
            have hm : G.σ (G.α d) = d := G.α_injective h
            apply hA1
            calc G.α d = G.σ (G.σ (G.σ (G.α d))) := (G.σ3 _).symm
              _ = G.σ (G.σ d) := by rw [hm]
        exact decLoop _ hfm hq hb (by rw [G.σ3, hαd]; exact hX)
  -- all darts are at `P`
  have hall : ∀ x, (⟦x⟧ : G.Vtx) = ⟦p⟧ := by
    intro x
    have := hG p x
    induction this with
    | refl => rfl
    | tail _ hbc ih =>
      rcases hbc with rfl | rfl
      · exact key _ ih
      · rw [G.vtx_alpha_eq (hpunct _ ih)]; exact key _ ih
  have : G.numV ≤ 1 := by
    unfold numV
    apply Fintype.card_le_one_iff.mpr
    intro a b
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y => rw [hall x, hall y]
  omega

/-- A connected gluing is contained in any nonempty set of darts closed under `σ` and `α`. -/
lemma card_le_of_closed (hG : G.Connected) (S : Finset D) (x0 : D) (hx0 : x0 ∈ S)
    (hS : ∀ x ∈ S, G.σ x ∈ S ∧ G.α x ∈ S) : Fintype.card D ≤ S.card := by
  have hall : ∀ x, x ∈ S := by
    intro x
    have := hG x0 x
    induction this with
    | refl => exact hx0
    | tail _ hbc ih =>
      rcases hbc with rfl | rfl
      · exact (hS _ ih).1
      · exact (hS _ ih).2
  calc Fintype.card D = (Finset.univ : Finset D).card := rfl
    _ ≤ S.card := Finset.card_le_card (fun x _ => hall x)

/-- Iterating degree reduction: some flip sequence encloses a puncture in a self-folded triangle. -/
theorem exists_enclosed (hG : G.Connected) {p : D} (hpunct : ∀ d, (⟦d⟧ : G.Vtx) = ⟦p⟧ → G.α d ≠ d)
    (hV : 2 ≤ G.numV) : ∃ (es : List D) (q : D),
      (∀ d, (⟦d⟧ : (G.flipSeq es).Vtx) = ⟦q⟧ → G.α d ≠ d) ∧ (G.flipSeq es).vsize ⟦q⟧ = 1 := by
  suffices key : ∀ n, ∀ H : Gluing D, H.α = G.α → H.Connected → 2 ≤ H.numV → ∀ p : D,
      (∀ d, (⟦d⟧ : H.Vtx) = ⟦p⟧ → H.α d ≠ d) → H.vsize ⟦p⟧ ≤ n →
      ∃ (es : List D) (q : D), (∀ d, (⟦d⟧ : (H.flipSeq es).Vtx) = ⟦q⟧ → H.α d ≠ d) ∧
        (H.flipSeq es).vsize ⟦q⟧ = 1 from key _ G rfl hG hV p hpunct le_rfl
  intro n
  induction n with
  | zero => intro H _ _ _ p _ h0; have := H.one_le_vsize p; omega
  | succ n ih =>
    intro H hHα hHc hHV p hp hle
    by_cases h1 : H.vsize ⟦p⟧ = 1
    · exact ⟨[], p, fun d hd => hp d (by rwa [flipSeq_nil] at hd), by rw [flipSeq_nil]; exact h1⟩
    · obtain ⟨e, q, hf, hqe, hqae, hqp, hlt⟩ :=
        H.exists_flip_lower_puncture hHc hp (by have := H.one_le_vsize p; omega) hHV
      have hpq : ∀ d, (⟦d⟧ : (H.flip e).Vtx) = ⟦q⟧ → (H.flip e).α d ≠ d := by
        intro d hd
        rw [flip_vtx_eq_iff hf, flipLabel_of_ne hqe hqae] at hd
        show H.α d ≠ d
        by_cases h1 : d = e
        · rw [h1]; exact hf.1
        by_cases h2 : d = H.α e
        · rw [h2, H.α2]; exact fun h => hf.1 h.symm
        · rw [flipLabel_of_ne h1 h2] at hd
          exact hp d (hd.trans hqp)
      obtain ⟨es, q', h1', h2'⟩ := ih (H.flip e) (by rw [flip_α, hHα]) (hHc.flip e)
        (by rw [numV_flip]; exact hHV) q hpq (by omega)
      exact ⟨e :: es, q', h1', h2'⟩

end Gluing

end QuiverMutation.Surfaces
