import QuiverMutation.Surfaces.PunctureDegree

/-!
# Producing a removable enclosed puncture (SURF, milestone M5, engine E1)

`exists_PData`: in a connected gluing with a puncture, at least two marked points, all boundary components with one
marked point, and at least three triangles, some flip sequence produces an enclosed puncture whose surrounding
triangle has two glued sides (`PData`).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D] (G : Gluing D)

lemma eq_of_vsize_one {q : D} (h : G.vsize ⟦q⟧ = 1) {d : D} (hd : (⟦d⟧ : G.Vtx) = ⟦q⟧) : d = q := by
  unfold vsize at h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have hd' : d ∈ Finset.univ.filter (fun x => (⟦x⟧ : G.Vtx) = ⟦q⟧) := by simp [hd]
  have hq' : q ∈ Finset.univ.filter (fun x => (⟦x⟧ : G.Vtx) = ⟦q⟧) := by simp
  rw [ha] at hd' hq'
  rw [Finset.mem_singleton.mp hd', Finset.mem_singleton.mp hq']

/-- Facts about an enclosed puncture `q` (`α q = σ² q`) whose loop `σ q` is glued. -/
structure Encl (G : Gluing D) (q : D) : Prop where
  hq : G.α q = G.σ (G.σ q)
  hr : G.α (G.σ q) ≠ G.σ q

namespace Encl

variable {G} {q : D} (hE : Encl G q)
include hE

lemma tri_ne : ∀ a b : Fin 3, G.σ^[a] (G.α (G.σ q)) ≠ G.σ^[b] q := by
  have hq := hE.hq
  have h0 : G.α (G.σ q) ≠ q := fun h => G.σ_ne_σσ q (by
    calc G.σ q = G.α (G.α (G.σ q)) := (G.α2 _).symm
      _ = G.α q := by rw [h]
      _ = G.σ (G.σ q) := hq)
  have h1 : G.α (G.σ q) ≠ G.σ q := hE.hr
  have h2 : G.α (G.σ q) ≠ G.σ (G.σ q) := fun h => G.σne q (by
    calc G.σ q = G.α (G.α (G.σ q)) := (G.α2 _).symm
      _ = G.α (G.σ (G.σ q)) := by rw [h]
      _ = q := by rw [← hq, G.α2])
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp only [Function.iterate_zero, id_eq, Function.iterate_one,
    Function.iterate_succ_apply', Fin.isValue] at hab
  · exact h0 hab
  · exact h1 hab
  · exact h2 hab
  · exact h2 (by rw [← G.σ3 (G.α (G.σ q)), hab])
  · exact h0 (G.σ_injective hab)
  · exact h1 (G.σ_injective hab)
  · exact h1 (by rw [← G.σ3 (G.α (G.σ q)), hab])
  · exact h2 (by rw [← G.σ3 (G.α (G.σ q)), hab])
  · exact h0 (G.σ_injective (G.σ_injective hab))

lemma nine : G.α (G.σ q) ≠ q ∧ G.α (G.σ q) ≠ G.σ q ∧ G.α (G.σ q) ≠ G.σ (G.σ q) ∧
    G.σ (G.α (G.σ q)) ≠ q ∧ G.σ (G.α (G.σ q)) ≠ G.σ q ∧ G.σ (G.α (G.σ q)) ≠ G.σ (G.σ q) ∧
    G.σ (G.σ (G.α (G.σ q))) ≠ q ∧ G.σ (G.σ (G.α (G.σ q))) ≠ G.σ q ∧
    G.σ (G.σ (G.α (G.σ q))) ≠ G.σ (G.σ q) :=
  ⟨hE.tri_ne 0 0, hE.tri_ne 0 1, hE.tri_ne 0 2, hE.tri_ne 1 0, hE.tri_ne 1 1, hE.tri_ne 1 2,
    hE.tri_ne 2 0, hE.tri_ne 2 1, hE.tri_ne 2 2⟩

end Encl

namespace Encl

variable {G} {q : D} (hE : Encl G q)
include hE

lemma vtx_r_u : (⟦G.σ (G.α (G.σ q))⟧ : G.Vtx) = ⟦G.α (G.σ q)⟧ := by
  have hq := hE.hq
  -- `r` is a loop: both ends at the start of `σ q`
  have e1 : (⟦G.σ (G.α (G.σ q))⟧ : G.Vtx) = ⟦G.σ q⟧ := by
    rw [G.vtx_alpha_eq (by rw [G.α2]; exact fun h => hE.hr h.symm) |>.symm.trans (by rw [G.α2])]
  have e2 : (⟦G.α (G.σ q)⟧ : G.Vtx) = ⟦G.σ (G.σ q)⟧ := by
    rw [vtx_step G (show G.α (G.α (G.σ q)) ≠ G.α (G.σ q) by rw [G.α2]; exact fun h => hE.hr h.symm), G.α2]
  have e3 : (⟦G.σ (G.σ q)⟧ : G.Vtx) = ⟦G.σ q⟧ := by
    have hg : G.α (G.σ (G.σ q)) ≠ G.σ (G.σ q) := by
      rw [show G.α (G.σ (G.σ q)) = q by rw [← hq, G.α2]]; exact fun h => G.σσ_ne q h.symm
    rw [vtx_step G hg, show G.α (G.σ (G.σ q)) = q by rw [← hq, G.α2]]
  rw [e1, e2, e3]

lemma q_not_six {e : D} (he : G.Flippable e) (hT : ∀ u, G.sixPos e u ≠ q ∧ G.sixPos e u ≠ G.σ q) :
    G.flipσ e q = G.σ q ∧ G.flipσ e (G.σ q) = G.σ (G.σ q) :=
  ⟨flipσ_out (fun u => (hT u).1), flipσ_out (fun u => (hT u).2)⟩

end Encl

/-- If the triangle around the loop has a boundary side `u`, flipping `v` produces removable data. -/
lemma Encl.fix_u {G : Gluing D} {q : D} (hE : Encl G q) (hcomp : ∀ b, G.α b = b → G.bsucc b = b)
    (hu : G.α (G.σ (G.α (G.σ q))) = G.σ (G.α (G.σ q)))
    (hv : G.α (G.σ (G.σ (G.α (G.σ q)))) ≠ G.σ (G.σ (G.α (G.σ q)))) :
    PData (G.flip (G.σ (G.σ (G.α (G.σ q))))) q := by
  obtain ⟨n00, n01, n02, n10, n11, n12, n20, n21, n22⟩ := hE.nine
  have hq := hE.hq
  have hσv : G.σ (G.σ (G.σ (G.α (G.σ q)))) = G.α (G.σ q) := G.σ3 _
  have hσσv : G.σ (G.σ (G.σ (G.σ (G.α (G.σ q))))) = G.σ (G.α (G.σ q)) := by rw [hσv]
  -- `v` is flippable
  have hfv : G.Flippable (G.σ (G.σ (G.α (G.σ q)))) := by
    refine ⟨hv, ?_⟩
    rintro (h | h)
    · rw [hσv] at h
      exact n21 (by rw [← G.α2 (G.σ (G.σ (G.α (G.σ q)))), h, G.α2])
    · rw [hσσv] at h
      apply hv
      calc G.α (G.σ (G.σ (G.α (G.σ q)))) = G.σ (G.α (G.σ q)) := h
        _ = G.α (G.σ (G.α (G.σ q))) := hu.symm
        _ = G.α (G.α (G.σ (G.σ (G.α (G.σ q))))) := by rw [h]
        _ = G.σ (G.σ (G.α (G.σ q))) := G.α2 _
  obtain ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := hfv.six_ne
  have hσ' : (G.flip (G.σ (G.σ (G.α (G.σ q))))).σ = G.flipσ (G.σ (G.σ (G.α (G.σ q)))) := flipCore_σ hfv
  have aq : G.α (G.σ (G.σ (G.α (G.σ q)))) ≠ q := fun h => n22 (by
    rw [← G.α2 (G.σ (G.σ (G.α (G.σ q)))), h, hq])
  have aσq : G.α (G.σ (G.σ (G.α (G.σ q)))) ≠ G.σ q := fun h => G.σσ_ne (G.α (G.σ q)) (by
    rw [← G.α2 (G.σ (G.σ (G.α (G.σ q)))), h])
  have hout : ∀ u, G.sixPos (G.σ (G.σ (G.α (G.σ q)))) u ≠ q ∧
      G.sixPos (G.σ (G.σ (G.α (G.σ q)))) u ≠ G.σ q := by
    intro u
    fin_cases u
    · exact ⟨n20, n21⟩
    · exact ⟨fun h => n00 (by rw [← hσv]; exact h), fun h => n01 (by rw [← hσv]; exact h)⟩
    · exact ⟨fun h => n10 (by rw [← hσσv]; exact h), fun h => n11 (by rw [← hσσv]; exact h)⟩
    · exact ⟨aq, aσq⟩
    · have h4 : G.σ (G.α (G.σ (G.σ (G.α (G.σ q))))) ≠ q := fun h => n20 (by
        have e : G.α (G.σ (G.σ (G.α (G.σ q)))) = G.σ (G.σ q) := by
          rw [← G.σ3 (G.α (G.σ (G.σ (G.α (G.σ q))))), h]
        calc G.σ (G.σ (G.α (G.σ q))) = G.α (G.α (G.σ (G.σ (G.α (G.σ q))))) := (G.α2 _).symm
          _ = G.α (G.σ (G.σ q)) := by rw [e]
          _ = q := by rw [← hq, G.α2])
      exact ⟨h4, fun h => aq (G.σ_injective h)⟩
    · have h5 : G.σ (G.σ (G.α (G.σ (G.σ (G.α (G.σ q)))))) ≠ q := fun h => aσq (by
        rw [← G.σ3 (G.α (G.σ (G.σ (G.α (G.σ q))))), h])
      have h5' : G.σ (G.σ (G.α (G.σ (G.σ (G.α (G.σ q)))))) ≠ G.σ q := fun h => n20 (by
        have eα : G.α (G.σ (G.σ (G.α (G.σ q)))) = G.σ (G.σ q) := by
          rw [← G.σ3 (G.α (G.σ (G.σ (G.α (G.σ q))))), h]
        calc G.σ (G.σ (G.α (G.σ q))) = G.α (G.α (G.σ (G.σ (G.α (G.σ q))))) := (G.α2 _).symm
          _ = G.α (G.σ (G.σ q)) := by rw [eα]
          _ = q := by rw [← hq, G.α2])
      exact ⟨h5, h5'⟩
  have e0 : (G.flip (G.σ (G.σ (G.α (G.σ q))))).σ q = G.σ q := by
    rw [hσ']; exact flipσ_out (fun u => (hout u).1)
  have e0' : (G.flip (G.σ (G.σ (G.α (G.σ q))))).σ (G.σ q) = G.σ (G.σ q) := by
    rw [hσ']; exact flipσ_out (fun u => (hout u).2)
  have e1 : (G.flip (G.σ (G.σ (G.α (G.σ q))))).σ (G.α (G.σ q)) = G.α (G.σ (G.σ (G.α (G.σ q)))) := by
    rw [hσ']
    have := flipσ_sixPos hfv 1
    rw [show G.sixPos (G.σ (G.σ (G.α (G.σ q)))) 1 = G.α (G.σ q) from hσv] at this
    exact this
  have e2 : (G.flip (G.σ (G.σ (G.α (G.σ q))))).σ (G.α (G.σ (G.σ (G.α (G.σ q))))) =
      G.σ (G.σ (G.α (G.σ (G.σ (G.α (G.σ q)))))) := by
    rw [hσ']; exact flipσ_sixPos hfv 3
  have hαf : (G.flip (G.σ (G.σ (G.α (G.σ q))))).α = G.α := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hαf, e0, e0']; exact hq
  · rw [hαf, e0]; exact hE.hr
  · rw [hαf, e0, e1, G.α2]; exact fun h => hv h.symm
  · rw [hαf, e0, e1, e2]
    intro hy2
    have hb1 : G.bsucc (G.σ (G.σ (G.α (G.σ (G.σ (G.α (G.σ q))))))) = G.σ (G.α (G.σ q)) := by
      rw [G.bsucc_eq_iff hy2 hu, G.σ3, G.vtx_alpha_eq hv, hσv]
      exact hE.vtx_r_u
    have := G.bsucc_injective hy2 hu (hb1.trans (hcomp _ hu).symm)
    exact h25 (by rw [hσσv]; exact this.symm)
  · rw [hαf, e0, e1, e2, G.α2]; exact h05

/-- If the triangle around the loop has a boundary side `v`, flipping `u` produces removable data. -/
lemma Encl.fix_v {G : Gluing D} {q : D} (hE : Encl G q) (hcomp : ∀ b, G.α b = b → G.bsucc b = b)
    (hv : G.α (G.σ (G.σ (G.α (G.σ q)))) = G.σ (G.σ (G.α (G.σ q))))
    (hu : G.α (G.σ (G.α (G.σ q))) ≠ G.σ (G.α (G.σ q))) :
    PData (G.flip (G.σ (G.α (G.σ q)))) q := by
  obtain ⟨n00, n01, n02, n10, n11, n12, n20, n21, n22⟩ := hE.nine
  have hq := hE.hq
  have hσσu : G.σ (G.σ (G.σ (G.α (G.σ q)))) = G.α (G.σ q) := G.σ3 _
  have hfu : G.Flippable (G.σ (G.α (G.σ q))) := by
    refine ⟨hu, ?_⟩
    rintro (h | h)
    · apply G.σ_ne_σσ (G.α (G.σ q))
      calc G.σ (G.α (G.σ q)) = G.α (G.α (G.σ (G.α (G.σ q)))) := (G.α2 _).symm
        _ = G.α (G.σ (G.σ (G.α (G.σ q)))) := by rw [h]
        _ = G.σ (G.σ (G.α (G.σ q))) := hv
    · rw [hσσu] at h
      exact n11 (by rw [← G.α2 (G.σ (G.α (G.σ q))), h, G.α2])
  obtain ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := hfu.six_ne
  have hσ' : (G.flip (G.σ (G.α (G.σ q)))).σ = G.flipσ (G.σ (G.α (G.σ q))) := flipCore_σ hfu
  have aq : G.α (G.σ (G.α (G.σ q))) ≠ q := fun h => n12 (by
    rw [← G.α2 (G.σ (G.α (G.σ q))), h, hq])
  have aσq : G.α (G.σ (G.α (G.σ q))) ≠ G.σ q := fun h => G.σne (G.α (G.σ q)) (by
    rw [← G.α2 (G.σ (G.α (G.σ q))), h])
  have aσσq : G.α (G.σ (G.α (G.σ q))) ≠ G.σ (G.σ q) := fun h => n10 (by
    calc G.σ (G.α (G.σ q)) = G.α (G.α (G.σ (G.α (G.σ q)))) := (G.α2 _).symm
      _ = G.α (G.σ (G.σ q)) := by rw [h]
      _ = q := by rw [← hq, G.α2])
  have x2q : G.σ (G.α (G.σ (G.α (G.σ q)))) ≠ q := fun h => aσσq (by
    rw [← G.σ3 (G.α (G.σ (G.α (G.σ q)))), h])
  have x2σq : G.σ (G.α (G.σ (G.α (G.σ q)))) ≠ G.σ q := fun h => aq (G.σ_injective h)
  have y2q : G.σ (G.σ (G.α (G.σ (G.α (G.σ q))))) ≠ q := fun h => aσq (by
    rw [← G.σ3 (G.α (G.σ (G.α (G.σ q)))), h])
  have y2σq : G.σ (G.σ (G.α (G.σ (G.α (G.σ q))))) ≠ G.σ q := fun h => x2q (G.σ_injective h)
  have hout : ∀ u, G.sixPos (G.σ (G.α (G.σ q))) u ≠ q ∧ G.sixPos (G.σ (G.α (G.σ q))) u ≠ G.σ q := by
    intro u
    fin_cases u
    · exact ⟨n10, n11⟩
    · exact ⟨n20, n21⟩
    · exact ⟨fun h => n00 (by rw [← hσσu]; exact h), fun h => n01 (by rw [← hσσu]; exact h)⟩
    · exact ⟨aq, aσq⟩
    · exact ⟨x2q, x2σq⟩
    · exact ⟨y2q, y2σq⟩
  have e0 : (G.flip (G.σ (G.α (G.σ q)))).σ q = G.σ q := by
    rw [hσ']; exact flipσ_out (fun u => (hout u).1)
  have e0' : (G.flip (G.σ (G.α (G.σ q)))).σ (G.σ q) = G.σ (G.σ q) := by
    rw [hσ']; exact flipσ_out (fun u => (hout u).2)
  have e1 : (G.flip (G.σ (G.α (G.σ q)))).σ (G.α (G.σ q)) = G.σ (G.α (G.σ (G.α (G.σ q)))) := by
    rw [hσ']
    have := flipσ_sixPos hfu 2
    rw [show G.sixPos (G.σ (G.α (G.σ q))) 2 = G.α (G.σ q) from hσσu] at this
    exact this
  have e2 : (G.flip (G.σ (G.α (G.σ q)))).σ (G.σ (G.α (G.σ (G.α (G.σ q))))) = G.σ (G.α (G.σ q)) := by
    rw [hσ']; exact flipσ_sixPos hfu 4
  have hαf : (G.flip (G.σ (G.α (G.σ q)))).α = G.α := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hαf, e0, e0']; exact hq
  · rw [hαf, e0]; exact hE.hr
  · rw [hαf, e0, e1]
    intro hx2
    have hvv : (⟦G.σ (G.σ (G.α (G.σ q)))⟧ : G.Vtx) = ⟦G.σ (G.α (G.σ (G.α (G.σ q))))⟧ := by
      have hb := (G.bsucc_eq_iff hv hv).mp (hcomp _ hv)
      rw [hb, hσσu, ← vtx_step G hu, hE.vtx_r_u]
    exact h14 (G.eq_of_bdry_of_vtx hv hx2 hvv)
  · rw [hαf, e0, e1, e2]; exact hu
  · rw [hαf, e0, e1, e2]
    intro h
    apply G.σne (G.α (G.σ (G.α (G.σ q))))
    calc G.σ (G.α (G.σ (G.α (G.σ q)))) = G.α (G.α (G.σ (G.α (G.σ (G.α (G.σ q)))))) := (G.α2 _).symm
      _ = G.α (G.σ (G.α (G.σ q))) := by rw [h]

/-- **Removable enclosed puncture.** -/
theorem exists_PData (hG : G.Connected) {p : D} (hpunct : ∀ d, (⟦d⟧ : G.Vtx) = ⟦p⟧ → G.α d ≠ d)
    (hV : 2 ≤ G.numV) (hcomp : ∀ b, G.α b = b → G.bsucc b = b) (hcard : 9 ≤ Fintype.card D) :
    ∃ (es : List D) (q : D), PData (G.flipSeq es) q := by
  obtain ⟨es, q, hpq, h1⟩ := G.exists_enclosed hG hpunct hV
  set H := G.flipSeq es with hH
  have hHc : H.Connected := hG.flipSeq es
  have hcompH : ∀ b, H.α b = b → H.bsucc b = b := fun b hb => by
    rw [hH, bsucc_flipSeq G es hb]; exact hcomp b hb
  have hqg : H.α q ≠ q := hpq q rfl
  have hq : H.α q = H.σ (H.σ q) := by
    have e := H.eq_of_vsize_one h1 (vtx_step H hqg).symm
    calc H.α q = H.σ (H.σ (H.σ (H.α q))) := (H.σ3 _).symm
      _ = H.σ (H.σ q) := by rw [e]
  have hr : H.α (H.σ q) ≠ H.σ q := by
    intro hr
    have := H.card_le_of_closed hHc {q, H.σ q, H.σ (H.σ q)} q (by simp) (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have hαa : H.α (H.σ (H.σ q)) = q := by rw [← hq, H.α2]
      rcases hx with h | h | h <;> rw [h]
      · simp [hq]
      · simp [hr]
      · simp [H.σ3, hαa])
    have := (Finset.card_le_three).trans' this
    omega
  have hE : Encl H q := ⟨hq, hr⟩
  have huv : H.α (H.σ (H.α (H.σ q))) ≠ H.σ (H.σ (H.α (H.σ q))) := by
    intro huv
    have hαr : H.α (H.α (H.σ q)) = H.σ q := H.α2 _
    have hvu : H.α (H.σ (H.σ (H.α (H.σ q)))) = H.σ (H.α (H.σ q)) := H.α_eq_comm.mp huv
    have := H.card_le_of_closed hHc {q, H.σ q, H.σ (H.σ q), H.α (H.σ q), H.σ (H.α (H.σ q)),
      H.σ (H.σ (H.α (H.σ q)))} q (by simp) (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have hαa : H.α (H.σ (H.σ q)) = q := by rw [← hq, H.α2]
      rcases hx with h | h | h | h | h | h <;> rw [h]
      · simp [hq]
      · simp
      · simp [H.σ3, hαa]
      · simp [hαr]
      · simp [huv]
      · simp [H.σ3, hvu])
    have h6 : ({q, H.σ q, H.σ (H.σ q), H.α (H.σ q), H.σ (H.α (H.σ q)),
        H.σ (H.σ (H.α (H.σ q)))} : Finset D).card ≤ 6 := by
      apply (Finset.card_insert_le _ _).trans
      apply Nat.succ_le_succ
      apply (Finset.card_insert_le _ _).trans
      apply Nat.succ_le_succ
      apply (Finset.card_insert_le _ _).trans
      apply Nat.succ_le_succ
      exact Finset.card_le_three
    omega
  by_cases hu : H.α (H.σ (H.α (H.σ q))) = H.σ (H.α (H.σ q))
  · have hv : H.α (H.σ (H.σ (H.α (H.σ q)))) ≠ H.σ (H.σ (H.α (H.σ q))) := by
      intro hv
      have hb : H.bsucc (H.σ (H.α (H.σ q))) = H.σ (H.σ (H.α (H.σ q))) :=
        (H.bsucc_eq_iff hu hv).mpr rfl
      rw [hcompH _ hu] at hb
      exact H.σ_ne_σσ _ hb
    exact ⟨es ++ [_], q, by rw [flipSeq_append]; exact hE.fix_u hcompH hu hv⟩
  by_cases hv : H.α (H.σ (H.σ (H.α (H.σ q)))) = H.σ (H.σ (H.α (H.σ q)))
  · exact ⟨es ++ [_], q, by rw [flipSeq_append]; exact hE.fix_v hcompH hv hu⟩
  · exact ⟨es, q, ⟨hq, hr, hu, hv, huv⟩⟩

end Gluing

end QuiverMutation.Surfaces
