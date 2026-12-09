import QuiverMutation.Surfaces2.Cut

/-!
# A non-separating arc (SURF2, engine E4)

In a connected closed gluing some arc can be cut without disconnecting the surface (`exists_connected_cut`).
Proof: otherwise take an arc `d` whose side `S d` (the darts reachable from `d` after cutting) is smallest; the
arc of `σ d` lies in `S d` and one of its sides is strictly contained in `S d`.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal Gluing

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D] (G : Gluing D)

/-- The darts reachable from `d` after cutting the arc of `d`. -/
noncomputable def cutReach (d : D) : Finset D :=
  by classical exact Finset.univ.filter (fun x => ReflTransGen (G.cutG d).CStep d x)

lemma mem_cutReach {d x : D} : x ∈ G.cutReach d ↔ ReflTransGen (G.cutG d).CStep d x := by
  classical
  unfold cutReach
  simp

/-- If `α d` can be reached from `d` after cutting, the cut gluing is still connected. -/
lemma connected_cut_of_mem (hG : G.Connected) {d : D} (h : G.α d ∈ G.cutReach d) : (G.cutG d).Connected := by
  rw [mem_cutReach] at h
  have hall : ∀ y, ReflTransGen (G.cutG d).CStep d y := by
    intro y
    have := hG d y
    induction this with
    | refl => exact ReflTransGen.refl
    | tail _ hbc ih =>
      rename_i b c _
      rcases hbc with rfl | rfl
      · exact ih.trans (ReflTransGen.single (Or.inl rfl))
      · by_cases h1 : b = d
        · subst h1; exact h
        by_cases h2 : b = G.α d
        · subst h2; rw [G.α2]
        · exact ih.trans (ReflTransGen.single (Or.inr (cutG_α_of G d h1 h2).symm))
  intro x y
  exact (cstep_reach_symm _ (hall x)).trans (hall y)

lemma cutReach_σ {d x : D} (hx : x ∈ G.cutReach d) : G.σ x ∈ G.cutReach d := by
  rw [mem_cutReach] at hx ⊢
  exact hx.trans (ReflTransGen.single (Or.inl rfl))

lemma cutReach_α {d x : D} (hd : G.α d ∉ G.cutReach d) (hx : x ∈ G.cutReach d) (hxd : x ≠ d) :
    G.α x ∈ G.cutReach d := by
  have hxa : x ≠ G.α d := fun h => hd (h ▸ hx)
  rw [mem_cutReach] at hx ⊢
  exact hx.trans (ReflTransGen.single (Or.inr (cutG_α_of G d hxd hxa).symm))

lemma self_mem_cutReach (d : D) : d ∈ G.cutReach d := by
  rw [mem_cutReach]

/-- A side not containing `d` of an arc inside the side of `d` is contained in the side of `d`. -/
lemma cutReach_subset {d f : D} (hd : G.α d ∉ G.cutReach d) (hf : f ∈ G.cutReach d)
    (hdf : d ∉ G.cutReach f) : G.cutReach f ⊆ G.cutReach d := by
  intro x hx
  have hx' := (G.mem_cutReach).mp hx
  induction hx' with
  | refl => exact hf
  | tail hp hbc ih =>
    rename_i b c
    have hb : b ∈ G.cutReach f := (G.mem_cutReach).mpr hp
    have hbd : b ≠ d := fun h => hdf (h ▸ hb)
    have ih' := ih hb
    rcases hbc with rfl | rfl
    · exact G.cutReach_σ ih'
    · by_cases h1 : b = f
      · subst h1; rw [cutG_α_d]; exact ih'
      by_cases h2 : b = G.α f
      · subst h2; rw [cutG_α_αd]; exact ih'
      · rw [cutG_α_of G f h1 h2]; exact G.cutReach_α hd ih' hbd

/-- **A non-separating arc**: in a connected closed gluing, some arc can be cut keeping the gluing connected. -/
theorem exists_connected_cut (hG : G.Connected) (hcl : ∀ x, G.α x ≠ x) (d0 : D) :
    ∃ d, (G.cutG d).Connected := by
  classical
  by_contra hno
  push_neg at hno
  have hside : ∀ d, G.α d ∉ G.cutReach d := fun d h => hno d (G.connected_cut_of_mem hG h)
  obtain ⟨d, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun d => (G.cutReach d).card)
    ⟨d0, Finset.mem_univ _⟩
  have hd := hside d
  set e := G.σ d with he
  have heS : e ∈ G.cutReach d := G.cutReach_σ (G.self_mem_cutReach d)
  have hed : e ≠ d := G.σne d
  have haeS : G.α e ∈ G.cutReach d := G.cutReach_α hd heS hed
  have smaller : ∀ f, f ∈ G.cutReach d → d ∉ G.cutReach f → False := by
    intro f hf hdf
    have hsub := G.cutReach_subset hd hf hdf
    have hss : G.cutReach f ⊂ G.cutReach d :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hdf (h ▸ G.self_mem_cutReach d)⟩
    have := Finset.card_lt_card hss
    have := hmin f (Finset.mem_univ _)
    omega
  by_cases h1 : d ∈ G.cutReach e
  · by_cases h2 : d ∈ G.cutReach (G.α e)
    · apply hside e
      rw [mem_cutReach] at h1 h2 ⊢
      rw [cutG_αd] at h2
      exact h1.trans (cstep_reach_symm _ h2)
    · exact smaller _ haeS h2
  · exact smaller _ heS h1

end Gluing

end QuiverMutation.Surfaces
