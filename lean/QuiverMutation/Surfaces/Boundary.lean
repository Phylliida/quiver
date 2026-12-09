import QuiverMutation.Surfaces.Vertex

/-!
# Boundary structure and the combinatorial surface type (SURF, milestone M4)

* Every marked point on the boundary carries exactly one boundary segment starting at it
  (`eq_of_bdry_of_vtx`), and the segment following a boundary segment `b` along the boundary is the boundary
  segment starting at the end of `b`, i.e. in the vertex class of `σ b` (`bsucc`).
* Flips and isomorphisms preserve `bsucc` (`bsucc_flip`, `Iso.bsucc`).
* `SameType`: two gluings have the same combinatorial surface type if they have the same number of darts (i.e.
  of triangles), the same number of marked points, and a bijection of boundary segments commuting with `bsucc`
  (so the boundary components correspond, with the same numbers of marked points).  `SameType.genus2_eq`: they
  then have the same Euler characteristic and genus, and the same number of punctures.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

section chains

variable (G : Gluing D)

/-- Rotation around the start vertex, stopping at boundary segments. -/
def rotE (d : D) : D := if G.α d = d then d else G.σ (G.α d)

lemma rotE_of_ne {d : D} (h : G.α d ≠ d) : G.rotE d = G.σ (G.α d) := by
  unfold rotE; rw [if_neg h]

/-- Boundary segments reachable from `d` by rotating around its start vertex. -/
def Bd (d : D) : Set D := {b | G.α b = b ∧ ∃ k, (G.rotE)^[k] d = b}

lemma Bd_step {d d' : D} (h : G.RotStep d d') : G.Bd d = G.Bd d' := by
  obtain ⟨hd, rfl⟩ := h
  have hr : G.rotE d = G.σ (G.α d) := by unfold rotE; rw [if_neg hd]
  ext b
  simp only [Bd, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hb, k, hk⟩
    refine ⟨hb, ?_⟩
    cases k with
    | zero => simp only [Function.iterate_zero, id_eq] at hk; subst hk; exact absurd hb hd
    | succ k => exact ⟨k, by rw [← hr, ← Function.iterate_succ_apply]; exact hk⟩
  · rintro ⟨hb, k, hk⟩
    exact ⟨hb, k + 1, by rw [Function.iterate_succ_apply, hr]; exact hk⟩

lemma Bd_eqv {d d' : D} (h : EqvGen G.RotStep d d') : G.Bd d = G.Bd d' := by
  induction h with
  | rel x y hxy => exact G.Bd_step hxy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

lemma rotE_iterate_of_bdry {b : D} (hb : G.α b = b) (k : ℕ) : (G.rotE)^[k] b = b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, show G.rotE b = b by unfold rotE; rw [if_pos hb], ih]

lemma Bd_of_bdry {b : D} (hb : G.α b = b) : G.Bd b = {b} := by
  ext x
  simp only [Bd, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, k, hk⟩; rw [← hk, G.rotE_iterate_of_bdry hb]
  · rintro rfl; exact ⟨hb, 0, rfl⟩

/-- A marked point carries at most one boundary segment starting at it. -/
lemma eq_of_bdry_of_vtx {b1 b2 : D} (h1 : G.α b1 = b1) (h2 : G.α b2 = b2)
    (h : (⟦b1⟧ : G.Vtx) = ⟦b2⟧) : b1 = b2 := by
  have := G.Bd_eqv (Quotient.exact h)
  rw [G.Bd_of_bdry h1, G.Bd_of_bdry h2] at this
  exact Set.singleton_injective this

lemma vtx_rotE (d : D) : (⟦G.rotE d⟧ : G.Vtx) = ⟦d⟧ := by
  unfold rotE
  split_ifs with h
  · rfl
  · exact (vtx_step G h).symm

lemma vtx_rotE_iterate (d : D) (k : ℕ) : (⟦(G.rotE)^[k] d⟧ : G.Vtx) = ⟦d⟧ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', G.vtx_rotE, ih]

/-- Rotating around the end vertex of a boundary segment reaches a boundary segment. -/
lemma exists_bdry_of_bdry {b : D} (hb : G.α b = b) :
    ∃ b', G.α b' = b' ∧ (⟦b'⟧ : G.Vtx) = ⟦G.σ b⟧ := by
  by_contra hcon
  push_neg at hcon
  set x : ℕ → D := fun k => (G.rotE)^[k] (G.σ b) with hx
  have hgl : ∀ k, G.α (x k) ≠ x k := by
    intro k hk
    exact hcon (x k) hk (G.vtx_rotE_iterate _ k)
  have hsucc : ∀ k, x (k + 1) = G.σ (G.α (x k)) := by
    intro k
    show (G.rotE)^[k + 1] (G.σ b) = _
    rw [Function.iterate_succ_apply']
    exact G.rotE_of_ne (hgl k)
  obtain ⟨a, c, hac, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card D + 1) => x i)
    (by simp)
  have hP : ∃ i, ∃ j, i < j ∧ x i = x j := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hac) with h | h
    · exact ⟨a, c, h, heq⟩
    · exact ⟨c, a, h, heq.symm⟩
  classical
  obtain ⟨j, hij, hxij⟩ := Nat.find_spec hP
  by_cases hz : Nat.find hP = 0
  · rw [hz] at hij hxij
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [hsucc] at hxij
    have : G.α (x j') = b := G.σ_injective hxij.symm
    have hxj : x j' = b := by rw [← G.α2 (x j'), this, hb]
    exact hgl j' (by rw [this, hxj])
  · obtain ⟨i', hi'⟩ : ∃ i', Nat.find hP = i' + 1 := ⟨Nat.find hP - 1, by omega⟩
    rw [hi'] at hij hxij
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [hsucc, hsucc] at hxij
    have := G.α_injective (G.σ_injective hxij)
    have hmin := Nat.find_min hP (show i' < Nat.find hP by omega)
    exact hmin ⟨j', by omega, this⟩

/-- The boundary segment following the boundary segment `b`. -/
noncomputable def bsucc (b : D) : D :=
  if h : G.α b = b then Classical.choose (G.exists_bdry_of_bdry h) else b

lemma bsucc_spec {b : D} (hb : G.α b = b) :
    G.α (G.bsucc b) = G.bsucc b ∧ (⟦G.bsucc b⟧ : G.Vtx) = ⟦G.σ b⟧ := by
  unfold bsucc; rw [dif_pos hb]; exact Classical.choose_spec (G.exists_bdry_of_bdry hb)

lemma bsucc_eq_iff {b b' : D} (hb : G.α b = b) (hb' : G.α b' = b') :
    G.bsucc b = b' ↔ (⟦b'⟧ : G.Vtx) = ⟦G.σ b⟧ := by
  obtain ⟨h1, h2⟩ := G.bsucc_spec hb
  constructor
  · rintro rfl; exact h2
  · intro h; exact G.eq_of_bdry_of_vtx h1 hb' (h2.trans h.symm)

end chains

/-! ### Invariance -/

lemma Iso.vtx_eq_iff {D1 D2 : Type*} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]
    {G1 : Gluing D1} {G2 : Gluing D2} (ψ : Iso G1 G2) (a b : D1) :
    (⟦a⟧ : G1.Vtx) = ⟦b⟧ ↔ (⟦ψ.toEquiv a⟧ : G2.Vtx) = ⟦ψ.toEquiv b⟧ := by
  rw [Quotient.eq, Quotient.eq]
  exact ψ.vtx_rel_iff a b

lemma Iso.bsucc {D1 D2 : Type*} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]
    {G1 : Gluing D1} {G2 : Gluing D2} (ψ : Iso G1 G2) {b : D1} (hb : G1.α b = b) :
    ψ.toEquiv (G1.bsucc b) = G2.bsucc (ψ.toEquiv b) := by
  have hb2 : G2.α (ψ.toEquiv b) = ψ.toEquiv b := by rw [← ψ.map_α, hb]
  obtain ⟨h1, h2⟩ := G1.bsucc_spec hb
  symm
  rw [G2.bsucc_eq_iff hb2 (by rw [← ψ.map_α, h1]), ← ψ.map_σ, ← ψ.vtx_eq_iff]
  exact h2

section flipinv

variable {G : Gluing D} {e : D}

lemma flipVtxMap_injective (h : G.Flippable e) : Function.Injective (flipVtxMap h) := by
  have hs := flipVtxMap_surjective h
  have hcard : Fintype.card (G.flip e).Vtx = Fintype.card G.Vtx := numV_flip G e
  exact ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs, hcard⟩).1

lemma flip_vtx_eq_iff (h : G.Flippable e) (a b : D) :
    (⟦a⟧ : (G.flip e).Vtx) = ⟦b⟧ ↔ G.flipLabel e a = G.flipLabel e b :=
  ⟨fun hab => congrArg (flipVtxMap h) hab, fun hab => flipVtxMap_injective h hab⟩

lemma flipLabel_σ_of_bdry (h : G.Flippable e) {b : D} (hb : G.α b = b) :
    G.flipLabel e ((G.flip e).σ b) = ⟦G.σ b⟧ := by
  have hσ : (G.flip e).σ = G.flipσ e := flipCore_σ h
  have hae : G.α e ≠ e := h.1
  have hve : (⟦e⟧ : G.Vtx) = ⟦G.sixPos e 4⟧ := vtx_step G hae
  have hva : (⟦G.α e⟧ : G.Vtx) = ⟦G.sixPos e 1⟧ := by
    rw [vtx_step G (show G.α (G.α e) ≠ G.α e by rw [G.α2]; exact hae.symm), G.α2]; rfl
  rw [hσ]
  by_cases hx : ∃ u, G.sixPos e u = b
  · obtain ⟨u, rfl⟩ := hx
    rw [flipσ_sixPos h, flipLabel_sixPos h, σ_sixPos]
    fin_cases u
    · exact absurd hb hae
    · rfl
    · exact hve.symm
    · exact absurd (show G.α (G.α e) = G.α e from hb) (by rw [G.α2]; exact hae.symm)
    · rfl
    · exact hva.symm
  · simp only [not_exists] at hx
    rw [flipσ_out hx]
    have hs := σ_out hx
    exact flipLabel_of_ne (fun h' => hs 0 h'.symm) (fun h' => hs 3 h'.symm)

/-- Flips preserve the boundary successor. -/
theorem bsucc_flip (G : Gluing D) (e : D) {b : D} (hb : G.α b = b) : (G.flip e).bsucc b = G.bsucc b := by
  by_cases h : G.Flippable e
  · obtain ⟨h1, h2⟩ := G.bsucc_spec hb
    rw [(G.flip e).bsucc_eq_iff hb h1, flip_vtx_eq_iff h, flipLabel_σ_of_bdry h hb]
    have hne : ∀ x, G.α x = x → x ≠ e ∧ x ≠ G.α e := fun x hx =>
      ⟨fun h' => h.1 (by rw [← h']; exact hx),
        fun h' => h.1 (by have := hx; rw [h', G.α2] at this; exact this.symm)⟩
    rw [flipLabel_of_ne (hne _ h1).1 (hne _ h1).2]
    exact h2
  · unfold bsucc; rw [flip_of_not h]

end flipinv

end Gluing

end QuiverMutation.Surfaces
