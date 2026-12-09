import QuiverMutation.Surfaces.Boundary

/-!
# The combinatorial surface type (SURF, milestone M4)

A bordered surface with marked points `(S, M)` is determined up to homeomorphism by the genus `g`, the number `b`
of boundary components, the numbers of marked points on them, and the number `p` of punctures ([FST, §2]).  For a
gluing these data are combinatorial:
* `c` = number of boundary segments = number of marked points on the boundary (`bdryCount`),
* the boundary components are the orbits of `bsucc` (`bcomp`), with `bsucc` recording the cyclic order,
* `p = |M| − c` (`numPunct`), `n` = number of arcs, `F` = number of triangles,
* the Euler characteristic `χ = |M| − (n + c) + F` and `2g = 2 − χ − b` (`genus2`).

`SameType G1 G2` records: same number of darts (equivalently of triangles), same number of marked points, and a
bijection of boundary segments commuting with `bsucc`.  `SameType.genus2_eq`, `SameType.numPunct_eq`: such gluings
have the same genus and number of punctures (and boundary data), i.e. the same surface type.  (That the glued
surfaces are then homeomorphic is the classification of surfaces, which is outside the library; the isotopy-level
statements of [FST] are not formalized.)

Also: `Iso.Bmat_arcMap` — isomorphic triangulations have the same signed adjacency matrix up to the induced bijection
of arcs.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Boundary segments. -/
abbrev Bdry (G : Gluing D) := {b : D // G.α b = b}

/-- The boundary successor as a map of boundary segments. -/
noncomputable def bsuccB (G : Gluing D) (b : G.Bdry) : G.Bdry := ⟨G.bsucc b.1, (G.bsucc_spec b.2).1⟩

/-- The gluing is connected (the triangles form a connected surface). -/
def Connected (G : Gluing D) : Prop := ∀ d d', ReflTransGen (fun x y => y = G.σ x ∨ y = G.α x) d d'

/-- Number of boundary segments (= number of marked points on the boundary). -/
noncomputable def bdryCount (G : Gluing D) : ℕ := Fintype.card G.Bdry

/-- Number of glued darts (twice the number of arcs). -/
noncomputable def gluedCount (G : Gluing D) : ℕ := Fintype.card {d : D // G.α d ≠ d}

/-- Boundary components: classes of boundary segments under `bsucc`. -/
def bcompSetoid (G : Gluing D) : Setoid G.Bdry := EqvGen.setoid (fun a b => b = G.bsuccB a)

open Classical in
/-- The number `b` of boundary components. -/
noncomputable def bcomp (G : Gluing D) : ℕ := Fintype.card (Quotient G.bcompSetoid)

/-- The number of punctures `p = |M| − c`. -/
noncomputable def numPunct (G : Gluing D) : ℤ := (G.numV : ℤ) - G.bdryCount

/-- Euler characteristic `χ = |M| − (n + c) + F` with `2n = |D| − c`, `3F = |D|`. -/
noncomputable def euler2 (G : Gluing D) : ℤ :=
  6 * (G.numV : ℤ) - 3 * ((Fintype.card D : ℤ) - G.bdryCount) - 6 * G.bdryCount + 2 * Fintype.card D

/-- Six times the Euler characteristic `6χ` (`euler2` is `6χ`). Twice the genus, `2g = 2 − χ − b`, scaled by 6:
`genus12 = 6 · 2g = 12 − 6χ − 6b`. -/
noncomputable def genus12 (G : Gluing D) : ℤ := 12 - G.euler2 - 6 * G.bcomp

end Gluing

variable {D1 D2 : Type*} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]

/-- Two gluings of the same combinatorial surface type. -/
structure SameType (G1 : Gluing D1) (G2 : Gluing D2) where
  card_eq : Fintype.card D1 = Fintype.card D2
  numV_eq : G1.numV = G2.numV
  bdry : G1.Bdry ≃ G2.Bdry
  bsucc_comm : ∀ b, bdry (G1.bsuccB b) = G2.bsuccB (bdry b)

namespace SameType

variable {G1 : Gluing D1} {G2 : Gluing D2} (T : SameType G1 G2)
include T

lemma bdryCount_eq : G1.bdryCount = G2.bdryCount := Fintype.card_congr T.bdry

lemma bcomp_eq : G1.bcomp = G2.bcomp := by
  classical
  unfold Gluing.bcomp
  refine Fintype.card_congr (Quotient.congr T.bdry fun a b => ?_)
  show EqvGen _ a b ↔ EqvGen _ (T.bdry a) (T.bdry b)
  have key : ∀ x y, (y = G1.bsuccB x) ↔ (T.bdry y = G2.bsuccB (T.bdry x)) := by
    intro x y
    rw [← T.bsucc_comm, T.bdry.injective.eq_iff]
  constructor
  · intro h
    induction h with
    | rel x y hxy => exact EqvGen.rel _ _ ((key x y).mp hxy)
    | refl x => exact EqvGen.refl _
    | symm x y _ ih => exact EqvGen.symm _ _ ih
    | trans x y z _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
  · intro h
    have : ∀ u v, EqvGen (fun a b => b = G2.bsuccB a) u v →
        EqvGen (fun a b => b = G1.bsuccB a) (T.bdry.symm u) (T.bdry.symm v) := by
      intro u v huv
      induction huv with
      | rel x y hxy =>
        refine EqvGen.rel _ _ ((key _ _).mpr ?_)
        simpa using hxy
      | refl x => exact EqvGen.refl _
      | symm x y _ ih => exact EqvGen.symm _ _ ih
      | trans x y z _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
    simpa using this _ _ h

/-- Same number of punctures. -/
lemma numPunct_eq : G1.numPunct = G2.numPunct := by
  unfold Gluing.numPunct; rw [T.numV_eq, T.bdryCount_eq]

/-- Same Euler characteristic. -/
lemma euler2_eq : G1.euler2 = G2.euler2 := by
  unfold Gluing.euler2; rw [T.numV_eq, T.bdryCount_eq, T.card_eq]

/-- **Same genus**: gluings of the same combinatorial type have the same genus (and the same Euler characteristic,
number of boundary components with their marked points, and number of punctures). -/
lemma genus12_eq : G1.genus12 = G2.genus12 := by
  unfold Gluing.genus12; rw [T.euler2_eq, T.bcomp_eq]

end SameType

/-! ### Isomorphisms and signed adjacency matrices -/

namespace Gluing.Iso

variable {G1 : Gluing D1} {G2 : Gluing D2} (ψ : Iso G1 G2)

lemma arcOf_map (d : D1) : arcOf G2.α (ψ.toEquiv d) =
    (arcOf G1.α d).map (fun a => ⟨Sym2.map ψ.toEquiv a.1, by
      obtain ⟨x, hx, hax⟩ := a.2
      exact ⟨ψ.toEquiv x, by rw [← ψ.map_α]; exact fun h => hx (ψ.toEquiv.injective h),
        by rw [hax, Sym2.map_pair_eq, ψ.map_α]⟩⟩) := by
  unfold arcOf
  by_cases h : G1.α d = d
  · rw [dif_pos h, dif_pos (by rw [← ψ.map_α, h])]; rfl
  · rw [dif_neg h, dif_neg (by rw [← ψ.map_α]; exact fun h' => h (ψ.toEquiv.injective h'))]
    simp only [Option.map_some, Option.some.injEq]
    apply Subtype.ext
    simp [Sym2.map_pair_eq, ψ.map_α]

/-- The bijection of arcs induced by an isomorphism. -/
def arcMap (a : Arc G1.α) : Arc G2.α := ⟨Sym2.map ψ.toEquiv a.1, by
  obtain ⟨x, hx, hax⟩ := a.2
  exact ⟨ψ.toEquiv x, by rw [← ψ.map_α]; exact fun h => hx (ψ.toEquiv.injective h),
    by rw [hax, Sym2.map_pair_eq, ψ.map_α]⟩⟩

lemma arcOf_map' (d : D1) : arcOf G2.α (ψ.toEquiv d) = (arcOf G1.α d).map ψ.arcMap := ψ.arcOf_map d

lemma arcMap_injective : Function.Injective ψ.arcMap := by
  intro a b h
  apply Subtype.ext
  have := congrArg Subtype.val h
  simp only [arcMap] at this
  exact Sym2.map.injective ψ.toEquiv.injective this

lemma SF_map (d : D1) : G2.SF (ψ.toEquiv d) ↔ G1.SF d := by
  unfold SF
  simp only [← ψ.map_σ, ← ψ.map_α, ψ.toEquiv.injective.eq_iff]

lemma piD_map (d : D1) : G2.piD (ψ.toEquiv d) = (G1.piD d).map ψ.arcMap := by
  unfold piD
  simp only [← ψ.map_σ, ← ψ.map_α, ψ.toEquiv.injective.eq_iff]
  split_ifs <;> exact ψ.arcOf_map' _

lemma piA_map (a : Arc G1.α) : G2.piA (ψ.arcMap a) = (G1.piA a).map ψ.arcMap := by
  have h2 : arcOf G2.α (ψ.toEquiv (rep a)) = some (ψ.arcMap a) := by
    rw [ψ.arcOf_map', arcOf_rep]; rfl
  rw [G2.piA_eq h2, ψ.piD_map]
  rfl

lemma chi_map (a : Arc G1.α) (d : D1) : G2.chi (ψ.arcMap a) (ψ.toEquiv d) = G1.chi a d := by
  unfold chi
  rw [ψ.piA_map, ψ.arcOf_map']
  have hinj := ψ.arcMap_injective
  congr 1
  apply propext
  cases arcOf G1.α d <;> cases G1.piA a <;> simp [hinj.eq_iff]

/-- Isomorphic triangulations have the same signed adjacency matrix, up to the induced bijection of arcs. -/
theorem Bmat_arcMap (a b : Arc G1.α) : G2.Bmat (ψ.arcMap a) (ψ.arcMap b) = G1.Bmat a b := by
  unfold Bmat
  refine (Fintype.sum_equiv ψ.toEquiv _ _ (fun d => ?_)).symm
  rw [← ψ.map_σ, ψ.chi_map, ψ.chi_map, ψ.chi_map, ψ.chi_map]
  simp only [ψ.SF_map]

end Gluing.Iso

end QuiverMutation.Surfaces
