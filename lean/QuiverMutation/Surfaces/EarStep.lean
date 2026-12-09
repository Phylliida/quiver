import QuiverMutation.Surfaces.Ear

/-!
# The ear step of the flip-connectivity induction (SURF, milestone M5)

* `FlipIso G1 G2 φ`: `G1` and `G2` become isomorphic after flips, by an isomorphism extending the boundary
  correspondence `φ`.
* `ConnUpTo n`: `FlipIso` holds for all connected gluings of the same surface type whose number of darts plus
  number of glued darts is at most `n`.
* `ear_step`: if a boundary component of `G1` has at least two marked points (and `G1` has more than one
  triangle), `FlipIso G1 G2 φ` follows from `ConnUpTo n` for `n` at least the measure of the ear removal.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

lemma numV_flipSeq (G : Gluing D) (es : List D) : (G.flipSeq es).numV = G.numV := by
  induction es using List.reverseRecOn with
  | nil => rw [flipSeq_nil]
  | append_singleton es e ih => rw [flipSeq_append, numV_flip, ih]

lemma bsuccB_flipSeq (G : Gluing D) (es : List D) (b : G.Bdry) :
    (G.flipSeq es).bsuccB b = G.bsuccB b :=
  Subtype.ext (G.bsucc_flipSeq es b.2)

/-- A triangle all of whose sides are boundary segments is a whole connected component. -/
lemma card_le_three_of_bdry_triangle {G : Gluing D} (hG : G.Connected) {s : D} (h0 : G.α s = s)
    (h1 : G.α (G.σ s) = G.σ s) (h2 : G.α (G.σ (G.σ s)) = G.σ (G.σ s)) : Fintype.card D ≤ 3 := by
  have hall : ∀ d, d = s ∨ d = G.σ s ∨ d = G.σ (G.σ s) := by
    intro d
    have := hG s d
    induction this with
    | refl => exact Or.inl rfl
    | tail _ hbc ih =>
      rcases hbc with rfl | rfl
      · rcases ih with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (G.σ3 s)
      · rcases ih with rfl | rfl | rfl
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
  have : (Finset.univ : Finset D) ⊆ {s, G.σ s, G.σ (G.σ s)} := by
    intro d _; rcases hall d with h | h | h <;> simp [h]
  calc Fintype.card D = (Finset.univ : Finset D).card := rfl
    _ ≤ ({s, G.σ s, G.σ (G.σ s)} : Finset D).card := Finset.card_le_card this
    _ ≤ 3 := Finset.card_le_three

lemma card_earT (G : Gluing D) (s : D) : (earT G s).card = 3 := by
  unfold earT
  rw [Finset.card_insert_of_notMem, Finset.card_pair (G.σ_ne_σσ s)]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun h => G.σne s h.symm, fun h => G.σσ_ne s h.symm⟩

namespace IsEar

variable {G : Gluing D} {s : D} {T : Finset D} (hE : IsEar G s T)
include hE

lemma bsucc_σσ : G.bsucc (G.σ (G.σ s)) = s := by
  rw [G.bsucc_eq_iff hE.ha hE.hs, G.σ3]

lemma bsucc_ne_s_of_not {x : D} (hx : G.α x = x) (hxT : x ∉ T) : G.bsucc x ≠ s := by
  intro h
  have := G.bsucc_injective hx hE.ha (h.trans hE.bsucc_σσ.symm)
  exact hxT (by rw [this]; exact hE.a_mem)

lemma bsucc_mem_iff {x : D} (hx : G.α x = x) (hxs : x = s ∨ x ∉ T) :
    G.bsucc x ∈ T ↔ G.bsucc x = G.σ (G.σ s) := by
  have hb := (G.bsucc_spec hx).1
  constructor
  · intro h
    rcases (hE.hT _).mp h with h' | h' | h'
    · exfalso
      rcases hxs with rfl | hxT
      · have := G.bsucc_injective hx hE.ha (h'.trans hE.bsucc_σσ.symm)
        exact G.σσ_ne x this.symm
      · exact hE.bsucc_ne_s_of_not hx hxT h'
    · exfalso; rw [h'] at hb; exact hE.hu hb
    · exact h'
  · intro h; rw [h]; exact hE.a_mem

/-- The boundary successor of the ear removal, explicitly. -/
lemma bsucc_remove_val (b : {d : D // d ∉ T}) (hb : (earRemove hE).α b = b) :
    ((earRemove hE).bsucc b).1 =
      if b.1 = G.α (G.σ s) then (if G.bsucc s = G.σ (G.σ s) then G.α (G.σ s) else G.bsucc s)
      else (if G.bsucc b.1 = G.σ (G.σ s) then G.α (G.σ s) else G.bsucc b.1) := by
  have hauT := hE.au_not_mem
  have hau'' : (earRemove hE).α ⟨G.α (G.σ s), hauT⟩ = ⟨G.α (G.σ s), hauT⟩ :=
    hE.earRemove_α_of_mem (by show G.α (G.α (G.σ s)) ∈ T; rw [G.α2]; exact hE.u_mem)
  have hbdry : ∀ y (hy : y ∉ T), G.α y = y → (earRemove hE).α ⟨y, hy⟩ = ⟨y, hy⟩ := by
    intro y hy hy'
    exact Subtype.ext (by rw [hE.earRemove_α_of_not (d := ⟨y, hy⟩) (by rw [hy']; exact hy)]; exact hy')
  by_cases h1 : b.1 = G.α (G.σ s)
  · rw [if_pos h1]
    have hσb : (⟦G.σ b.1⟧ : G.Vtx) = ⟦G.bsucc s⟧ := by
      rw [h1, ← hE.vtx_u, (G.bsucc_spec hE.hs).2]
    by_cases h2 : G.bsucc s = G.σ (G.σ s)
    · rw [if_pos h2]
      have : (earRemove hE).bsucc b = ⟨G.α (G.σ s), hauT⟩ := by
        rw [hE.bsucc_remove_iff hb hau'', hσb, h2, hE.vtx_a]
      rw [this]
    · rw [if_neg h2]
      have hT' : G.bsucc s ∉ T := fun h => h2 ((hE.bsucc_mem_iff hE.hs (Or.inl rfl)).mp h)
      have : (earRemove hE).bsucc b = ⟨G.bsucc s, hT'⟩ := by
        rw [hE.bsucc_remove_iff hb (hbdry _ hT' (G.bsucc_spec hE.hs).1), hσb]
      rw [this]
  · rw [if_neg h1]
    have hbG : G.α b.1 = b.1 := by
      by_cases hm : G.α b.1 ∈ T
      · exact absurd (hE.alpha_mem_earT b.2 hm) h1
      · have := congrArg Subtype.val hb
        rw [hE.earRemove_α_of_not hm] at this
        exact this
    have hσb : (⟦G.σ b.1⟧ : G.Vtx) = ⟦G.bsucc b.1⟧ := (G.bsucc_spec hbG).2.symm
    by_cases h2 : G.bsucc b.1 = G.σ (G.σ s)
    · rw [if_pos h2]
      have : (earRemove hE).bsucc b = ⟨G.α (G.σ s), hauT⟩ := by
        rw [hE.bsucc_remove_iff hb hau'', hσb, h2, hE.vtx_a]
      rw [this]
    · rw [if_neg h2]
      have hT' : G.bsucc b.1 ∉ T := fun h => h2 ((hE.bsucc_mem_iff hbG (Or.inr b.2)).mp h)
      have : (earRemove hE).bsucc b = ⟨G.bsucc b.1, hT'⟩ := by
        rw [hE.bsucc_remove_iff hb (hbdry _ hT' (G.bsucc_spec hbG).1), hσb]
      rw [this]

end IsEar

end Gluing

/-! ### The induction statement -/

open Gluing

/-- `G1` and `G2` are related by flips and an isomorphism extending the boundary correspondence `φ`. -/
def FlipIso {D1 D2 : Type*} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]
    (G1 : Gluing D1) (G2 : Gluing D2) (φ : G1.Bdry ≃ G2.Bdry) : Prop :=
  ∃ (es1 : List D1) (es2 : List D2) (ψ : Gluing.Iso (G1.flipSeq es1) (G2.flipSeq es2)),
    ∀ b : G1.Bdry, ψ.toEquiv b.1 = (φ b).1

/-- Flip-connectivity modulo isomorphism for gluings in the class `P` with measure (number of darts plus number of
glued darts) at most `n`. -/
def ConnUpTo (P : ∀ {D : Type} [Fintype D] [DecidableEq D], Gluing D → Prop) (n : ℕ) : Prop :=
  ∀ (D1 D2 : Type) [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]
    (G1 : Gluing D1) (G2 : Gluing D2), G1.Connected → G2.Connected → ∀ T : SameType G1 G2,
    P G1 → Fintype.card D1 + G1.gluedCount ≤ n → FlipIso G1 G2 T.bdry

section

variable {D1 D2 : Type*} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]

/-- Flipping both gluings keeps the surface type (with the same boundary correspondence). -/
def SameType.flipSeq {G1 : Gluing D1} {G2 : Gluing D2} (T : SameType G1 G2) (es1 : List D1) (es2 : List D2) :
    SameType (G1.flipSeq es1) (G2.flipSeq es2) where
  card_eq := T.card_eq
  numV_eq := by rw [numV_flipSeq, numV_flipSeq, T.numV_eq]
  bdry := T.bdry
  bsucc_comm := fun b => by
    show T.bdry ((G1.flipSeq es1).bsuccB b) = (G2.flipSeq es2).bsuccB (T.bdry b)
    rw [bsuccB_flipSeq, bsuccB_flipSeq]; exact T.bsucc_comm b

/-- Transporting an isomorphism along equalities of gluings (the underlying bijection is unchanged). -/
def Gluing.Iso.ofEq {G1 G1' : Gluing D1} {G2 G2' : Gluing D2} (h1 : G1' = G1) (h2 : G2 = G2')
    (ψ : Gluing.Iso G1 G2) : Gluing.Iso G1' G2' where
  toEquiv := ψ.toEquiv
  map_σ := by subst h1; subst h2; exact ψ.map_σ
  map_α := by subst h1; subst h2; exact ψ.map_α

lemma FlipIso.of_flipSeq {G1 : Gluing D1} {G2 : Gluing D2} {φ : G1.Bdry ≃ G2.Bdry} (es1 : List D1)
    (es2 : List D2) (h : FlipIso (G1.flipSeq es1) (G2.flipSeq es2) φ) : FlipIso G1 G2 φ := by
  obtain ⟨l1, l2, ψ, hψ⟩ := h
  exact ⟨es1 ++ l1, es2 ++ l2,
    Gluing.Iso.ofEq (flipSeq_append_list G1 es1 l1) (flipSeq_append_list G2 es2 l2).symm ψ, hψ⟩

end

/-! ### Transporting the boundary correspondence through ear removals -/

namespace Gluing.IsEar

variable {D1 D2 : Type*} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]
variable {H1 : Gluing D1} {H2 : Gluing D2} {s1 : D1} {s2 : D2} {T1 : Finset D1} {T2 : Finset D2}

lemma earRemove_α_bdry {H : Gluing D1} {s : D1} {T : Finset D1} (hE : IsEar H s T) {y : D1} (hy : y ∉ T)
    (hy' : H.α y = y) : (earRemove hE).α ⟨y, hy⟩ = ⟨y, hy⟩ :=
  Subtype.ext (by rw [hE.earRemove_α_of_not (d := ⟨y, hy⟩) (by rw [hy']; exact hy)]; exact hy')

lemma bdry_of_remove {H : Gluing D1} {s : D1} {T : Finset D1} (hE : IsEar H s T)
    {b : {d : D1 // d ∉ T}} (hb : (earRemove hE).α b = b) (h : b.1 ≠ H.α (H.σ s)) : H.α b.1 = b.1 := by
  by_cases hm : H.α b.1 ∈ T
  · exact absurd (hE.alpha_mem_earT b.2 hm) h
  · have := congrArg Subtype.val hb
    rw [hE.earRemove_α_of_not hm] at this
    exact this

lemma au_bdry {H : Gluing D1} {s : D1} {T : Finset D1} (hE : IsEar H s T) :
    (earRemove hE).α ⟨H.α (H.σ s), hE.au_not_mem⟩ = ⟨H.α (H.σ s), hE.au_not_mem⟩ :=
  hE.earRemove_α_of_mem (by show H.α (H.α (H.σ s)) ∈ T; rw [H.α2]; exact hE.u_mem)

lemma ne_au_of_bdry {H : Gluing D1} {s : D1} {T : Finset D1} (hE : IsEar H s T) {y : D1}
    (hy : H.α y = y) : y ≠ H.α (H.σ s) := by
  intro h
  apply hE.hu
  have := hy; rw [h, H.α2] at this; exact this.symm

variable (hE1 : IsEar H1 s1 T1) (hE2 : IsEar H2 s2 T2) (φ : H1.Bdry ≃ H2.Bdry)
include hE1 hE2

/-- The correspondence on boundary segments other than the ear's. -/
lemma trB_not_mem (hφs : (φ ⟨s1, hE1.hs⟩).1 = s2) (hφa : (φ ⟨_, hE1.ha⟩).1 = H2.σ (H2.σ s2))
    {x : D1} (hx : H1.α x = x) (hxT : x ∉ T1) : (φ ⟨x, hx⟩).1 ∉ T2 := by
  intro h
  rcases (hE2.hT _).mp h with h' | h' | h'
  · have := congrArg Subtype.val (φ.injective (Subtype.ext (h'.trans hφs.symm)))
    simp only at this
    exact hxT (by rw [this]; exact hE1.s_mem)
  · exact hE2.hu (by rw [← h']; exact (φ ⟨x, hx⟩).2)
  · have := congrArg Subtype.val (φ.injective (Subtype.ext (h'.trans hφa.symm)))
    simp only at this
    exact hxT (by rw [this]; exact hE1.a_mem)

/-- The induced map on boundary segments of the ear removals. -/
noncomputable def trB (hφs : (φ ⟨s1, hE1.hs⟩).1 = s2) (hφa : (φ ⟨_, hE1.ha⟩).1 = H2.σ (H2.σ s2))
    (b : (earRemove hE1).Bdry) : (earRemove hE2).Bdry :=
  if h : b.1.1 = H1.α (H1.σ s1) then ⟨⟨_, hE2.au_not_mem⟩, hE2.au_bdry⟩
  else ⟨⟨(φ ⟨b.1.1, hE1.bdry_of_remove b.2 h⟩).1,
      trB_not_mem hE1 hE2 φ hφs hφa _ b.1.2⟩,
    hE2.earRemove_α_bdry _ (φ ⟨b.1.1, hE1.bdry_of_remove b.2 h⟩).2⟩

lemma trB_au (hφs) (hφa) (b : (earRemove hE1).Bdry) (h : b.1.1 = H1.α (H1.σ s1)) :
    (trB hE1 hE2 φ hφs hφa b).1.1 = H2.α (H2.σ s2) := by
  unfold trB; rw [dif_pos h]

lemma trB_other (hφs) (hφa) (b : (earRemove hE1).Bdry) (h : b.1.1 ≠ H1.α (H1.σ s1)) :
    (trB hE1 hE2 φ hφs hφa b).1.1 = (φ ⟨b.1.1, hE1.bdry_of_remove b.2 h⟩).1 := by
  unfold trB; rw [dif_neg h]

lemma φsymm_s (hφs : (φ ⟨s1, hE1.hs⟩).1 = s2) : (φ.symm ⟨s2, hE2.hs⟩).1 = s1 := by
  have : φ ⟨s1, hE1.hs⟩ = ⟨s2, hE2.hs⟩ := Subtype.ext hφs
  rw [← this, Equiv.symm_apply_apply]

lemma φsymm_a (hφa : (φ ⟨_, hE1.ha⟩).1 = H2.σ (H2.σ s2)) :
    (φ.symm ⟨_, hE2.ha⟩).1 = H1.σ (H1.σ s1) := by
  have : φ ⟨_, hE1.ha⟩ = ⟨_, hE2.ha⟩ := Subtype.ext hφa
  rw [← this, Equiv.symm_apply_apply]

/-- The boundary correspondence of the ear removals. -/
noncomputable def trBEquiv (hφs : (φ ⟨s1, hE1.hs⟩).1 = s2) (hφa : (φ ⟨_, hE1.ha⟩).1 = H2.σ (H2.σ s2)) :
    (earRemove hE1).Bdry ≃ (earRemove hE2).Bdry where
  toFun := trB hE1 hE2 φ hφs hφa
  invFun := trB hE2 hE1 φ.symm (φsymm_s hE1 hE2 φ hφs) (φsymm_a hE1 hE2 φ hφa)
  left_inv := by
    intro b
    by_cases h : b.1.1 = H1.α (H1.σ s1)
    · apply Subtype.ext; apply Subtype.ext
      rw [trB_au _ _ _ _ _ _ (by rw [trB_au _ _ _ _ _ _ h]), h]
    · have h' : (trB hE1 hE2 φ hφs hφa b).1.1 ≠ H2.α (H2.σ s2) := by
        rw [trB_other _ _ _ _ _ _ h]; exact hE2.ne_au_of_bdry (φ _).2
      apply Subtype.ext; apply Subtype.ext
      rw [trB_other _ _ _ _ _ _ h']
      simp only [trB_other _ _ _ _ _ _ h, Subtype.coe_eta, Equiv.symm_apply_apply]
  right_inv := by
    intro b
    by_cases h : b.1.1 = H2.α (H2.σ s2)
    · apply Subtype.ext; apply Subtype.ext
      rw [trB_au _ _ _ _ _ _ (by rw [trB_au _ _ _ _ _ _ h]), h]
    · have h' : (trB hE2 hE1 φ.symm (φsymm_s hE1 hE2 φ hφs) (φsymm_a hE1 hE2 φ hφa) b).1.1 ≠
          H1.α (H1.σ s1) := by
        rw [trB_other _ _ _ _ _ _ h]; exact hE1.ne_au_of_bdry (φ.symm _).2
      apply Subtype.ext; apply Subtype.ext
      rw [trB_other _ _ _ _ _ _ h']
      simp only [trB_other _ _ _ _ _ _ h, Subtype.coe_eta, Equiv.apply_symm_apply]

/-- The transported correspondence commutes with the boundary successors. -/
lemma trB_bsucc (hφ : ∀ b, φ (H1.bsuccB b) = H2.bsuccB (φ b)) (hφs : (φ ⟨s1, hE1.hs⟩).1 = s2)
    (hφa : (φ ⟨_, hE1.ha⟩).1 = H2.σ (H2.σ s2)) (b : (earRemove hE1).Bdry) :
    trB hE1 hE2 φ hφs hφa ((earRemove hE1).bsuccB b) = (earRemove hE2).bsuccB (trB hE1 hE2 φ hφs hφa b) := by
  -- value-level commutation of `φ` with `bsucc`
  have hcv : ∀ (x : D1) (hx : H1.α x = x),
      H2.bsucc (φ ⟨x, hx⟩).1 = (φ ⟨H1.bsucc x, (H1.bsucc_spec hx).1⟩).1 := by
    intro x hx
    have := congrArg Subtype.val (hφ ⟨x, hx⟩)
    exact this.symm
  have hcond : ∀ (x : D1) (hx : H1.α x = x),
      (φ ⟨H1.bsucc x, (H1.bsucc_spec hx).1⟩).1 = H2.σ (H2.σ s2) ↔ H1.bsucc x = H1.σ (H1.σ s1) := by
    intro x hx
    constructor
    · intro h
      have := φ.injective (Subtype.ext (h.trans hφa.symm))
      exact congrArg Subtype.val this
    · intro h
      have : (⟨H1.bsucc x, (H1.bsucc_spec hx).1⟩ : H1.Bdry) = ⟨_, hE1.ha⟩ := Subtype.ext h
      rw [this, hφa]
  apply Subtype.ext; apply Subtype.ext
  show (trB hE1 hE2 φ hφs hφa ((earRemove hE1).bsuccB b)).1.1 =
    ((earRemove hE2).bsucc (trB hE1 hE2 φ hφs hφa b).1).1
  have hval1 : ((earRemove hE1).bsuccB b).1.1 = ((earRemove hE1).bsucc b.1).1 := rfl
  rw [hE2.bsucc_remove_val _ (trB hE1 hE2 φ hφs hφa b).2]
  by_cases h : b.1.1 = H1.α (H1.σ s1)
  · rw [trB_au _ _ _ _ _ _ h, if_pos rfl]
    have hv := hE1.bsucc_remove_val b.1 b.2
    rw [if_pos h] at hv
    have hs2 : H2.bsucc s2 = (φ ⟨H1.bsucc s1, (H1.bsucc_spec hE1.hs).1⟩).1 := by
      rw [← hφs]; exact hcv s1 hE1.hs
    by_cases h2 : H1.bsucc s1 = H1.σ (H1.σ s1)
    · rw [if_pos h2] at hv
      rw [trB_au _ _ _ _ _ _ (by rw [hval1, hv]), if_pos (by rw [hs2]; exact (hcond s1 hE1.hs).mpr h2)]
    · rw [if_neg h2] at hv
      have hne : ((earRemove hE1).bsuccB b).1.1 ≠ H1.α (H1.σ s1) := by
        rw [hval1, hv]; exact hE1.ne_au_of_bdry (H1.bsucc_spec hE1.hs).1
      rw [trB_other _ _ _ _ _ _ hne, if_neg (by rw [hs2]; exact fun h' => h2 ((hcond s1 hE1.hs).mp h'))]
      rw [hs2]
      congr 2
      exact Subtype.ext (by rw [hval1, hv])
  · have hx := hE1.bdry_of_remove b.2 h
    rw [trB_other _ _ _ _ _ _ h, if_neg (hE2.ne_au_of_bdry (φ _).2)]
    have hv := hE1.bsucc_remove_val b.1 b.2
    rw [if_neg h] at hv
    rw [hcv _ hx]
    by_cases h2 : H1.bsucc b.1.1 = H1.σ (H1.σ s1)
    · rw [if_pos h2] at hv
      rw [trB_au _ _ _ _ _ _ (by rw [hval1, hv]), if_pos ((hcond _ hx).mpr h2)]
    · rw [if_neg h2] at hv
      have hne : ((earRemove hE1).bsuccB b).1.1 ≠ H1.α (H1.σ s1) := by
        rw [hval1, hv]; exact hE1.ne_au_of_bdry (H1.bsucc_spec hx).1
      rw [trB_other _ _ _ _ _ _ hne, if_neg (fun h' => h2 ((hcond _ hx).mp h'))]
      congr 2
      exact Subtype.ext (by rw [hval1, hv])

end Gluing.IsEar

/-! ### The ear step -/

namespace Gluing

lemma IsEar.σ_eq {D : Type*} [Fintype D] [DecidableEq D] {H H' : Gluing D} {s : D} {T : Finset D}
    (hE : IsEar H s T) (hE' : IsEar H' s T) (hα : H'.α = H.α) :
    H'.σ s = H.σ s ∧ H'.σ (H'.σ s) = H.σ (H.σ s) := by
  have h1 : H'.σ s = H.σ s := by
    rcases (hE.hT _).mp hE'.u_mem with h | h | h
    · exact absurd h (H'.σne s)
    · exact h
    · exfalso; apply hE'.hu; rw [hα, h]; exact hE.ha
  refine ⟨h1, ?_⟩
  rcases (hE.hT _).mp hE'.a_mem with h | h | h
  · exact absurd h (H'.σσ_ne s)
  · exfalso; rw [← h1] at h; exact H'.σne _ h
  · exact h

lemma IsEar.gluedCount_remove {D : Type*} [Fintype D] [DecidableEq D] {H : Gluing D} {s : D}
    {T : Finset D} (hE : IsEar H s T) : (earRemove hE).gluedCount + 2 = H.gluedCount := by
  classical
  unfold gluedCount
  rw [Fintype.card_subtype, Fintype.card_subtype]
  -- glued darts of the removal correspond to glued darts of `H` off `T` other than `α u`
  have himage : (Finset.univ.filter (fun x : {d : D // d ∉ T} => (earRemove hE).α x ≠ x)).map
      (Function.Embedding.subtype _) =
      Finset.univ.filter (fun d => d ∉ T ∧ H.α d ≠ d ∧ d ≠ H.α (H.σ s)) := by
    ext d
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hm : H.α x.1 ∈ T
      · exact absurd (hE.earRemove_α_of_mem hm) hx
      · refine ⟨x.2, fun h => hx (Subtype.ext (by rw [hE.earRemove_α_of_not hm]; exact h)), fun h => ?_⟩
        apply hm; rw [h, H.α2]; exact hE.u_mem
    · rintro ⟨hT, hg, hne⟩
      refine ⟨⟨d, hT⟩, ?_, rfl⟩
      by_cases hm : H.α d ∈ T
      · exact absurd (hE.alpha_mem_earT hT hm) hne
      · intro h
        apply hg
        have := congrArg Subtype.val h
        rw [hE.earRemove_α_of_not (d := ⟨d, hT⟩) hm] at this
        exact this
  have hsplit : Finset.univ.filter (fun d => H.α d ≠ d) =
      insert (H.σ s) (insert (H.α (H.σ s)) (Finset.univ.filter (fun d => d ∉ T ∧ H.α d ≠ d ∧ d ≠ H.α (H.σ s)))) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hg
      by_cases hT : d ∈ T
      · rcases (hE.hT d).mp hT with h | h | h
        · exact absurd (by rw [h]; exact hE.hs) hg
        · exact Or.inl h
        · exact absurd (by rw [h]; exact hE.ha) hg
      · by_cases hne : d = H.α (H.σ s)
        · exact Or.inr (Or.inl hne)
        · exact Or.inr (Or.inr ⟨hT, hg, hne⟩)
    · rintro (h | h | ⟨-, hg, -⟩)
      · rw [h]; exact hE.hu
      · rw [h, H.α2]; exact fun h' => hE.hu h'.symm
      · exact hg
  rw [hsplit, ← himage, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_map]
  · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coe_subtype,
      not_exists, not_and]
    intro x hx' hx
    exact hx' (hE.earRemove_α_of_mem (by rw [hx, H.α2]; exact hE.u_mem))
  · simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, not_or, not_exists, not_and]
    refine ⟨fun h => hE.au_not_mem (h ▸ hE.u_mem), fun x _ hx => ?_⟩
    apply x.2; rw [hx]; exact hE.u_mem

lemma card_compl_finset {D : Type*} [Fintype D] [DecidableEq D] (S : Finset D) :
    Fintype.card {d : D // d ∉ S} = Fintype.card D - S.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

end Gluing

open Gluing

/-- **The ear step.** If a boundary component of `G1` has at least two marked points and `G1` has more than one
triangle, flip-connectivity for `G1, G2` follows from flip-connectivity of smaller gluings. -/
theorem ear_step {P : ∀ {D : Type} [Fintype D] [DecidableEq D], Gluing D → Prop}
    (hPflip : ∀ {D : Type} [Fintype D] [DecidableEq D] (G : Gluing D) (es : List D), P G → P (G.flipSeq es))
    (hPear : ∀ {D : Type} [Fintype D] [DecidableEq D] {H : Gluing D} {s : D} {T : Finset D}
      (hE : Gluing.IsEar H s T), P H → P (earRemove hE))
    {n : ℕ} (IH : ConnUpTo P n) {D1 D2 : Type} [Fintype D1] [DecidableEq D1] [Fintype D2]
    [DecidableEq D2] {G1 : Gluing D1} {G2 : Gluing D2} (hc1 : G1.Connected) (hc2 : G2.Connected)
    (T : SameType G1 G2) (hP : P G1) (b1 : G1.Bdry) (hb1 : G1.bsucc b1.1 ≠ b1.1) (hcard : 3 < Fintype.card D1)
    (hn : Fintype.card D1 + G1.gluedCount ≤ n + 5) : FlipIso G1 G2 T.bdry := by
  classical
  have hb2 : G2.bsucc (T.bdry b1).1 ≠ (T.bdry b1).1 := by
    intro h
    apply hb1
    have h' : G2.bsuccB (T.bdry b1) = T.bdry b1 := Subtype.ext h
    rw [← T.bsucc_comm] at h'
    exact congrArg Subtype.val (T.bdry.injective h')
  obtain ⟨es1, hes1⟩ := G1.exists_ear b1.2 hb1
  obtain ⟨es2, hes2⟩ := G2.exists_ear (T.bdry b1).2 hb2
  refine FlipIso.of_flipSeq es1 es2 ?_
  have hcH1 := hc1.flipSeq es1
  have hcH2 := hc2.flipSeq es2
  have hcard2 : 3 < Fintype.card D2 := T.card_eq ▸ hcard
  have ha1 := (G1.flipSeq es1).ear_of_vsize_one b1.2 hes1
  have ha2 := (G2.flipSeq es2).ear_of_vsize_one (T.bdry b1).2 hes2
  have hE1 : IsEar (G1.flipSeq es1) b1.1 (earT (G1.flipSeq es1) b1.1) :=
    ⟨b1.2, ha1, fun hu => by have := card_le_three_of_bdry_triangle hcH1 b1.2 hu ha1; omega,
      fun d => mem_earT⟩
  have hE2 : IsEar (G2.flipSeq es2) (T.bdry b1).1 (earT (G2.flipSeq es2) (T.bdry b1).1) :=
    ⟨(T.bdry b1).2, ha2, fun hu => by have := card_le_three_of_bdry_triangle hcH2 (T.bdry b1).2 hu ha2; omega,
      fun d => mem_earT⟩
  have hφ : ∀ b, T.bdry ((G1.flipSeq es1).bsuccB b) = (G2.flipSeq es2).bsuccB (T.bdry b) :=
    (T.flipSeq es1 es2).bsucc_comm
  have hφs : (T.bdry ⟨b1.1, hE1.hs⟩).1 = (T.bdry b1).1 := rfl
  have hφa : (T.bdry ⟨_, hE1.ha⟩).1 = (G2.flipSeq es2).σ ((G2.flipSeq es2).σ (T.bdry b1).1) := by
    apply (G2.flipSeq es2).bsucc_injective (T.bdry _).2 hE2.ha
    rw [hE2.bsucc_σσ]
    have := congrArg Subtype.val (hφ ⟨_, hE1.ha⟩)
    have hb : (G1.flipSeq es1).bsuccB ⟨_, hE1.ha⟩ = b1 := Subtype.ext hE1.bsucc_σσ
    exact this.symm.trans (congrArg (fun x => (T.bdry x).1) hb)
  let ST : SameType (earRemove hE1) (earRemove hE2) :=
    { card_eq := by
        rw [card_compl_finset, card_compl_finset, card_earT, card_earT, T.card_eq]
      numV_eq := by
        have e1 := hE1.numV_remove
        have e2 := hE2.numV_remove
        rw [numV_flipSeq] at e1 e2
        have := T.numV_eq
        omega
      bdry := IsEar.trBEquiv hE1 hE2 T.bdry hφs hφa
      bsucc_comm := IsEar.trB_bsucc hE1 hE2 T.bdry hφ hφs hφa }
  obtain ⟨l1, l2, ψ, hψ⟩ := IH _ _ (earRemove hE1) (earRemove hE2) (hE1.connected_remove hcH1)
    (hE2.connected_remove hcH2) ST (hPear hE1 (hPflip G1 es1 hP)) (by
      have hg := hE1.gluedCount_remove
      have hg' : (G1.flipSeq es1).gluedCount = G1.gluedCount := rfl
      rw [card_compl_finset, card_earT]; omega)
  obtain ⟨hE1', h1'⟩ := IsEar.lift_flipSeq l1 (G1.flipSeq es1) hE1 (earRemove hE1) rfl
  obtain ⟨hE2', h2'⟩ := IsEar.lift_flipSeq l2 (G2.flipSeq es2) hE2 (earRemove hE2) rfl
  let ψ' := Gluing.Iso.ofEq h1' h2'.symm ψ
  have hσ1 := IsEar.σ_eq hE1 hE1' rfl
  have hσ2 := IsEar.σ_eq hE2 hE2' rfl
  have hψ' : (ψ'.toEquiv ⟨_, hE1'.au_not_mem⟩).1 =
      ((G2.flipSeq es2).flipSeq (IsEar.liftSeq (T.bdry b1).1 (earRemove hE2) l2)).α
        (((G2.flipSeq es2).flipSeq (IsEar.liftSeq (T.bdry b1).1 (earRemove hE2) l2)).σ (T.bdry b1).1) := by
    have hel : (⟨_, hE1'.au_not_mem⟩ : {d : D1 // d ∉ earT (G1.flipSeq es1) b1.1}) =
        ⟨_, hE1.au_not_mem⟩ := Subtype.ext (by
          show ((G1.flipSeq es1).flipSeq (IsEar.liftSeq b1.1 (earRemove hE1) l1)).α
              (((G1.flipSeq es1).flipSeq (IsEar.liftSeq b1.1 (earRemove hE1) l1)).σ b1.1) =
            (G1.flipSeq es1).α ((G1.flipSeq es1).σ b1.1)
          rw [hσ1.1]; rfl)
    show (ψ.toEquiv _).1 = _
    rw [hel]
    have := hψ ⟨⟨_, hE1.au_not_mem⟩, hE1.au_bdry⟩
    rw [this]
    exact (IsEar.trB_au hE1 hE2 T.bdry hφs hφa ⟨⟨_, hE1.au_not_mem⟩, hE1.au_bdry⟩ rfl).trans
      (by rw [hσ2.1]; rfl)
  refine ⟨_, _, isoExtend hE1' hE2' ψ' hψ', fun b => ?_⟩
  by_cases hb : b.1 ∈ earT (G1.flipSeq es1) b1.1
  · rw [isoExtend_apply_of_mem _ _ _ _ hb]
    rcases (hE1.hT _).mp hb with h | h | h
    · rw [h]; unfold tmap; rw [if_pos rfl]
      congr 1; exact congrArg T.bdry (Subtype.ext h).symm
    · exact absurd (by rw [← h]; exact b.2) hE1.hu
    · have hbb : b = ⟨_, hE1.ha⟩ := Subtype.ext h
      rw [hbb]
      refine Eq.trans ?_ hφa.symm
      show tmap ((G1.flipSeq es1).flipSeq (IsEar.liftSeq b1.1 (earRemove hE1) l1))
          ((G2.flipSeq es2).flipSeq (IsEar.liftSeq (T.bdry b1).1 (earRemove hE2) l2)) b1.1 (T.bdry b1).1
          ((G1.flipSeq es1).σ ((G1.flipSeq es1).σ b1.1)) = (G2.flipSeq es2).σ ((G2.flipSeq es2).σ (T.bdry b1).1)
      rw [← hσ1.2, ← hσ2.2]
      unfold tmap
      rw [if_neg (Gluing.σσ_ne _ _), if_neg (Gluing.σ_ne_σσ _ _).symm]
  · rw [isoExtend_apply_of_not _ _ _ _ hb]
    show (ψ.toEquiv ⟨b.1, hb⟩).1 = _
    have := hψ ⟨⟨b.1, hb⟩, hE1.earRemove_α_bdry hb b.2⟩
    rw [this]
    exact IsEar.trB_other hE1 hE2 T.bdry hφs hφa ⟨⟨b.1, hb⟩, hE1.earRemove_α_bdry hb b.2⟩
      (hE1.ne_au_of_bdry b.2)

end QuiverMutation.Surfaces
