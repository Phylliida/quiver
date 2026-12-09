import QuiverMutation.Surfaces.Genus0

/-!
# Base cases of the flip-connectivity induction (SURF, milestone M5)

* `isoOfPos`: an isomorphism given by matching enumerations of the darts.
* Small surfaces: the triangle, the once-punctured monogon, the annulus with one marked point on each boundary
  component, and the thrice-punctured sphere.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal Gluing

namespace Gluing

variable {D1 D2 : Type*} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]

/-- An isomorphism given by enumerations of the darts with the same `σ`- and `α`-tables. -/
noncomputable def isoOfPos {k : ℕ} {G1 : Gluing D1} {G2 : Gluing D2} (p1 : Fin k → D1) (p2 : Fin k → D2)
    (h1 : Function.Injective p1) (h2 : Function.Injective p2) (c1 : Fintype.card D1 = k)
    (c2 : Fintype.card D2 = k) (sk ak : Fin k → Fin k) (hσ1 : ∀ i, G1.σ (p1 i) = p1 (sk i))
    (hα1 : ∀ i, G1.α (p1 i) = p1 (ak i)) (hσ2 : ∀ i, G2.σ (p2 i) = p2 (sk i))
    (hα2 : ∀ i, G2.α (p2 i) = p2 (ak i)) : Iso G1 G2 :=
  let e1 : Fin k ≃ D1 := Equiv.ofBijective p1
    ((Fintype.bijective_iff_injective_and_card p1).mpr ⟨h1, by simp [c1]⟩)
  let e2 : Fin k ≃ D2 := Equiv.ofBijective p2
    ((Fintype.bijective_iff_injective_and_card p2).mpr ⟨h2, by simp [c2]⟩)
  { toEquiv := e1.symm.trans e2
    map_σ := by
      intro d
      obtain ⟨i, rfl⟩ := e1.surjective d
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      show e2 (e1.symm (G1.σ (p1 i))) = G2.σ (p2 i)
      rw [hσ1, hσ2]
      exact congrArg e2 (e1.symm_apply_apply (sk i))
    map_α := by
      intro d
      obtain ⟨i, rfl⟩ := e1.surjective d
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      show e2 (e1.symm (G1.α (p1 i))) = G2.α (p2 i)
      rw [hα1, hα2]
      exact congrArg e2 (e1.symm_apply_apply (ak i)) }

lemma isoOfPos_apply {k : ℕ} {G1 : Gluing D1} {G2 : Gluing D2} (p1 : Fin k → D1) (p2 : Fin k → D2)
    (h1 h2 c1 c2 sk ak hσ1 hα1 hσ2 hα2) (i : Fin k) :
    (isoOfPos (G1 := G1) (G2 := G2) p1 p2 h1 h2 c1 c2 sk ak hσ1 hα1 hσ2 hα2).toEquiv (p1 i) = p2 i := by
  simp only [isoOfPos, Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply, Equiv.ofBijective_apply]

section small

variable {D : Type*} [Fintype D] [DecidableEq D]

lemma surj_of_inj_card {k : ℕ} (p : Fin k → D) (h : Function.Injective p) (hc : Fintype.card D = k) (d : D) :
    ∃ i, p i = d :=
  ((Fintype.bijective_iff_injective_and_card p).mpr ⟨h, by simp [hc]⟩).2 d

lemma tri_injective (G : Gluing D) (d : D) : Function.Injective (![d, G.σ d, G.σ (G.σ d)] : Fin 3 → D) := by
  have n1 := G.σne d; have n2 := G.σσ_ne d; have n3 := G.σ_ne_σσ d
  intro a b h
  fin_cases a <;> fin_cases b <;> (first | rfl | exact absurd h n1 | exact absurd h n1.symm | exact absurd h n2 | exact absurd h n2.symm | exact absurd h n3 | exact absurd h n3.symm)

lemma card_ge_three (G : Gluing D) (d : D) : 3 ≤ Fintype.card D := by
  have := Fintype.card_le_of_injective _ (tri_injective G d)
  simpa using this

lemma tri_all (G : Gluing D) (hc : Fintype.card D = 3) (x y : D) :
    y = x ∨ y = G.σ x ∨ y = G.σ (G.σ x) := by
  obtain ⟨i, hi⟩ := surj_of_inj_card _ (tri_injective G x) hc y
  fin_cases i
  · exact Or.inl hi.symm
  · exact Or.inr (Or.inl hi.symm)
  · exact Or.inr (Or.inr hi.symm)

lemma α_eq_of_α_eq (G : Gluing D) {x y : D} (h : G.α x = y) : G.α y = x := G.α_eq_comm.mp h

lemma exists_bdry_card3 (G : Gluing D) (hc : Fintype.card D = 3) (x : D) : ∃ b, G.α b = b := by
  by_contra hcon
  push_neg at hcon
  rcases G.tri_all hc x (G.α x) with h | h | h
  · exact hcon x h
  · rcases G.tri_all hc x (G.α (G.σ (G.σ x))) with h' | h' | h'
    · exact G.σ_ne_σσ x (h.symm.trans (G.α_eq_of_α_eq h'))
    · have := G.α_eq_of_α_eq h'
      rw [show G.α (G.σ x) = x from G.α_eq_of_α_eq h] at this
      exact G.σσ_ne x this.symm
    · exact hcon _ h'
  · rcases G.tri_all hc x (G.α (G.σ x)) with h' | h' | h'
    · exact G.σ_ne_σσ x ((G.α_eq_of_α_eq h').symm.trans h)
    · exact hcon _ h'
    · have := G.α_eq_of_α_eq h'
      rw [show G.α (G.σ (G.σ x)) = x from G.α_eq_of_α_eq h] at this
      exact G.σne x this.symm

end small

end Gluing

open Gluing

variable {D1 D2 : Type*} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]

/-- Base case: at most one triangle. -/
theorem base_card3 {D1 D2 : Type} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]
    {G1 : Gluing D1} {G2 : Gluing D2} (T : SameType G1 G2) (hcard : Fintype.card D1 ≤ 3) :
    FlipIso G1 G2 T.bdry := by
  classical
  rcases isEmpty_or_nonempty D1 with hE | ⟨⟨d⟩⟩
  · have h0 : Fintype.card D1 = 0 := Fintype.card_eq_zero
    have h0' : Fintype.card D2 = 0 := T.card_eq ▸ h0
    haveI : IsEmpty D2 := Fintype.card_eq_zero_iff.mp h0'
    refine ⟨[], [], Iso.ofEq (flipSeq_nil G1) (flipSeq_nil G2).symm
      ⟨Equiv.equivOfIsEmpty D1 D2, fun x => isEmptyElim x, fun x => isEmptyElim x⟩, fun b => isEmptyElim b.1⟩
  have hc3 : Fintype.card D1 = 3 := le_antisymm hcard (G1.card_ge_three d)
  have hc3' : Fintype.card D2 = 3 := T.card_eq ▸ hc3
  obtain ⟨b1, hb1⟩ := G1.exists_bdry_card3 hc3 d
  have hcomm := T.bsucc_comm
  -- structure of a one-triangle gluing relative to a boundary dart
  have struct : ∀ {D : Type} [Fintype D] [DecidableEq D] (G : Gluing D), Fintype.card D = 3 → ∀ b, G.α b = b →
      (G.α (G.σ b) = G.σ b ∧ G.α (G.σ (G.σ b)) = G.σ (G.σ b)) ∨
      (G.α (G.σ b) = G.σ (G.σ b) ∧ G.α (G.σ b) ≠ G.σ b) := by
    intro D _ _ G hc b hb
    by_cases hs : G.α (G.σ b) = G.σ b
    · left; refine ⟨hs, ?_⟩
      rcases G.tri_all hc b (G.α (G.σ (G.σ b))) with h | h | h
      · exfalso; have := G.α_eq_of_α_eq h; rw [hb] at this; exact G.σσ_ne b this.symm
      · exfalso; have := G.α_eq_of_α_eq h; rw [hs] at this; exact G.σ_ne_σσ b this
      · exact h
    · right; refine ⟨?_, hs⟩
      rcases G.tri_all hc b (G.α (G.σ b)) with h | h | h
      · exfalso; have := G.α_eq_of_α_eq h; rw [hb] at this; exact G.σne b this.symm
      · exact absurd h hs
      · exact h
  have p1inj := tri_injective G1 b1
  have p2inj := tri_injective G2 (T.bdry ⟨b1, hb1⟩).1
  have hb2 := (T.bdry ⟨b1, hb1⟩).2
  have hσ : ∀ {D : Type} [Fintype D] [DecidableEq D] (G : Gluing D) (x : D) (i : Fin 3),
      G.σ ((![x, G.σ x, G.σ (G.σ x)] : Fin 3 → D) i) = ![x, G.σ x, G.σ (G.σ x)] (![1, 2, 0] i) := by
    intro D _ _ G x i; fin_cases i <;> simp [G.σ3]
  rcases struct G1 hc3 b1 hb1 with ⟨h1, h2⟩ | ⟨h1, h1'⟩
  · -- all sides are boundary: in `G2` too
    have e1 : G1.bsuccB ⟨b1, hb1⟩ = ⟨G1.σ b1, h1⟩ := Subtype.ext ((G1.bsucc_eq_iff hb1 h1).mpr rfl)
    have e2 : G1.bsuccB ⟨G1.σ b1, h1⟩ = ⟨G1.σ (G1.σ b1), h2⟩ := Subtype.ext ((G1.bsucc_eq_iff h1 h2).mpr rfl)
    rcases struct G2 hc3' _ hb2 with ⟨k1, k2⟩ | ⟨k1, k1'⟩
    · have f1 : G2.bsuccB (T.bdry ⟨b1, hb1⟩) = ⟨G2.σ (T.bdry ⟨b1, hb1⟩).1, k1⟩ :=
        Subtype.ext ((G2.bsucc_eq_iff hb2 k1).mpr rfl)
      have f2 : G2.bsuccB ⟨G2.σ (T.bdry ⟨b1, hb1⟩).1, k1⟩ = ⟨G2.σ (G2.σ (T.bdry ⟨b1, hb1⟩).1), k2⟩ :=
        Subtype.ext ((G2.bsucc_eq_iff k1 k2).mpr rfl)
      have φ1 : T.bdry ⟨G1.σ b1, h1⟩ = ⟨G2.σ (T.bdry ⟨b1, hb1⟩).1, k1⟩ := by
        rw [← e1, hcomm, f1]
      have φ2 : T.bdry ⟨G1.σ (G1.σ b1), h2⟩ = ⟨G2.σ (G2.σ (T.bdry ⟨b1, hb1⟩).1), k2⟩ := by
        rw [← e2, hcomm, φ1, f2]
      let ψ := isoOfPos (G1 := G1) (G2 := G2) _ _ p1inj p2inj hc3 hc3' ![1, 2, 0] ![0, 1, 2]
        (hσ G1 b1) (by intro i; fin_cases i <;> simp [hb1, h1, h2]) (hσ G2 _)
        (by intro i; fin_cases i <;> simp [hb2, k1, k2])
      refine ⟨[], [], Iso.ofEq (flipSeq_nil G1) (flipSeq_nil G2).symm ψ, fun b => ?_⟩
      rcases G1.tri_all hc3 b1 b.1 with h | h | h
      · have := isoOfPos_apply (G1 := G1) (G2 := G2) _ _ p1inj p2inj hc3 hc3' ![1, 2, 0] ![0, 1, 2]
          (hσ G1 b1) (by intro i; fin_cases i <;> simp [hb1, h1, h2]) (hσ G2 _)
          (by intro i; fin_cases i <;> simp [hb2, k1, k2]) 0
        rw [show b = ⟨b1, hb1⟩ from Subtype.ext h]; exact this
      · have := isoOfPos_apply (G1 := G1) (G2 := G2) _ _ p1inj p2inj hc3 hc3' ![1, 2, 0] ![0, 1, 2]
          (hσ G1 b1) (by intro i; fin_cases i <;> simp [hb1, h1, h2]) (hσ G2 _)
          (by intro i; fin_cases i <;> simp [hb2, k1, k2]) 1
        rw [show b = ⟨G1.σ b1, h1⟩ from Subtype.ext h, φ1]; exact this
      · have := isoOfPos_apply (G1 := G1) (G2 := G2) _ _ p1inj p2inj hc3 hc3' ![1, 2, 0] ![0, 1, 2]
          (hσ G1 b1) (by intro i; fin_cases i <;> simp [hb1, h1, h2]) (hσ G2 _)
          (by intro i; fin_cases i <;> simp [hb2, k1, k2]) 2
        rw [show b = ⟨G1.σ (G1.σ b1), h2⟩ from Subtype.ext h, φ2]; exact this
    · exfalso
      -- `b2` is the only boundary dart of `G2`, so `bsucc b2 = b2`, but `bsucc b1 ≠ b1`
      have hg2 : G2.bsucc (T.bdry ⟨b1, hb1⟩).1 = (T.bdry ⟨b1, hb1⟩).1 := by
        have hb' := (G2.bsucc_spec hb2).1
        rcases G2.tri_all hc3' _ (G2.bsucc (T.bdry ⟨b1, hb1⟩).1) with h | h | h
        · exact h
        · exfalso; rw [h] at hb'; exact k1' hb'
        · exfalso; rw [h] at hb'; exact G2.σ_ne_σσ _ ((G2.α_eq_of_α_eq k1).symm.trans hb')
      have := hcomm ⟨b1, hb1⟩
      rw [e1] at this
      have := congrArg Subtype.val this
      rw [show (G2.bsuccB (T.bdry ⟨b1, hb1⟩)).1 = G2.bsucc (T.bdry ⟨b1, hb1⟩).1 from rfl, hg2] at this
      have := T.bdry.injective (Subtype.ext this)
      exact G1.σne b1 (congrArg Subtype.val this)
  · -- the once-punctured monogon
    have hmono : ∀ {D : Type} [Fintype D] [DecidableEq D] (G : Gluing D), Fintype.card D = 3 → ∀ b,
        G.α b = b → G.α (G.σ b) = G.σ (G.σ b) → G.α (G.σ b) ≠ G.σ b → G.bsucc b = b := by
      intro D _ _ G hc b hb k1 k1'
      have hb' := (G.bsucc_spec hb).1
      rcases G.tri_all hc b (G.bsucc b) with h | h | h
      · exact h
      · exfalso; rw [h] at hb'; exact k1' hb'
      · exfalso; rw [h] at hb'; exact G.σ_ne_σσ _ ((G.α_eq_of_α_eq k1).symm.trans hb')
    have hg1 := hmono G1 hc3 b1 hb1 h1 h1'
    rcases struct G2 hc3' _ hb2 with ⟨k1, k2⟩ | ⟨k1, k1'⟩
    · exfalso
      have f1 : G2.bsucc (T.bdry ⟨b1, hb1⟩).1 = G2.σ (T.bdry ⟨b1, hb1⟩).1 := (G2.bsucc_eq_iff hb2 k1).mpr rfl
      have := hcomm ⟨b1, hb1⟩
      rw [show G1.bsuccB ⟨b1, hb1⟩ = ⟨b1, hb1⟩ from Subtype.ext hg1] at this
      have := congrArg Subtype.val this
      rw [show (G2.bsuccB (T.bdry ⟨b1, hb1⟩)).1 = G2.bsucc (T.bdry ⟨b1, hb1⟩).1 from rfl, f1] at this
      exact G2.σne _ this.symm
    · let ψ := isoOfPos (G1 := G1) (G2 := G2) _ _ p1inj p2inj hc3 hc3' ![1, 2, 0] ![0, 2, 1]
        (hσ G1 b1) (by intro i; fin_cases i <;> simp [hb1, h1, G1.α_eq_of_α_eq h1])
        (hσ G2 _) (by intro i; fin_cases i <;> simp [hb2, k1, G2.α_eq_of_α_eq k1])
      refine ⟨[], [], Iso.ofEq (flipSeq_nil G1) (flipSeq_nil G2).symm ψ, fun b => ?_⟩
      rcases G1.tri_all hc3 b1 b.1 with h | h | h
      · have := isoOfPos_apply (G1 := G1) (G2 := G2) _ _ p1inj p2inj hc3 hc3' ![1, 2, 0] ![0, 2, 1]
          (hσ G1 b1) (by intro i; fin_cases i <;> simp [hb1, h1, G1.α_eq_of_α_eq h1])
          (hσ G2 _) (by intro i; fin_cases i <;> simp [hb2, k1, G2.α_eq_of_α_eq k1]) 0
        rw [show b = ⟨b1, hb1⟩ from Subtype.ext h]; exact this
      · exfalso; have := b.2; rw [h] at this; exact h1' this
      · exfalso; have := b.2; rw [h, G1.α_eq_of_α_eq h1] at this; exact G1.σ_ne_σσ _ this

namespace Gluing

/-- Six darts forming two disjoint triangles. -/
lemma two_tri_injective {D : Type} [Fintype D] [DecidableEq D] (G : Gluing D) (b b' : D)
    (h0 : b' ≠ b) (h1 : b' ≠ G.σ b) (h2 : b' ≠ G.σ (G.σ b)) :
    Function.Injective (![b, G.σ b, G.σ (G.σ b), b', G.σ b', G.σ (G.σ b')] : Fin 6 → D) := by
  have n1 := G.σne b; have n2 := G.σσ_ne b; have n3 := G.σ_ne_σσ b
  have m1 := G.σne b'; have m2 := G.σσ_ne b'; have m3 := G.σ_ne_σσ b'
  have c1 : G.σ b' ≠ b := fun h => h2 (by rw [← G.σ3 b', h])
  have c2 : G.σ b' ≠ G.σ b := fun h => h0 (G.σ_injective h)
  have c3 : G.σ b' ≠ G.σ (G.σ b) := fun h => h1 (G.σ_injective h)
  have c4 : G.σ (G.σ b') ≠ b := fun h => h1 (by rw [← G.σ3 b', h])
  have c5 : G.σ (G.σ b') ≠ G.σ b := fun h => c1 (G.σ_injective h)
  have c6 : G.σ (G.σ b') ≠ G.σ (G.σ b) := fun h => h0 (G.σ_injective (G.σ_injective h))
  intro a c h
  fin_cases a <;> fin_cases c <;> (first | rfl | exact absurd h n1 | exact absurd h n1.symm | exact absurd h n2 | exact absurd h n2.symm | exact absurd h n3 | exact absurd h n3.symm | exact absurd h m1 | exact absurd h m1.symm | exact absurd h m2 | exact absurd h m2.symm | exact absurd h m3 | exact absurd h m3.symm | exact absurd h h0 | exact absurd h h0.symm | exact absurd h h1 | exact absurd h h1.symm | exact absurd h h2 | exact absurd h h2.symm | exact absurd h c1 | exact absurd h c1.symm | exact absurd h c2 | exact absurd h c2.symm | exact absurd h c3 | exact absurd h c3.symm | exact absurd h c4 | exact absurd h c4.symm | exact absurd h c5 | exact absurd h c5.symm | exact absurd h c6 | exact absurd h c6.symm)

end Gluing

namespace Gluing

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Structure of the annulus with one marked point on each boundary component. -/
lemma A11_struct (G : Gluing D) (hG : G.Connected) (hc : Fintype.card D = 6)
    (hcomp : ∀ x, G.α x = x → G.bsucc x = x) {b b' : D} (hb : G.α b = b) (hb' : G.α b' = b') (hne : b ≠ b')
    (honly : ∀ x, G.α x = x → x = b ∨ x = b') :
    b' ≠ G.σ b ∧ b' ≠ G.σ (G.σ b) ∧ G.α (G.σ b) = G.σ b' ∧ G.α (G.σ (G.σ b)) = G.σ (G.σ b') := by
  have h1 : b' ≠ G.σ b := by
    intro h
    have : G.bsucc b = b' := (G.bsucc_eq_iff hb hb').mpr (by rw [h])
    exact hne ((hcomp b hb).symm.trans this)
  have h2 : b' ≠ G.σ (G.σ b) := by
    intro h
    have : G.bsucc b' = b := (G.bsucc_eq_iff hb' hb).mpr (by rw [h, G.σ3])
    exact hne (this.symm.trans (hcomp b' hb'))
  have inj := G.two_tri_injective b b' (Ne.symm hne) h1 h2
  have exh := surj_of_inj_card _ inj hc
  have g1 : G.α (G.σ b) ≠ G.σ b := fun h => (honly _ h).elim (G.σne b) (fun e => h1 e.symm)
  have g2 : G.α (G.σ (G.σ b)) ≠ G.σ (G.σ b) := fun h => (honly _ h).elim (G.σσ_ne b) (fun e => h2 e.symm)
  have e1 : G.α (G.σ b) = G.σ b' := by
    obtain ⟨i, hi⟩ := exh (G.α (G.σ b))
    fin_cases i
    · change b = G.α (G.σ b) at hi
      exfalso; have := G.α_eq_of_α_eq hi.symm; rw [hb] at this; exact G.σne b this.symm
    · change G.σ b = G.α (G.σ b) at hi
      exact absurd hi.symm g1
    · change G.σ (G.σ b) = G.α (G.σ b) at hi
      exfalso
      have e2 : G.α (G.σ (G.σ b)) = G.σ b := G.α_eq_of_α_eq hi.symm
      have hcl := G.card_le_of_closed hG {b, G.σ b, G.σ (G.σ b)} b (by simp) (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h <;> rw [h]
        · simp [hb]
        · simp [← hi]
        · simp [G.σ3, e2])
      have := (Finset.card_le_three).trans' hcl
      omega
    · change b' = G.α (G.σ b) at hi
      exfalso; have := G.α_eq_of_α_eq hi.symm; rw [hb'] at this; exact h1 this
    · change G.σ b' = G.α (G.σ b) at hi
      exact hi.symm
    · change G.σ (G.σ b') = G.α (G.σ b) at hi
      exfalso
      have hv : (⟦G.σ b⟧ : G.Vtx) = ⟦b'⟧ := by
        rw [vtx_step G g1, ← hi, G.σ3]
      have : G.bsucc b = b' := (G.bsucc_eq_iff hb hb').mpr hv.symm
      exact hne ((hcomp b hb).symm.trans this)
  refine ⟨h1, h2, e1, ?_⟩
  have e1' : G.α (G.σ b') = G.σ b := G.α_eq_of_α_eq e1
  obtain ⟨i, hi⟩ := exh (G.α (G.σ (G.σ b)))
  fin_cases i
  · change b = _ at hi
    exfalso; have := G.α_eq_of_α_eq hi.symm; rw [hb] at this; exact G.σσ_ne b this.symm
  · change G.σ b = _ at hi
    exfalso; have := G.α_eq_of_α_eq hi.symm; rw [e1] at this
    exact inj.ne (show (4 : Fin 6) ≠ 2 by decide) this
  · change G.σ (G.σ b) = _ at hi
    exact absurd hi.symm g2
  · change b' = _ at hi
    exfalso; have := G.α_eq_of_α_eq hi.symm; rw [hb'] at this; exact h2 this
  · change G.σ b' = _ at hi
    exfalso; have := G.α_eq_of_α_eq hi.symm; rw [e1'] at this; exact G.σ_ne_σσ b this
  · change G.σ (G.σ b') = _ at hi
    exact hi.symm

/-- Structure of the thrice-punctured sphere with an enclosed puncture. -/
lemma S3_struct (G : Gluing D) (hc : Fintype.card D = 6) (hcl : ∀ x, G.α x ≠ x) {q : D}
    (h1 : G.vsize ⟦q⟧ = 1) :
    G.α q = G.σ (G.σ q) ∧ G.α (G.σ q) ≠ q ∧ G.α (G.σ q) ≠ G.σ q ∧ G.α (G.σ q) ≠ G.σ (G.σ q) ∧
      G.α (G.σ (G.α (G.σ q))) = G.σ (G.σ (G.α (G.σ q))) := by
  have hq : G.α q = G.σ (G.σ q) := by
    have e := G.eq_of_vsize_one h1 (vtx_step G (hcl q)).symm
    calc G.α q = G.σ (G.σ (G.σ (G.α q))) := (G.σ3 _).symm
      _ = G.σ (G.σ q) := by rw [e]
  have hE : Encl G q := ⟨hq, hcl _⟩
  obtain ⟨n00, n01, n02, n10, n11, n12, n20, n21, n22⟩ := hE.nine
  refine ⟨hq, n00, n01, n02, ?_⟩
  have inj := G.two_tri_injective q (G.α (G.σ q)) n00 n01 n02
  obtain ⟨i, hi⟩ := surj_of_inj_card _ inj hc (G.α (G.σ (G.α (G.σ q))))
  have hαa : G.α (G.σ (G.σ q)) = q := by rw [← hq, G.α2]
  fin_cases i
  · change q = _ at hi
    exfalso; have := G.α_eq_of_α_eq hi.symm; rw [hq] at this; exact n12 this.symm
  · change G.σ q = _ at hi
    exfalso; have := G.α_eq_of_α_eq hi.symm
    exact G.σne _ this.symm
  · change G.σ (G.σ q) = _ at hi
    exfalso; have := G.α_eq_of_α_eq hi.symm; rw [hαa] at this; exact n10 this.symm
  · change G.α (G.σ q) = _ at hi
    exfalso; have := G.α_eq_of_α_eq hi.symm; rw [G.α2] at this; exact n11 this.symm
  · change G.σ (G.α (G.σ q)) = _ at hi
    exact absurd hi.symm (hcl _)
  · change G.σ (G.σ (G.α (G.σ q))) = _ at hi
    exact hi.symm

end Gluing

open Gluing

/-- Base case: the annulus with one marked point on each boundary component. -/
theorem base_A11 {D1 D2 : Type} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]
    {G1 : Gluing D1} {G2 : Gluing D2} (hc1 : G1.Connected) (hc2 : G2.Connected) (T : SameType G1 G2)
    (hcard : Fintype.card D1 = 6) (hcomp : ∀ b, G1.α b = b → G1.bsucc b = b) (hbc : G1.bdryCount = 2) :
    FlipIso G1 G2 T.bdry := by
  classical
  have hcard2 : Fintype.card D2 = 6 := T.card_eq ▸ hcard
  have hcomp2 : ∀ b, G2.α b = b → G2.bsucc b = b := by
    intro b hb
    have h1 := T.bsucc_comm (T.bdry.symm ⟨b, hb⟩)
    have h2 : G1.bsuccB (T.bdry.symm ⟨b, hb⟩) = T.bdry.symm ⟨b, hb⟩ :=
      Subtype.ext (hcomp _ (T.bdry.symm ⟨b, hb⟩).2)
    rw [h2, Equiv.apply_symm_apply] at h1
    exact (congrArg Subtype.val h1).symm
  obtain ⟨x, y, hxy, hU⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset G1.Bdry).card = 2 from hbc)
  have honly1 : ∀ z, G1.α z = z → z = x.1 ∨ z = y.1 := by
    intro z hz
    have : (⟨z, hz⟩ : G1.Bdry) ∈ ({x, y} : Finset G1.Bdry) := by rw [← hU]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  have honly2 : ∀ z, G2.α z = z → z = (T.bdry x).1 ∨ z = (T.bdry y).1 := by
    intro z hz
    rcases honly1 _ (T.bdry.symm ⟨z, hz⟩).2 with h | h
    · left
      have : T.bdry.symm ⟨z, hz⟩ = x := Subtype.ext h
      rw [← this, Equiv.apply_symm_apply]
    · right
      have : T.bdry.symm ⟨z, hz⟩ = y := Subtype.ext h
      rw [← this, Equiv.apply_symm_apply]
  have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
  have hxy2 : (T.bdry x).1 ≠ (T.bdry y).1 := fun h => hxy (T.bdry.injective (Subtype.ext h))
  obtain ⟨a1, a2, a3, a4⟩ := G1.A11_struct hc1 hcard hcomp x.2 y.2 hxy' honly1
  obtain ⟨b1, b2, b3, b4⟩ := G2.A11_struct hc2 hcard2 hcomp2 (T.bdry x).2 (T.bdry y).2 hxy2 honly2
  have p1inj := G1.two_tri_injective x.1 y.1 (Ne.symm hxy') a1 a2
  have p2inj := G2.two_tri_injective _ _ (Ne.symm hxy2) b1 b2
  have hσ6 : ∀ {D : Type} [Fintype D] [DecidableEq D] (G : Gluing D) (u v : D) (i : Fin 6),
      G.σ ((![u, G.σ u, G.σ (G.σ u), v, G.σ v, G.σ (G.σ v)] : Fin 6 → D) i) =
        ![u, G.σ u, G.σ (G.σ u), v, G.σ v, G.σ (G.σ v)] (![1, 2, 0, 4, 5, 3] i) := by
    intro D _ _ G u v i; fin_cases i <;> simp [G.σ3]
  have hα1 : ∀ i, G1.α ((![x.1, G1.σ x.1, G1.σ (G1.σ x.1), y.1, G1.σ y.1, G1.σ (G1.σ y.1)] : Fin 6 → D1) i)
      = ![x.1, G1.σ x.1, G1.σ (G1.σ x.1), y.1, G1.σ y.1, G1.σ (G1.σ y.1)] (![0, 4, 5, 3, 1, 2] i) := by
    intro i; fin_cases i <;> simp [x.2, y.2, a3, a4, G1.α_eq_of_α_eq a3, G1.α_eq_of_α_eq a4]
  have hα2 : ∀ i, G2.α ((![(T.bdry x).1, G2.σ (T.bdry x).1, G2.σ (G2.σ (T.bdry x).1), (T.bdry y).1,
      G2.σ (T.bdry y).1, G2.σ (G2.σ (T.bdry y).1)] : Fin 6 → D2) i) = ![(T.bdry x).1, G2.σ (T.bdry x).1,
      G2.σ (G2.σ (T.bdry x).1), (T.bdry y).1, G2.σ (T.bdry y).1, G2.σ (G2.σ (T.bdry y).1)]
        (![0, 4, 5, 3, 1, 2] i) := by
    intro i; fin_cases i <;> simp [(T.bdry x).2, (T.bdry y).2, b3, b4, G2.α_eq_of_α_eq b3, G2.α_eq_of_α_eq b4]
  let ψ := isoOfPos (G1 := G1) (G2 := G2) _ _ p1inj p2inj hcard hcard2 _ _ (hσ6 G1 _ _) hα1 (hσ6 G2 _ _) hα2
  refine ⟨[], [], Iso.ofEq (flipSeq_nil G1) (flipSeq_nil G2).symm ψ, fun b => ?_⟩
  rcases honly1 b.1 b.2 with h | h
  · have := isoOfPos_apply (G1 := G1) (G2 := G2) _ _ p1inj p2inj hcard hcard2 _ _ (hσ6 G1 _ _) hα1
      (hσ6 G2 _ _) hα2 0
    rw [show b = x from Subtype.ext h]; exact this
  · have := isoOfPos_apply (G1 := G1) (G2 := G2) _ _ p1inj p2inj hcard hcard2 _ _ (hσ6 G1 _ _) hα1
      (hσ6 G2 _ _) hα2 3
    rw [show b = y from Subtype.ext h]; exact this

/-- Base case: the thrice-punctured sphere. -/
theorem base_S3 {D1 D2 : Type} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]
    {G1 : Gluing D1} {G2 : Gluing D2} (hc1 : G1.Connected) (hc2 : G2.Connected) (T : SameType G1 G2)
    (hcard : Fintype.card D1 = 6) (hbc : G1.bdryCount = 0) (hV : G1.numV = 3) :
    FlipIso G1 G2 T.bdry := by
  classical
  have hcard2 : Fintype.card D2 = 6 := T.card_eq ▸ hcard
  have hcl1 : ∀ x, G1.α x ≠ x := fun x hx => by
    have : Fintype.card G1.Bdry = 0 := hbc
    exact (Fintype.card_eq_zero_iff.mp this).false ⟨x, hx⟩
  have hcl2 : ∀ x, G2.α x ≠ x := fun x hx => by
    have h0 : G2.bdryCount = 0 := T.bdryCount_eq ▸ hbc
    have : Fintype.card G2.Bdry = 0 := h0
    exact (Fintype.card_eq_zero_iff.mp this).false ⟨x, hx⟩
  have hV2 : G2.numV = 3 := T.numV_eq ▸ hV
  have hne1 : Nonempty D1 := Fintype.card_pos_iff.mp (by omega)
  have hne2 : Nonempty D2 := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨d1⟩ := hne1
  obtain ⟨d2⟩ := hne2
  obtain ⟨es1, q1, -, hq1⟩ := G1.exists_enclosed hc1 (p := d1) (fun d _ => hcl1 d) (by omega)
  obtain ⟨es2, q2, -, hq2⟩ := G2.exists_enclosed hc2 (p := d2) (fun d _ => hcl2 d) (by omega)
  refine FlipIso.of_flipSeq es1 es2 ?_
  obtain ⟨a1, a2, a3, a4, a5⟩ := (G1.flipSeq es1).S3_struct hcard hcl1 hq1
  obtain ⟨b1, b2, b3, b4, b5⟩ := (G2.flipSeq es2).S3_struct hcard2 hcl2 hq2
  have p1inj := (G1.flipSeq es1).two_tri_injective q1 _ a2 a3 a4
  have p2inj := (G2.flipSeq es2).two_tri_injective q2 _ b2 b3 b4
  have hσ6 : ∀ {D : Type} [Fintype D] [DecidableEq D] (G : Gluing D) (u v : D) (i : Fin 6),
      G.σ ((![u, G.σ u, G.σ (G.σ u), v, G.σ v, G.σ (G.σ v)] : Fin 6 → D) i) =
        ![u, G.σ u, G.σ (G.σ u), v, G.σ v, G.σ (G.σ v)] (![1, 2, 0, 4, 5, 3] i) := by
    intro D _ _ G u v i; fin_cases i <;> simp [G.σ3]
  have hαt : ∀ {D : Type} [Fintype D] [DecidableEq D] (G : Gluing D) (q : D),
      G.α q = G.σ (G.σ q) → G.α (G.σ (G.α (G.σ q))) = G.σ (G.σ (G.α (G.σ q))) → ∀ i,
      G.α ((![q, G.σ q, G.σ (G.σ q), G.α (G.σ q), G.σ (G.α (G.σ q)), G.σ (G.σ (G.α (G.σ q)))] : Fin 6 → D) i)
        = ![q, G.σ q, G.σ (G.σ q), G.α (G.σ q), G.σ (G.α (G.σ q)), G.σ (G.σ (G.α (G.σ q)))]
          (![2, 3, 0, 1, 5, 4] i) := by
    intro D _ _ G q hq hu i
    have hαa : G.α (G.σ (G.σ q)) = q := by rw [← hq, G.α2]
    fin_cases i <;> simp [hq, hu, hαa, G.α2, G.α_eq_of_α_eq hu]
  let ψ := isoOfPos (G1 := G1.flipSeq es1) (G2 := G2.flipSeq es2) _ _ p1inj p2inj hcard hcard2 _ _
    (hσ6 _ _ _) (hαt _ q1 a1 a5) (hσ6 _ _ _) (hαt _ q2 b1 b5)
  exact ⟨[], [], Iso.ofEq (flipSeq_nil _) (flipSeq_nil _).symm ψ, fun b => absurd b.2 (hcl1 b.1)⟩

end QuiverMutation.Surfaces
