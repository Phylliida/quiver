import QuiverMutation.Surfaces2.CutConn

/-!
# The type of a cut one-vertex surface (SURF2, engine E4)

For a closed gluing with a single marked point (all darts glued, `numV = 1`), cutting any arc `{d, α d}` gives a
gluing with two marked points whose boundary consists of the two one-segment components `{d}` and `{α d}`
(`numV_cutG`, `bsucc_cutG_d`, `bsucc_cutG_αd`).  The corners at the single marked point form one cycle of
`ρ = σ ∘ α`; the cut removes the two steps leaving `d` and `α d`.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal Gluing

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D] (G : Gluing D)

lemma sameCycle_of_eqv {a b : D} (h : EqvGen G.RotStep a b) : G.ρPerm.SameCycle a b := by
  induction h with
  | rel a b hab => obtain ⟨-, rfl⟩ := hab; exact ⟨1, by simp [ρPerm_apply]⟩
  | refl => exact Equiv.Perm.SameCycle.refl _ _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

lemma sameCycle_of_numV (h1 : G.numV = 1) (x y : D) : G.ρPerm.SameCycle x y := by
  have : (⟦x⟧ : G.Vtx) = ⟦y⟧ := by
    have hsub : Subsingleton G.Vtx := Fintype.card_le_one_iff_subsingleton.mp (by unfold numV at h1; omega)
    exact Subsingleton.elim _ _
  exact G.sameCycle_of_eqv (Quotient.exact this)

/-- A periodic point reaches its whole cycle within one period. -/
lemma pow_lt_of_periodic (f : Equiv.Perm D) {y z : D} {p : ℕ} (hp : 0 < p) (hper : (f ^ p) y = y)
    (h : f.SameCycle y z) : ∃ j < p, (f ^ j) y = z := by
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  refine ⟨i % p, Nat.mod_lt _ hp, ?_⟩
  have hq : ((f ^ p) ^ (i / p)) y = y := Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hper _
  rw [← hi]
  conv_rhs => rw [← Nat.mod_add_div i p, pow_add, pow_mul, Equiv.Perm.mul_apply, hq]

variable {G}

section cut

variable (hcl : ∀ x, G.α x ≠ x) (h1 : G.numV = 1) (d : D)
include hcl h1

lemma cut_rotStep {x : D} (hx1 : x ≠ d) (hx2 : x ≠ G.α d) : (G.cutG d).RotStep x (G.ρPerm x) := by
  refine ⟨by rw [cutG_α_of G d hx1 hx2]; exact hcl x, ?_⟩
  show G.ρPerm x = G.σ ((G.cutG d).α x)
  rw [cutG_α_of G d hx1 hx2]; rfl

lemma exists_hit (x : D) : ∃ m : ℕ, (G.ρPerm ^ m) x = d ∨ (G.ρPerm ^ m) x = G.α d := by
  obtain ⟨m, hm⟩ := (G.sameCycle_of_numV h1 x d).exists_nat_pow_eq
  exact ⟨m, Or.inl hm⟩

/-- Every dart is joined (in the cut) to its first hit of `{d, α d}` along `ρ`. -/
lemma vtx_first_hit (x : D) : ∀ i ≤ Nat.find (exists_hit hcl h1 d x),
    (⟦(G.ρPerm ^ i) x⟧ : (G.cutG d).Vtx) = ⟦x⟧ := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hlt : i < Nat.find (exists_hit hcl h1 d x) := by omega
    have hno := Nat.find_min (exists_hit hcl h1 d x) hlt
    push_neg at hno
    rw [ρPerm_pow_succ, ← ih (by omega)]
    exact (Quotient.sound (EqvGen.rel _ _ (cut_rotStep hcl h1 d hno.1 hno.2))).symm

lemma vtx_cut_cases (x : D) :
    (⟦x⟧ : (G.cutG d).Vtx) = ⟦d⟧ ∨ (⟦x⟧ : (G.cutG d).Vtx) = ⟦G.α d⟧ := by
  have hs := Nat.find_spec (exists_hit hcl h1 d x)
  have hv := vtx_first_hit hcl h1 d x _ le_rfl
  rcases hs with h | h
  · left; rw [← hv, h]
  · right; rw [← hv, h]

lemma vtx_cut_σ : (⟦G.σ d⟧ : (G.cutG d).Vtx) = ⟦d⟧ := by
  classical
  have hs := Nat.find_spec (exists_hit hcl h1 d (G.σ d))
  have hv := vtx_first_hit hcl h1 d (G.σ d) _ le_rfl
  rcases hs with h | h
  · rw [← hv, h]
  · exfalso
    set m := Nat.find (exists_hit hcl h1 d (G.σ d)) with hm
    have hρ : G.ρPerm (G.α d) = G.σ d := by rw [ρPerm_apply, G.α2]
    have hper : (G.ρPerm ^ (m + 1)) (G.α d) = G.α d := by
      rw [pow_succ, Equiv.Perm.mul_apply, hρ, h]
    obtain ⟨j, hj, hjd⟩ := pow_lt_of_periodic G.ρPerm (Nat.succ_pos m) hper (G.sameCycle_of_numV h1 _ _)
    rcases j with _ | j
    · exact hcl d (by simpa using hjd)
    · have hlt : j < m := by omega
      have := Nat.find_min (exists_hit hcl h1 d (G.σ d)) hlt
      apply this
      left
      have e : (G.ρPerm ^ (j + 1)) (G.α d) = (G.ρPerm ^ j) (G.σ d) := by
        rw [pow_succ, Equiv.Perm.mul_apply, hρ]
      exact e.symm.trans hjd

lemma numV_cutG : (G.cutG d).numV = 2 := by
  classical
  have hb1 : (G.cutG d).α d = d := cutG_α_d G d
  have hb2 : (G.cutG d).α (G.α d) = G.α d := cutG_α_αd G d
  have hne : d ≠ G.α d := fun h => hcl d h.symm
  let f : Fin 2 → (G.cutG d).Vtx := fun i => if i = 0 then ⟦d⟧ else ⟦G.α d⟧
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij => ?_, fun v => ?_⟩
    · fin_cases i <;> fin_cases j
      · rfl
      · exact absurd ((G.cutG d).eq_of_bdry_of_vtx hb1 hb2 hij) hne
      · exact absurd ((G.cutG d).eq_of_bdry_of_vtx hb1 hb2 hij.symm) hne
      · rfl
    · induction v using Quotient.inductionOn with
      | h x =>
        rcases vtx_cut_cases hcl h1 d x with h | h
        · exact ⟨0, h.symm⟩
        · exact ⟨1, h.symm⟩
  unfold numV
  rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]

lemma bsucc_cutG_d : (G.cutG d).bsucc d = d := by
  rw [(G.cutG d).bsucc_eq_iff (cutG_α_d G d) (cutG_α_d G d)]
  exact (vtx_cut_σ hcl h1 d).symm

lemma bsucc_cutG_αd : (G.cutG d).bsucc (G.α d) = G.α d := by
  have := bsucc_cutG_d hcl h1 (G.α d)
  rwa [cutG_αd] at this

lemma cutG_bdry_iff (x : D) : (G.cutG d).α x = x ↔ x = d ∨ x = G.α d := by
  constructor
  · intro h
    by_contra hx
    push_neg at hx
    rw [cutG_α_of G d hx.1 hx.2] at h
    exact hcl x h
  · rintro (rfl | rfl)
    · exact cutG_α_d G x
    · exact cutG_α_αd G d

end cut

end Gluing

end QuiverMutation.Surfaces
