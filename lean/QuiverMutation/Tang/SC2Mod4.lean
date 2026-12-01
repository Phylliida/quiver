import QuiverMutation.Tang.MembershipNP

/-!
# Excluding the global exchange mod 4 (self-cancelling stage 2, milestone SC2-4)

`docs/size-reduction/SELF-CANCEL.md`, claim 6. Without markers, the backward extraction also allows the source
data `−X` (the global `±` exchange). The resulting target `−L` is excluded mod 4:

* if every normal `v i` is `≡ vec(1) (mod 4)`, every `refl (v i)` is `≡ Smat` (`X ↦ −adj X`, `Smat² = 1`), so a
  product of reflections is `≡ 1` or `≡ Smat` mod 4 (`prod_refl_mod4`);
  **correction to claim 6**: not always `≡ 1`;
* if `L ≡ 1 (mod 4)`, then `−L ≡ −1`, which is neither (`neg_not_prod_refl`);
* the T1 normals `ρ.vTP rels` and targets `ρ.LTP rels u` satisfy these congruences (`vTP_mod4`, `LTP_mod4`),
  since all letter matrices lie in `Γ(4)`.
-/

namespace Tang

open QuiverMutation Matrix

/-- Reduction mod 4 of `4 × 4` integer matrices (a ring homomorphism). -/
abbrev red4 : Matrix V4 V4 ℤ →+* Matrix V4 V4 (ZMod 4) := (Int.castRingHom (ZMod 4)).mapMatrix

lemma red4_apply (M : Matrix V4 V4 ℤ) (p q : V4) : red4 M p q = ((M p q : ℤ) : ZMod 4) := rfl

/-- A normal `≡ vec(1)` mod 4 gives a reflection `≡ Smat` mod 4. -/
lemma red4_refl {v : V4 → ℤ} (hv : ∀ q, ((v q : ℤ) : ZMod 4) = ((vec2 1 q : ℤ) : ZMod 4)) :
    red4 (refl v) = red4 Smat := by
  have hj : ∀ q, ((jvec v q : ℤ) : ZMod 4) = ((jvec (vec2 1) q : ℤ) : ZMod 4) := by
    intro q
    obtain ⟨q1, q2⟩ := q
    fin_cases q1 <;> fin_cases q2 <;> simp [jvec, hv]
  ext p q
  simp only [red4_apply, Smat, refl]
  push_cast
  rw [hv p, hj q]

/-- **Products of reflections are `≡ 1` or `≡ Smat` mod 4.** -/
theorem prod_refl_mod4 {m : ℕ} {v : Fin m → V4 → ℤ}
    (hv : ∀ i q, ((v i q : ℤ) : ZMod 4) = ((vec2 1 q : ℤ) : ZMod 4)) (l : List (Fin m)) :
    red4 (l.map fun i => refl (v i)).prod = 1 ∨ red4 (l.map fun i => refl (v i)).prod = red4 Smat := by
  induction l with
  | nil => left; simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, red4_refl (hv i)]
    rcases ih with h | h
    · right; rw [h, mul_one]
    · left; rw [h, ← map_mul, Smat_mul_self, map_one]

/-- **`−L` is not a product of reflections** when the normals are `≡ vec(1)` and `L ≡ 1` mod 4. -/
theorem neg_not_prod_refl {m : ℕ} {v : Fin m → V4 → ℤ}
    (hv : ∀ i q, ((v i q : ℤ) : ZMod 4) = ((vec2 1 q : ℤ) : ZMod 4)) {L : Matrix V4 V4 ℤ}
    (hL : red4 L = 1) : ¬ ∃ l : List (Fin m), (l.map fun i => refl (v i)).prod = -L := by
  rintro ⟨l, hl⟩
  have hneg : red4 (l.map fun i => refl (v i)).prod = -1 := by rw [hl, map_neg, hL]
  rcases prod_refl_mod4 hv l with h | h
  · rw [h] at hneg
    have := congrFun (congrFun hneg (0, 0)) (0, 0)
    simp at this
    exact absurd this (by decide)
  · rw [h] at hneg
    have := congrFun (congrFun hneg (0, 0)) (0, 0)
    simp [red4_apply, Smat, refl, jvec, vec2] at this
    exact absurd this (by decide)

/-! ### The T1 data satisfy the congruences -/

section T1

variable {k : ℕ} (ρ : LetterRep k)

lemma vec2_mod4 {g : Matrix (Fin 2) (Fin 2) ℤ}
    (hg : ((g 0 0 : ℤ) : ZMod 4) = 1 ∧ ((g 0 1 : ℤ) : ZMod 4) = 0 ∧
      ((g 1 0 : ℤ) : ZMod 4) = 0 ∧ ((g 1 1 : ℤ) : ZMod 4) = 1) (q : V4) :
    ((vec2 g q : ℤ) : ZMod 4) = ((vec2 1 q : ℤ) : ZMod 4) := by
  obtain ⟨q1, q2⟩ := q
  obtain ⟨h00, h01, h10, h11⟩ := hg
  fin_cases q1 <;> fin_cases q2 <;> simp [vec2, h00, h01, h10, h11]

theorem vTP_mod4 (rels : List (WordProblem.Word (k + 1))) (i : Fin (mTP rels)) (q : V4) :
    ((ρ.vTP rels i q : ℤ) : ZMod 4) = ((vec2 1 q : ℤ) : ZMod 4) :=
  vec2_mod4 (ρ.wmat_gamma4 _) q

theorem LTP_mod4 (rels : List (WordProblem.Word (k + 1))) (u : WordProblem.Word (k + 1)) :
    red4 (ρ.LTP rels u) = 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := ρ.wmat_gamma4 (commWP u)
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [red4_apply, LetterRep.LTP, Lam]
  fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
    simp [adj2, h00, h01, h10, h11]

end T1

end Tang

/-
Axiom check (`lean/scratch-M/AxiomsSC2.lean`, 2026-11-30): the main theorems of this file depend on
[propext, Classical.choice, Quot.sound].
-/
