import Mathlib

/-!
# Beineke–Brüstle–Hille over `ℝ`: the surfaces `V(C)` and the group `Γ̄`

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213), §2, §4, §5.

* `fM p = x² + y² + z² − xyz` and `VC C = {p ∈ ℝ³ | fM p = C}` (the paper's `V(C)` over `ℝ`).
* `rmu k` — the Vieta involutions `μ₁, μ₂, μ₃`; `RGen` — one generator step of `Γ̄ = Γ ⋊ S₃` (with the
  transpositions `(12)`, `(23)`); `ROrbit` — the `Γ̄`-orbit relation (reflexive–transitive closure;
  all generators are involutions, so it is the orbit relation of the group).
-/

namespace QuiverMutation.BBH

/-- Real triples. -/
abbrev R3 := ℝ × ℝ × ℝ

/-- The Markov polynomial `f(x, y, z) = x² + y² + z² − xyz` on `ℝ³`. -/
def fM (p : R3) : ℝ := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 - p.1 * p.2.1 * p.2.2

@[simp] lemma fM_mk (x y z : ℝ) : fM (x, y, z) = x ^ 2 + y ^ 2 + z ^ 2 - x * y * z := rfl

/-- The real surface `V(C) = {f = C}`. -/
def VC (C : ℝ) : Set R3 := {p | fM p = C}

lemma continuous_fM : Continuous fM := by unfold fM; fun_prop

lemma isClosed_VC (C : ℝ) : IsClosed (VC C) := isClosed_eq continuous_fM continuous_const

/-- The Vieta involutions of BBH §2 on real triples (`rmu 0, 1, 2` = `μ₁, μ₂, μ₃`). -/
def rmu (k : Fin 3) (t : R3) : R3 :=
  if k = 0 then (t.2.1 * t.2.2 - t.1, t.2.1, t.2.2)
  else if k = 1 then (t.1, t.1 * t.2.2 - t.2.1, t.2.2)
  else (t.1, t.2.1, t.1 * t.2.1 - t.2.2)

@[simp] lemma rmu_zero (x y z : ℝ) : rmu 0 (x, y, z) = (y * z - x, y, z) := rfl
@[simp] lemma rmu_one (x y z : ℝ) : rmu 1 (x, y, z) = (x, x * z - y, z) := rfl
@[simp] lemma rmu_two (x y z : ℝ) : rmu 2 (x, y, z) = (x, y, x * y - z) := rfl

/-- The transposition `(12)`. -/
def rsw12 (t : R3) : R3 := (t.2.1, t.1, t.2.2)
/-- The transposition `(23)`. -/
def rsw23 (t : R3) : R3 := (t.1, t.2.2, t.2.1)

@[simp] lemma rsw12_mk (x y z : ℝ) : rsw12 (x, y, z) = (y, x, z) := rfl
@[simp] lemma rsw23_mk (x y z : ℝ) : rsw23 (x, y, z) = (x, z, y) := rfl
@[simp] lemma rsw12_rsw12 (t : R3) : rsw12 (rsw12 t) = t := rfl
@[simp] lemma rsw23_rsw23 (t : R3) : rsw23 (rsw23 t) = t := rfl

lemma rfin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp

@[simp] lemma rmu_rmu (k : Fin 3) (t : R3) : rmu k (rmu k t) = t := by
  obtain ⟨x, y, z⟩ := t
  rcases rfin3_cases k with rfl | rfl | rfl <;> simp

lemma fM_rmu (k : Fin 3) (t : R3) : fM (rmu k t) = fM t := by
  obtain ⟨x, y, z⟩ := t
  rcases rfin3_cases k with rfl | rfl | rfl <;> simp <;> ring

lemma fM_rsw12 (t : R3) : fM (rsw12 t) = fM t := by
  obtain ⟨x, y, z⟩ := t; simp; ring
lemma fM_rsw23 (t : R3) : fM (rsw23 t) = fM t := by
  obtain ⟨x, y, z⟩ := t; simp; ring

lemma continuous_rmu (k : Fin 3) : Continuous (rmu k) := by
  rcases rfin3_cases k with rfl | rfl | rfl
  · have : rmu 0 = fun t : R3 => (t.2.1 * t.2.2 - t.1, t.2.1, t.2.2) := rfl
    rw [this]; fun_prop
  · have : rmu 1 = fun t : R3 => (t.1, t.1 * t.2.2 - t.2.1, t.2.2) := rfl
    rw [this]; fun_prop
  · have : rmu 2 = fun t : R3 => (t.1, t.2.1, t.1 * t.2.1 - t.2.2) := rfl
    rw [this]; fun_prop

lemma continuous_rsw12 : Continuous rsw12 := by unfold rsw12; fun_prop
lemma continuous_rsw23 : Continuous rsw23 := by unfold rsw23; fun_prop

/-- One generator step of `Γ̄`. -/
inductive RGen : R3 → R3 → Prop
  | muStep (k : Fin 3) (t : R3) : RGen t (rmu k t)
  | s12 (t : R3) : RGen t (rsw12 t)
  | s23 (t : R3) : RGen t (rsw23 t)

/-- The `Γ̄`-orbit relation on real triples. -/
def ROrbit : R3 → R3 → Prop := Relation.ReflTransGen RGen

lemma RGen.symm {t t' : R3} (h : RGen t t') : RGen t' t := by
  cases h with
  | muStep k t => have := RGen.muStep k (rmu k t); rwa [rmu_rmu] at this
  | s12 t => have := RGen.s12 (rsw12 t); rwa [rsw12_rsw12] at this
  | s23 t => have := RGen.s23 (rsw23 t); rwa [rsw23_rsw23] at this

lemma ROrbit.refl (t : R3) : ROrbit t t := Relation.ReflTransGen.refl

lemma ROrbit.symm {t t' : R3} (h : ROrbit t t') : ROrbit t' t :=
  Relation.ReflTransGen.symmetric (fun _ _ h => h.symm) h

lemma ROrbit.trans {t t' t'' : R3} (h : ROrbit t t') (h' : ROrbit t' t'') : ROrbit t t'' :=
  Relation.ReflTransGen.trans h h'

lemma ROrbit.step {t t' t'' : R3} (h : ROrbit t t') (h' : RGen t' t'') : ROrbit t t'' :=
  Relation.ReflTransGen.tail h h'

lemma RGen.orbit {t t' : R3} (h : RGen t t') : ROrbit t t' := Relation.ReflTransGen.single h

lemma RGen.fM_eq {t t' : R3} (h : RGen t t') : fM t' = fM t := by
  cases h with
  | muStep k t => exact fM_rmu k t
  | s12 t => exact fM_rsw12 t
  | s23 t => exact fM_rsw23 t

/-- **Lemma 3.1 over `ℝ`.** `f` is constant on `Γ̄`-orbits. -/
lemma ROrbit.fM_eq {t t' : R3} (h : ROrbit t t') : fM t' = fM t := by
  induction h with
  | refl => rfl
  | tail _ hs ih => rw [hs.fM_eq, ih]

/-- Every generator maps `V(C)` into itself. -/
lemma RGen.mem_VC {C : ℝ} {t t' : R3} (h : RGen t t') (ht : t ∈ VC C) : t' ∈ VC C := by
  simp only [VC, Set.mem_setOf_eq] at *; rw [h.fM_eq, ht]

lemma ROrbit.mem_VC {C : ℝ} {t t' : R3} (h : ROrbit t t') (ht : t ∈ VC C) : t' ∈ VC C := by
  simp only [VC, Set.mem_setOf_eq] at *; rw [h.fM_eq, ht]

end QuiverMutation.BBH
