import Mathlib

/-!
# Modular machines on `ℤ²`

Milestone N2 (second half) of `docs/tang-undecidability/BLUEPRINT-N.md`, §2.2 and §2.5.

A modular machine with modulus `M` is a partial map `δ : (a, b) ↦ (c, D)` on digits `a, b < M`
(Simpson's quadruples `(a, b, c, D)`; determinism is built in). On `(α, β) = (uM + a, vM + b)` it acts by
`(uM² + c, v)` if `D = R` and by `(u, vM² + c)` if `D = L`. `(0, 0)` is terminal.

Main results:
* `step_src`, `step_decomp`: the steps are exactly the affine maps `src q w ↦ tgt q w`, `q ∈ quads`;
* `halting_src_iff`: determinism makes the halting set locally invariant,
  `src q w ∈ Halting ↔ tgt q w ∈ Halting`;
* `zero_mem_halting`, `step_nonneg`.
-/

namespace WordProblem

/-- A modular machine: modulus `M` and a partial table `δ a b = some (c, D)`. -/
structure ModMachine where
  M : ℕ
  δ : ℕ → ℕ → Option (ℕ × Turing.Dir)
  M_pos : 0 < M
  δ00 : δ 0 0 = none

namespace ModMachine

variable (mm : ModMachine)

/-- One step of the machine on `ℤ²` (floor division and nonnegative remainder, since `M > 0`). -/
def step (p : ℤ × ℤ) : Option (ℤ × ℤ) :=
  match mm.δ (p.1 % mm.M).toNat (p.2 % mm.M).toNat with
  | none => none
  | some (c, .right) => some (p.1 / mm.M * (mm.M : ℤ) ^ 2 + c, p.2 / mm.M)
  | some (c, .left) => some (p.1 / mm.M, p.2 / mm.M * (mm.M : ℤ) ^ 2 + c)

/-- The configurations from which the machine reaches `(0, 0)`. -/
def Halting : Set (ℤ × ℤ) := {p | StateTransition.Reaches mm.step p (0, 0)}

/-- Simpson's quadruple set: the graph of `δ` restricted to digits `a, b < M`. -/
def quads : List (ℕ × ℕ × ℕ × Turing.Dir) :=
  (List.range mm.M ×ˢ List.range mm.M).filterMap fun ab =>
    (mm.δ ab.1 ab.2).map fun cd => (ab.1, ab.2, cd.1, cd.2)

theorem mem_quads (q : ℕ × ℕ × ℕ × Turing.Dir) :
    q ∈ mm.quads ↔ q.1 < mm.M ∧ q.2.1 < mm.M ∧ mm.δ q.1 q.2.1 = some (q.2.2.1, q.2.2.2) := by
  obtain ⟨a, b, c, D⟩ := q
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, hxy, hm⟩ := List.mem_filterMap.1 h
    obtain ⟨⟨c', D'⟩, hδ, he⟩ := Option.map_eq_some_iff.1 hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    rw [List.mem_product, List.mem_range, List.mem_range] at hxy
    exact ⟨hxy.1, hxy.2, hδ⟩
  · rintro ⟨ha, hb, hδ⟩
    refine List.mem_filterMap.2
      ⟨(a, b), List.mem_product.2 ⟨List.mem_range.2 ha, List.mem_range.2 hb⟩, ?_⟩
    simp only at hδ
    simp only [hδ, Option.map_some]

/-- Source affine map of a quadruple `q = (a, b, c, D)`: `(u, v) ↦ (M u + a, M v + b)`. -/
def src (q : ℕ × ℕ × ℕ × Turing.Dir) (w : ℤ × ℤ) : ℤ × ℤ :=
  ((mm.M : ℤ) * w.1 + q.1, (mm.M : ℤ) * w.2 + q.2.1)

/-- Target affine map of a quadruple `q = (a, b, c, D)`: `(u, v) ↦ (M² u + c, v)` if `D = R`,
`(u, v) ↦ (u, M² v + c)` if `D = L`. -/
def tgt (q : ℕ × ℕ × ℕ × Turing.Dir) (w : ℤ × ℤ) : ℤ × ℤ :=
  match q.2.2.2 with
  | .right => ((mm.M : ℤ) ^ 2 * w.1 + q.2.2.1, w.2)
  | .left => (w.1, (mm.M : ℤ) ^ 2 * w.2 + q.2.2.1)

@[simp] theorem tgt_right (a b c : ℕ) (w : ℤ × ℤ) :
    mm.tgt (a, b, c, .right) w = ((mm.M : ℤ) ^ 2 * w.1 + c, w.2) := rfl

@[simp] theorem tgt_left (a b c : ℕ) (w : ℤ × ℤ) :
    mm.tgt (a, b, c, .left) w = (w.1, (mm.M : ℤ) ^ 2 * w.2 + c) := rfl

theorem step_zero : mm.step (0, 0) = none := by
  simp [step, mm.δ00]

/-- Each quadruple acts as `src q w ↦ tgt q w`. -/
theorem step_src {q : ℕ × ℕ × ℕ × Turing.Dir} (hq : q ∈ mm.quads) (w : ℤ × ℤ) :
    mm.step (mm.src q w) = some (mm.tgt q w) := by
  obtain ⟨a, b, c, D⟩ := q
  obtain ⟨ha, hb, hδ⟩ := (mm.mem_quads _).1 hq
  simp only at ha hb hδ
  have hM : (0 : ℤ) < mm.M := by exact_mod_cast mm.M_pos
  have hM0 : (mm.M : ℤ) ≠ 0 := hM.ne'
  have e1 : ((mm.M : ℤ) * w.1 + a) % mm.M = a := by
    rw [add_comm, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha)]
  have e2 : ((mm.M : ℤ) * w.2 + b) % mm.M = b := by
    rw [add_comm, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hb)]
  have d1 : ((mm.M : ℤ) * w.1 + a) / mm.M = w.1 := by
    rw [add_comm, Int.add_mul_ediv_left _ _ hM0,
      Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast ha), zero_add]
  have d2 : ((mm.M : ℤ) * w.2 + b) / mm.M = w.2 := by
    rw [add_comm, Int.add_mul_ediv_left _ _ hM0,
      Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hb), zero_add]
  unfold step src
  simp only
  rw [e1, e2, Int.toNat_natCast, Int.toNat_natCast, hδ]
  cases D
  · simp only [d1, d2, tgt_left, Option.some.injEq, Prod.mk.injEq, true_and]
    ring
  · simp only [d1, d2, tgt_right, Option.some.injEq, Prod.mk.injEq, and_true]
    ring

/-- Every step is `src q w ↦ tgt q w` for some quadruple `q` and some `w`. -/
theorem step_decomp {p p' : ℤ × ℤ} (h : mm.step p = some p') :
    ∃ q ∈ mm.quads, ∃ w : ℤ × ℤ, p = mm.src q w ∧ p' = mm.tgt q w := by
  have hM : (0 : ℤ) < mm.M := by exact_mod_cast mm.M_pos
  have ha : (((p.1 % mm.M).toNat : ℕ) : ℤ) = p.1 % mm.M :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')
  have hb : (((p.2 % mm.M).toNat : ℕ) : ℤ) = p.2 % mm.M :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')
  have haM : (p.1 % mm.M).toNat < mm.M := by
    have := Int.emod_lt_of_pos p.1 hM
    omega
  have hbM : (p.2 % mm.M).toNat < mm.M := by
    have := Int.emod_lt_of_pos p.2 hM
    omega
  unfold step at h
  rcases hδ : mm.δ (p.1 % mm.M).toNat (p.2 % mm.M).toNat with _ | ⟨c, D⟩ <;> rw [hδ] at h
  · exact absurd h (by simp)
  · refine ⟨((p.1 % mm.M).toNat, (p.2 % mm.M).toNat, c, D), (mm.mem_quads _).2 ⟨haM, hbM, hδ⟩,
      (p.1 / mm.M, p.2 / mm.M), ?_, ?_⟩
    · simp only [src, ha, hb, Int.mul_ediv_add_emod]
    · cases D
      · simp only [Option.some.injEq] at h
        subst h
        simp only [tgt_left, mul_comm]
      · simp only [Option.some.injEq] at h
        subst h
        simp only [tgt_right, mul_comm]

/-- Determinism makes the halting set locally invariant under each quadruple. -/
theorem halting_src_iff {q : ℕ × ℕ × ℕ × Turing.Dir} (hq : q ∈ mm.quads) (w : ℤ × ℤ) :
    mm.src q w ∈ mm.Halting ↔ mm.tgt q w ∈ mm.Halting := by
  have hs := mm.step_src hq w
  constructor
  · intro h
    have h' : Relation.ReflTransGen (fun a b => b ∈ mm.step a) (mm.src q w) (0, 0) := h
    rcases Relation.ReflTransGen.cases_head_iff.1 h' with h0 | ⟨c, hc, hr⟩
    · rw [h0, step_zero] at hs
      exact absurd hs (by simp)
    · have hc' : mm.step (mm.src q w) = some c := hc
      rw [hs, Option.some.injEq] at hc'
      subst hc'
      exact hr
  · intro h
    exact Relation.ReflTransGen.head (show mm.tgt q w ∈ mm.step (mm.src q w) from hs) h

/-- The preimages of the halting set under `src q` and `tgt q` agree (for `q ∈ quads`). -/
theorem src_preimage_halting {q : ℕ × ℕ × ℕ × Turing.Dir} (hq : q ∈ mm.quads) :
    mm.src q ⁻¹' mm.Halting = mm.tgt q ⁻¹' mm.Halting :=
  Set.ext fun w => mm.halting_src_iff hq w

theorem zero_mem_halting : ((0, 0) : ℤ × ℤ) ∈ mm.Halting :=
  Relation.ReflTransGen.refl

/-- Configurations in `ℕ²` stay in `ℕ²`. -/
theorem step_nonneg {p p' : ℤ × ℤ} (h1 : 0 ≤ p.1) (h2 : 0 ≤ p.2) (h : mm.step p = some p') :
    0 ≤ p'.1 ∧ 0 ≤ p'.2 := by
  have hM : (0 : ℤ) ≤ mm.M := Int.natCast_nonneg _
  have e1 : 0 ≤ p.1 / mm.M := Int.ediv_nonneg h1 hM
  have e2 : 0 ≤ p.2 / mm.M := Int.ediv_nonneg h2 hM
  unfold step at h
  rcases hδ : mm.δ (p.1 % mm.M).toNat (p.2 % mm.M).toNat with _ | ⟨c, D⟩ <;> rw [hδ] at h
  · exact absurd h (by simp)
  · cases D
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨e1, add_nonneg (mul_nonneg e2 (pow_nonneg hM 2)) (Int.natCast_nonneg c)⟩
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨add_nonneg (mul_nonneg e1 (pow_nonneg hM 2)) (Int.natCast_nonneg c), e2⟩

end ModMachine

end WordProblem
