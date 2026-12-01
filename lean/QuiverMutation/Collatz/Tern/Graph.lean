import QuiverMutation.Collatz.Tern.Defs

/-!
# The extended Collatz graph on `ℤ[1/3]`

`docs/collatz/BAND-BLUEPRINT.md`, §2 (B1.1). In the ternary group the stable letters act on `b_x` for every
`x ∈ ℤ[1/3]`: `x ↔ 2x` and `2k + 1 ↔ 6k + 4` (`k ∈ ℤ[1/3]`). Every element of `ℤ[1/3]` is exactly one of even
(`x = 2y`) and odd (`x = 2y + 1`), so the relation is functional: `EStep m n ↔ n = Cext m`. In a functional graph
two points are connected iff their forward orbits meet (`eqvGen_iff_of_functional`); forward orbits of integers
stay in `ℤ`, hence

* **`ext_comp_iff : ((n : ℤ) : Z3) ∈ C₁ ↔ n ∈ compOne`**,

where `C₁` is the component of `1` in the extended graph.
-/

namespace Collatz.Tern

open Collatz

/-! ### Functional relations -/

theorem iterate_comm {α : Type*} (f : α → α) (i j : ℕ) (x : α) : f^[i] (f^[j] x) = f^[j] (f^[i] x) := by
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]

/-- **In a functional graph, connected iff the forward orbits meet.** -/
theorem eqvGen_iff_of_functional {α : Type*} (f : α → α) (R : α → α → Prop) (hR : ∀ x y, R x y ↔ y = f x)
    (x y : α) : Relation.EqvGen R x y ↔ ∃ i j : ℕ, f^[i] x = f^[j] y := by
  constructor
  · intro h
    induction h with
    | rel x y h => exact ⟨1, 0, by simp [(hR x y).1 h]⟩
    | refl x => exact ⟨0, 0, rfl⟩
    | symm x y _ ih => obtain ⟨i, j, h⟩ := ih; exact ⟨j, i, h.symm⟩
    | trans x y z _ _ ih₁ ih₂ =>
      obtain ⟨i, j, h₁⟩ := ih₁
      obtain ⟨i', j', h₂⟩ := ih₂
      refine ⟨i' + i, j + j', ?_⟩
      rw [Function.iterate_add_apply, h₁, iterate_comm, h₂, ← Function.iterate_add_apply]
  · rintro ⟨i, j, h⟩
    have key : ∀ (m : ℕ) (z : α), Relation.EqvGen R z (f^[m] z) := by
      intro m
      induction m with
      | zero => intro z; exact Relation.EqvGen.refl z
      | succ m ih =>
        intro z
        rw [Function.iterate_succ_apply']
        exact Relation.EqvGen.trans _ _ _ (ih z) (Relation.EqvGen.rel _ _ ((hR _ _).2 rfl))
    exact Relation.EqvGen.trans _ _ _ (key i x)
      (h ▸ Relation.EqvGen.symm _ _ (key j y))

/-! ### Parity in `ℤ[1/3]` -/

theorem coe_two : ((2 : Z3) : ℚ) = 2 := by
  show ((Nat.cast 2 : Z3) : ℚ) = 2
  rw [SubringClass.coe_natCast]; norm_num

theorem z3_even_or_odd (x : Z3) : (∃ y : Z3, x = 2 * y) ∨ ∃ y : Z3, x = 2 * y + 1 := by
  obtain ⟨j, m, hm⟩ := x.2
  have h3 : (3 : ℚ) ^ j ≠ 0 := by positivity
  have hx : (x : ℚ) = m / 3 ^ j := by rw [← hm]; field_simp
  rcases Int.even_or_odd m with ⟨m', hm'⟩ | ⟨m', hm'⟩
  · left
    refine ⟨⟨(m' : ℚ) / 3 ^ j, j, m', div_mul_cancel₀ _ h3⟩, Subtype.ext ?_⟩
    show (x : ℚ) = ((2 : Z3) : ℚ) * ((m' : ℚ) / 3 ^ j)
    rw [coe_two, hx, hm']; push_cast; ring
  · right
    obtain ⟨q, hq⟩ := Odd.pow (n := j) (Int.odd_iff.2 (by norm_num : (3 : ℤ) % 2 = 1))
    refine ⟨⟨((m' - q : ℤ) : ℚ) / 3 ^ j, j, m' - q, div_mul_cancel₀ _ h3⟩, Subtype.ext ?_⟩
    show (x : ℚ) = ((2 : Z3) : ℚ) * (((m' - q : ℤ) : ℚ) / 3 ^ j) + ((1 : Z3) : ℚ)
    have e2 : (3 : ℚ) ^ j = 2 * q + 1 := by exact_mod_cast hq
    rw [coe_two, hx, hm', Subring.coe_one]
    push_cast
    field_simp
    linarith [e2]

theorem z3_not_even_odd {x y y' : Z3} (h : x = 2 * y) (h' : x = 2 * y' + 1) : False := by
  have hq : ((y : ℚ) - y') * 2 = 1 := by
    have := congrArg (fun z : Z3 => (z : ℚ)) (h.symm.trans h')
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one, coe_two] at this
    linarith
  obtain ⟨j, m, hm⟩ := (y - y' : Z3).2
  have hm' : ((y : ℚ) - y') * 3 ^ j = m := by simpa using hm
  have key : ((3 : ℤ) ^ j : ℚ) = ((2 * m : ℤ) : ℚ) := by
    push_cast
    rw [← hm']
    linear_combination (-(3 : ℚ) ^ j) * hq
  have key' : (3 : ℤ) ^ j = 2 * m := by exact_mod_cast key
  have hodd : Odd ((3 : ℤ) ^ j) := Odd.pow (Int.odd_iff.2 (by norm_num))
  rw [key'] at hodd
  exact (Int.not_even_iff_odd.2 hodd) (even_two_mul m)

/-! ### The extended step -/

/-- One extended Collatz step (`n = C(m)` on `ℤ[1/3]`). -/
def EStep (m n : Z3) : Prop := m = 2 * n ∨ ∃ k : Z3, m = 2 * k + 1 ∧ n = 6 * k + 4

open Classical in
/-- The extended Collatz map: `x / 2` for even `x`, `3x + 1` for odd `x`. -/
noncomputable def Cext (x : Z3) : Z3 := if h : ∃ y : Z3, x = 2 * y then h.choose else 3 * x + 1

theorem two_mul_cancel {y y' : Z3} (h : 2 * y = 2 * y') : y = y' := by
  have := congrArg (fun z : Z3 => (z : ℚ)) h
  simp only [Subring.coe_mul, coe_two] at this
  apply Subtype.ext
  linarith

theorem eStep_iff (m n : Z3) : EStep m n ↔ n = Cext m := by
  constructor
  · rintro (rfl | ⟨k, rfl, rfl⟩)
    · have h : ∃ y : Z3, 2 * n = 2 * y := ⟨n, rfl⟩
      rw [Cext, dif_pos h]
      exact two_mul_cancel h.choose_spec
    · have h : ¬ ∃ y : Z3, 2 * k + 1 = 2 * y := fun ⟨y, hy⟩ => z3_not_even_odd hy rfl
      rw [Cext, dif_neg h]
      ring
  · intro hn
    rcases z3_even_or_odd m with ⟨y, hy⟩ | ⟨k, hk⟩
    · left
      have h : ∃ y : Z3, m = 2 * y := ⟨y, hy⟩
      rw [Cext, dif_pos h] at hn
      rw [hn]
      exact h.choose_spec
    · right
      have h : ¬ ∃ y : Z3, m = 2 * y := fun ⟨y, hy⟩ => z3_not_even_odd hy hk
      rw [Cext, dif_neg h] at hn
      exact ⟨k, hk, by rw [hn, hk]; ring⟩

/-- The component of `1` in the extended graph. -/
def C1 : Set Z3 := {x | Relation.EqvGen EStep x 1}

theorem mem_C1_of_step {m n : Z3} (h : EStep m n) : m ∈ C1 ↔ n ∈ C1 :=
  ⟨fun hm => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h)) hm,
    fun hn => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h) hn⟩

/-! ### Comparison with the integer graph -/

/-- The integer Collatz map (on `ℤ`). -/
def Cint (m : ℤ) : ℤ := if m % 2 = 0 then m / 2 else 3 * m + 1

theorem cStep_iff (m n : ℤ) : CStep m n ↔ n = Cint m := by
  constructor
  · rintro (rfl | ⟨k, rfl, rfl⟩)
    · simp only [Cint]
      rw [if_pos (by omega)]
      omega
    · simp only [Cint]
      rw [if_neg (by omega)]
      ring
  · intro hn
    simp only [Cint] at hn
    split_ifs at hn with h
    · left; omega
    · right; exact ⟨m / 2, by omega, by omega⟩

theorem coe_two_mul (n : ℤ) : (((2 * n : ℤ)) : Z3) = 2 * (n : Z3) := by push_cast; ring

theorem Cext_coe (m : ℤ) : Cext (m : Z3) = ((Cint m : ℤ) : Z3) := by
  symm
  rw [← eStep_iff]
  by_cases h : m % 2 = 0
  · left
    simp only [Cint, if_pos h]
    rw [← coe_two_mul]
    congr 1
    omega
  · right
    refine ⟨((m / 2 : ℤ) : Z3), ?_, ?_⟩
    · have : m = 2 * (m / 2) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring
    · simp only [Cint, if_neg h]
      have : m = 2 * (m / 2) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring

theorem Cext_iterate_coe (i : ℕ) (m : ℤ) : Cext^[i] (m : Z3) = ((Cint^[i] m : ℤ) : Z3) := by
  induction i generalizing m with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Cext_coe, ih]

theorem intCast_z3_injective : Function.Injective (fun m : ℤ => (m : Z3)) := by
  intro m m' h
  simpa using congrArg (fun z : Z3 => (z : ℚ)) h

/-- **The extended component of `1` meets `ℤ` in `compOne`.** -/
theorem ext_comp_iff (n : ℤ) : ((n : ℤ) : Z3) ∈ C1 ↔ n ∈ compOne := by
  show Relation.EqvGen EStep (n : Z3) 1 ↔ Relation.EqvGen CStep n 1
  rw [eqvGen_iff_of_functional Cext EStep eStep_iff, eqvGen_iff_of_functional Cint CStep cStep_iff]
  have h1 : (1 : Z3) = ((1 : ℤ) : Z3) := by simp
  rw [h1]
  simp only [Cext_iterate_coe]
  exact exists₂_congr fun i j => intCast_z3_injective.eq_iff

end Collatz.Tern
