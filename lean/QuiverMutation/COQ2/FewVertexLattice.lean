import QuiverMutation.COQ2.FewVertex

/-!
# Alexander lattices of quivers on 2 and 3 vertices ([FN, Ex 9.1, 9.2])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).

* `fn_ex_9_1_lattices`: `𝐝_1 = (t - 1)ℤ + xℤ`, `𝐝_2 = Δ_Q(t) ℤ` for `n = 2`.
* `fn_ex_9_2_lattices`: `𝐝_1 = (t - 1)ℤ + gcd(x, y, z)ℤ`, `𝐝_2` = the ℤ-span of the nine `2 × 2` minors
  listed in [FN] = the ℤ-span of the nine polynomials of [FN, (9.5)] (the columns of the matrix
  `(eq:d2-3vert)`), and `𝐝_3 = Δ_Q(t) ℤ` for `n = 3`.
-/

namespace QuiverMutation.COQ2

open Matrix QuiverMutation QuiverMutation.COQ Polynomial

variable {n : ℕ}

/-- `1 × 1` minors are the entries. -/
lemma minorSpan_one (A : Matrix (Fin n) (Fin n) ℤ[X]) :
    minorSpan A 1 = Submodule.span ℤ {p | ∃ i j, p = A i j} := by
  unfold minorSpan
  congr 1
  ext p
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨f, g, rfl⟩; exact ⟨f 0, g 0, by rw [det_unique]; rfl⟩
  · rintro ⟨i, j, rfl⟩
    refine ⟨OrderEmbedding.ofStrictMono (fun _ => i) (fun a b h => absurd h (by
      have := Subsingleton.elim a b; subst this; exact lt_irrefl a)),
      OrderEmbedding.ofStrictMono (fun _ => j) (fun a b h => absurd h (by
      have := Subsingleton.elim a b; subst this; exact lt_irrefl a)), ?_⟩
    rw [det_unique]; rfl

/-- `n × n` minors: only the determinant. -/
lemma minorSpan_full (A : Matrix (Fin n) (Fin n) ℤ[X]) :
    minorSpan A n = Submodule.span ℤ {A.det} := by
  unfold minorSpan
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  have hc : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hid : ∀ f : Fin n ↪o Fin n, f = (OrderIso.refl (Fin n)).toOrderEmbedding := fun f => by
    have h1 := Finset.orderEmbOfFin_unique' hc (f := f) (fun x => Finset.mem_univ _)
    have h2 := Finset.orderEmbOfFin_unique' hc (f := (OrderIso.refl (Fin n)).toOrderEmbedding)
      (fun x => Finset.mem_univ _)
    rw [h1, h2]
  constructor
  · rintro ⟨f, g, rfl⟩; rw [hid f, hid g]; rfl
  · rintro rfl
    exact ⟨(OrderIso.refl (Fin n)).toOrderEmbedding, (OrderIso.refl (Fin n)).toOrderEmbedding, rfl⟩

lemma span_pair_eq {a b c d : ℤ[X]} (h1 : c ∈ Submodule.span ℤ {a, b}) (h2 : d ∈ Submodule.span ℤ {a, b})
    (h3 : a ∈ Submodule.span ℤ {c, d}) (h4 : b ∈ Submodule.span ℤ {c, d}) :
    Submodule.span ℤ ({a, b} : Set ℤ[X]) = Submodule.span ℤ {c, d} := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro x (rfl | rfl) <;> assumption
  · rw [Submodule.span_le]; rintro x (rfl | rfl) <;> assumption

/-- **[FN, Ex 9.1]** For `n = 2`: `𝐝_1(Q, t) = (t - 1)ℤ + xℤ` and `𝐝_2(Q, t) = Δ_Q(t) ℤ`. -/
theorem fn_ex_9_1_lattices (x : ℤ) :
    alexLattice (companion (quiv2 x)) 1 = Submodule.span ℤ {X - 1, C x} ∧
    alexLattice (companion (quiv2 x)) 2 = Submodule.span ℤ {X ^ 2 + X * C (-2 + x ^ 2) + 1} := by
  constructor
  · rw [alexLattice, minorSpan_one, fn_ex_9_1_param]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro p ⟨i, j, rfl⟩
      fin_cases i <;> fin_cases j <;> simp only [of_apply, cons_val', cons_val_zero, cons_val_one,
        empty_val', cons_val_fin_one, Fin.zero_eta, Fin.mk_one, head_cons]
      · exact Submodule.subset_span (by simp)
      · -- `-t x = -x (t - 1) - x`
        have : -X * C x = (-x) • (X - 1) + (-1 : ℤ) • C x := by
          simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_one, ← C_eq_intCast, Int.cast_id]; ring
        rw [this]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    · rw [Submodule.span_le]
      rintro p (rfl | rfl)
      · exact Submodule.subset_span ⟨0, 0, by simp⟩
      · exact Submodule.subset_span ⟨1, 0, by simp⟩
  · rw [alexLattice]
    refine (minorSpan_full _).trans ?_
    rw [← (fn_ex_9_1 x).1]; rfl

/-- `a + b t + c t^2`. -/
noncomputable def pp (a b c : ℤ) : ℤ[X] := C a + C b * X + C c * X ^ 2

/-- **[FN, Ex 9.2]**, the two spanning sets of `𝐝_2(Q, t)`: the nine `2 × 2` minors listed in [FN] and the
nine columns of [FN, (eq:d2-3vert)] span the same lattice. -/
theorem fn_ex_9_2_d2_spans (x y z : ℤ) :
    Submodule.span ℤ ({pp (1:ℤ) (y^2-2) 1, pp (-x) (x+y*z) 0, pp (z+x*y) (-z) 0, pp 0 (x+y*z) (-x), pp 1 (z^2-2) 1, pp (-y) (y+x*z) 0, pp 0 (-z) (z+x*y), pp 0 (y+x*z) (-y), pp 1 (x^2-2) 1} : Set ℤ[X]) =
      Submodule.span ℤ {pp 1 (x^2-2) 1, pp 1 (y^2-2) 1, pp 1 (z^2-2) 1, pp 0 (x+y*z) (-x), pp 0 (y+x*z) (-y), pp 0 (z+x*y) (-z), pp 0 (x^3+2*y*z) 0, pp 0 (y^3+2*x*z) 0, pp 0 (z^3+2*x*y) 0} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have e : pp (1:ℤ) (y^2-2) 1 = (1) • pp 1 (y^2-2) 1 := by
        simp only [pp, zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, map_add, map_sub, map_mul, map_neg,
          map_pow, map_one, map_zero, map_ofNat]; ring
      rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have e : pp (-x) (x+y*z) 0 = (-x) • pp 1 (x^2-2) 1 + (-1) • pp 0 (x+y*z) (-x) + (1) • pp 0 (x^3+2*y*z) 0 := by
        simp only [pp, zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, map_add, map_sub, map_mul, map_neg,
          map_pow, map_one, map_zero, map_ofNat]; ring
      rw [e]; exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · have e : pp (z+x*y) (-z) 0 = (x*y) • pp 1 (x^2-2) 1 + (z) • pp 1 (y^2-2) 1 + (y) • pp 0 (x+y*z) (-x) + (1) • pp 0 (z+x*y) (-z) + (-y) • pp 0 (x^3+2*y*z) 0 := by
        simp only [pp, zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, map_add, map_sub, map_mul, map_neg,
          map_pow, map_one, map_zero, map_ofNat]; ring
      rw [e]; exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · have e : pp 0 (x+y*z) (-x) = (1) • pp 0 (x+y*z) (-x) := by
        simp only [pp, zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, map_add, map_sub, map_mul, map_neg,
          map_pow, map_one, map_zero, map_ofNat]; ring
      rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have e : pp 1 (z^2-2) 1 = (1) • pp 1 (z^2-2) 1 := by
        simp only [pp, zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, map_add, map_sub, map_mul, map_neg,
          map_pow, map_one, map_zero, map_ofNat]; ring
      rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have e : pp (-y) (y+x*z) 0 = (-y) • pp 1 (y^2-2) 1 + (-1) • pp 0 (y+x*z) (-y) + (1) • pp 0 (y^3+2*x*z) 0 := by
        simp only [pp, zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, map_add, map_sub, map_mul, map_neg,
          map_pow, map_one, map_zero, map_ofNat]; ring
      rw [e]; exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · have e : pp 0 (-z) (z+x*y) = (z) • pp 1 (y^2-2) 1 + (-z) • pp 1 (z^2-2) 1 + (-y) • pp 0 (x+y*z) (-x) + (-1) • pp 0 (z+x*y) (-z) + (1) • pp 0 (z^3+2*x*y) 0 := by
        simp only [pp, zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, map_add, map_sub, map_mul, map_neg,
          map_pow, map_one, map_zero, map_ofNat]; ring
      rw [e]; exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · have e : pp 0 (y+x*z) (-y) = (1) • pp 0 (y+x*z) (-y) := by
        simp only [pp, zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, map_add, map_sub, map_mul, map_neg,
          map_pow, map_one, map_zero, map_ofNat]; ring
      rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have e : pp 1 (x^2-2) 1 = (1) • pp 1 (x^2-2) 1 := by
        simp only [pp, zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, map_add, map_sub, map_mul, map_neg,
          map_pow, map_one, map_zero, map_ofNat]; ring
      rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [Submodule.span_le]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have e : pp 1 (x^2-2) 1 = (1) • pp 1 (x^2-2) 1 := by
        simp only [pp, zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, map_add, map_sub, map_mul, map_neg,
          map_pow, map_one, map_zero, map_ofNat]; ring
      rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have e : pp 1 (y^2-2) 1 = (1) • pp (1:ℤ) (y^2-2) 1 := by
        simp only [pp, zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, map_add, map_sub, map_mul, map_neg,
          map_pow, map_one, map_zero, map_ofNat]; ring
      rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have e : pp 1 (z^2-2) 1 = (1) • pp 1 (z^2-2) 1 := by
        simp only [pp, zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, map_add, map_sub, map_mul, map_neg,
          map_pow, map_one, map_zero, map_ofNat]; ring
      rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have e : pp 0 (x+y*z) (-x) = (1) • pp 0 (x+y*z) (-x) := by
        simp only [pp, zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, map_add, map_sub, map_mul, map_neg,
          map_pow, map_one, map_zero, map_ofNat]; ring
      rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have e : pp 0 (y+x*z) (-y) = (1) • pp 0 (y+x*z) (-y) := by
        simp only [pp, zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, map_add, map_sub, map_mul, map_neg,
          map_pow, map_one, map_zero, map_ofNat]; ring
      rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have e : pp 0 (z+x*y) (-z) = (-z) • pp (1:ℤ) (y^2-2) 1 + (y) • pp (-x) (x+y*z) 0 + (1) • pp (z+x*y) (-z) 0 := by
        simp only [pp, zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, map_add, map_sub, map_mul, map_neg,
          map_pow, map_one, map_zero, map_ofNat]; ring
      rw [e]; exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · have e : pp 0 (x^3+2*y*z) 0 = (1) • pp (-x) (x+y*z) 0 + (1) • pp 0 (x+y*z) (-x) + (x) • pp 1 (x^2-2) 1 := by
        simp only [pp, zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, map_add, map_sub, map_mul, map_neg,
          map_pow, map_one, map_zero, map_ofNat]; ring
      rw [e]; exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · have e : pp 0 (y^3+2*x*z) 0 = (y) • pp (1:ℤ) (y^2-2) 1 + (1) • pp (-y) (y+x*z) 0 + (1) • pp 0 (y+x*z) (-y) := by
        simp only [pp, zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, map_add, map_sub, map_mul, map_neg,
          map_pow, map_one, map_zero, map_ofNat]; ring
      rw [e]; exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · have e : pp 0 (z^3+2*x*y) 0 = (-2*z) • pp (1:ℤ) (y^2-2) 1 + (y) • pp (-x) (x+y*z) 0 + (1) • pp (z+x*y) (-z) 0 + (y) • pp 0 (x+y*z) (-x) + (z) • pp 1 (z^2-2) 1 + (1) • pp 0 (-z) (z+x*y) := by
        simp only [pp, zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, map_add, map_sub, map_mul, map_neg,
          map_pow, map_one, map_zero, map_ofNat]; ring
      rw [e]; exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

lemma fn_ex_9_2_param (x y z : ℤ) :
    paramComp (companion (quiv3 x y z)) =
      !![X - 1, -X * C x, -X * C z; C x, X - 1, -X * C y; C z, C y, X - 1] := by
  rw [companion_quiv3]
  ext i j; fin_cases i <;> fin_cases j <;> simp [paramComp] <;> ring

lemma orderEmb_two_three (f : Fin 2 ↪o Fin 3) : ∃ i : Fin 3, ∀ t, f t = Fin.succAbove i t := by
  have h01 : f 0 < f 1 := f.strictMono (by decide)
  have hf : ∀ t : Fin 2, t = 0 ∨ t = 1 := fun t => by fin_cases t <;> simp
  generalize ha : f 0 = a at h01
  generalize hb : f 1 = b at h01
  fin_cases a <;> fin_cases b <;> simp at h01
  · exact ⟨2, fun t => by rcases hf t with rfl | rfl <;> simp [ha, hb] <;> rfl⟩
  · exact ⟨1, fun t => by rcases hf t with rfl | rfl <;> simp [ha, hb] <;> rfl⟩
  · exact ⟨0, fun t => by rcases hf t with rfl | rfl <;> simp [ha, hb] <;> rfl⟩

lemma minorSet_two_three (A : Matrix (Fin 3) (Fin 3) ℤ[X]) :
    {p | ∃ f g : Fin 2 ↪o Fin 3, p = (A.submatrix f g).det} =
      {p | ∃ i j : Fin 3, p = (A.submatrix (Fin.succAbove i) (Fin.succAbove j)).det} := by
  ext p
  constructor
  · rintro ⟨f, g, rfl⟩
    obtain ⟨i, hi⟩ := orderEmb_two_three f
    obtain ⟨j, hj⟩ := orderEmb_two_three g
    exact ⟨i, j, by congr 1; ext a b; simp [hi, hj]⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨Fin.succAboveOrderEmb i, Fin.succAboveOrderEmb j, rfl⟩

/-- **[FN, Ex 9.2]** Alexander lattices for `n = 3`: `𝐝_1 = (t - 1)ℤ + gcd(x, y, z)ℤ`; `𝐝_2` is the
ℤ-span of the nine `2 × 2` minors of `P_Q(t)` listed in [FN], hence (`fn_ex_9_2_d2_spans`) of the
columns of [FN, (eq:d2-3vert)]; `𝐝_3 = Δ_Q(t) ℤ`. -/
theorem fn_ex_9_2_lattices (x y z : ℤ) :
    alexLattice (companion (quiv3 x y z)) 1 =
      Submodule.span ℤ {X - 1, C (Int.gcd x (Int.gcd y z) : ℤ)} ∧
    alexLattice (companion (quiv3 x y z)) 2 = Submodule.span ℤ {pp (1:ℤ) (y^2-2) 1, pp (-x) (x+y*z) 0, pp (z+x*y) (-z) 0, pp 0 (x+y*z) (-x), pp 1 (z^2-2) 1, pp (-y) (y+x*z) 0, pp 0 (-z) (z+x*y), pp 0 (y+x*z) (-y), pp 1 (x^2-2) 1} ∧
    alexLattice (companion (quiv3 x y z)) 3 = Submodule.span ℤ {alexPoly (companion (quiv3 x y z))} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [alexLattice, minorSpan_one, fn_ex_9_2_param]
    set g : ℤ := ((Int.gcd x (Int.gcd y z) : ℕ) : ℤ)
    have hgx : g ∣ x := Int.gcd_dvd_left _ _
    have hgw : g ∣ (Int.gcd y z : ℤ) := Int.gcd_dvd_right _ _
    have hgy : g ∣ y := hgw.trans (Int.gcd_dvd_left _ _)
    have hgz : g ∣ z := hgw.trans (Int.gcd_dvd_right _ _)
    have hCmem : ∀ w : ℤ, g ∣ w → C w ∈ Submodule.span ℤ ({X - 1, C g} : Set ℤ[X]) := by
      rintro w ⟨q, rfl⟩
      have : C (g * q) = q • C g := by rw [zsmul_eq_mul, ← C_eq_intCast, ← C_mul, mul_comm]; rfl
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have hXmem : ∀ w : ℤ, g ∣ w → -X * C w ∈ Submodule.span ℤ ({X - 1, C g} : Set ℤ[X]) := by
      intro w hw
      have : -X * C w = (-w) • (X - 1) + (-1 : ℤ) • C w := by
        simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_one, ← C_eq_intCast, Int.cast_id]; ring
      rw [this]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (hCmem w hw))
    have h1mem : X - 1 ∈ Submodule.span ℤ ({X - 1, C g} : Set ℤ[X]) := Submodule.subset_span (by simp)
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro p ⟨i, j, rfl⟩
      fin_cases i <;> fin_cases j <;> simp only [of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_two, empty_val', cons_val_fin_one, Fin.zero_eta, Fin.mk_one, head_cons,
        Fin.reduceFinMk, Matrix.cons_val, Fin.isValue]
      all_goals first | exact h1mem | exact hCmem _ ‹_› | exact hXmem _ ‹_›
    · rw [Submodule.span_le]
      rintro p (rfl | rfl)
      · exact Submodule.subset_span ⟨0, 0, by simp⟩
      · -- Bézout
        have e1 := Int.gcd_eq_gcd_ab x (Int.gcd y z)
        have e2 := Int.gcd_eq_gcd_ab y z
        have : C g = (Int.gcdA x (Int.gcd y z)) • C x +
            (Int.gcdB x (Int.gcd y z) * Int.gcdA y z) • C y +
            (Int.gcdB x (Int.gcd y z) * Int.gcdB y z) • C z := by
          simp only [zsmul_eq_mul, ← C_eq_intCast, Int.cast_id, ← C_mul, ← C_add]
          congr 1; rw [show g = _ from e1, e2]; ring
        rw [this]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
          refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        · exact ⟨1, 0, by simp⟩
        · exact ⟨2, 1, by simp⟩
        · exact ⟨2, 0, by simp⟩
  · rw [alexLattice, minorSpan, minorSet_two_three, fn_ex_9_2_param]
    congr 1
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, j, rfl⟩
      fin_cases i <;> fin_cases j
      · refine Or.inl ?_
        simp [det_fin_two, Fin.succAbove, pp]; ring
      · refine Or.inr (Or.inl ?_)
        simp [det_fin_two, Fin.succAbove, pp]; ring
      · refine Or.inr (Or.inr (Or.inl ?_))
        simp [det_fin_two, Fin.succAbove, pp]; ring
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        simp [det_fin_two, Fin.succAbove, pp]; ring
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
        simp [det_fin_two, Fin.succAbove, pp]; ring
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
        simp [det_fin_two, Fin.succAbove, pp]; ring
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
        simp [det_fin_two, Fin.succAbove, pp]; ring
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))
        simp [det_fin_two, Fin.succAbove, pp]; ring
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_))))))))
        simp [det_fin_two, Fin.succAbove, pp]; ring
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, 0, by simp [det_fin_two, Fin.succAbove, pp]; ring⟩
      · exact ⟨0, 1, by simp [det_fin_two, Fin.succAbove, pp]; ring⟩
      · exact ⟨0, 2, by simp [det_fin_two, Fin.succAbove, pp]; ring⟩
      · exact ⟨1, 0, by simp [det_fin_two, Fin.succAbove, pp]; ring⟩
      · exact ⟨1, 1, by simp [det_fin_two, Fin.succAbove, pp]; ring⟩
      · exact ⟨1, 2, by simp [det_fin_two, Fin.succAbove, pp]; ring⟩
      · exact ⟨2, 0, by simp [det_fin_two, Fin.succAbove, pp]; ring⟩
      · exact ⟨2, 1, by simp [det_fin_two, Fin.succAbove, pp]; ring⟩
      · exact ⟨2, 2, by simp [det_fin_two, Fin.succAbove, pp]; ring⟩
  · rw [alexLattice]
    exact (minorSpan_full _)

end QuiverMutation.COQ2
